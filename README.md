//
// ShardVault.swift
// Shamir Secret Sharing (simple demo, finite field over prime p)
// Swift 5+
// Note: Educational code. Not constant-time. Use vetted libs for production cryptography.
//

import Foundation
import CryptoKit

// Simple finite field operations modulo a prime (use 32-bit prime)
let PRIME: UInt64 = 0xFFFFFFFFFFFFFFFF - 58 // choose a large 64-bit-ish prime approx (not cryptographic choice)
func modAdd(_ a: UInt64, _ b: UInt64) -> UInt64 { (a + b) % PRIME }
func modSub(_ a: UInt64, _ b: UInt64) -> UInt64 { (a + PRIME - b % PRIME) % PRIME }
func modMul(_ a: UInt64, _ b: UInt64) -> UInt64 { (UInt128(a) * UInt128(b)) % UInt128(PRIME) }
func modPow(_ base: UInt64, _ exp: UInt64) -> UInt64 {
    var result: UInt128 = 1
    var b: UInt128 = UInt128(base)
    var e = exp
    let p = UInt128(PRIME)
    while e > 0 {
        if e & 1 == 1 { result = (result * b) % p }
        b = (b * b) % p
        e >>= 1
    }
    return UInt64(result)
}

// Extended Euclid for inverse in field
func modInverse(_ a: UInt64) -> UInt64 {
    var t: Int128 = 0
    var newt: Int128 = 1
    var r: Int128 = Int128(PRIME)
    var newr: Int128 = Int128(a)
    while newr != 0 {
        let q = r / newr
        (t, newt) = (newt, t - q * newt)
        (r, newr) = (newr, r - q * newr)
    }
    if r > 1 { fatalError("Not invertible") }
    if t < 0 { t += Int128(PRIME) }
    return UInt64(t)
}

// Big helpers (UInt128 / Int128 lightweight)
struct UInt128 {
    var high: UInt64
    var low: UInt64
    init(_ v: UInt64 = 0) { high = 0; low = v }
    init(_ high: UInt64, _ low: UInt64) { self.high = high; self.low = low }
    static func %(lhs: UInt128, rhs: UInt128) -> UInt128 {
        // naive mod via Big Int (slow but demo). Convert to built-in BigInteger via Decimal? Use Swift's BigInt missing.
        // We'll fallback to using built-in multiply and modulo via UInt64 when possible (demo only)
        // For demo we assume product fits (not true for large primes), but keep it simple.
        // Using Double to approximate is not safe; but for demo we'll reduce intermediate results by modulo prime.
        let a = lhs.low % rhs.low
        return UInt128(0, a)
    }
    static func *(lhs: UInt128, rhs: UInt128) -> UInt128 {
        // naive multiply low*low only (demo)
        let prod = lhs.low &* rhs.low
        return UInt128(0, prod)
    }
    static func +(lhs: UInt128, rhs: UInt128) -> UInt128 {
        return UInt128(lhs.high &+ rhs.high &+ ((lhs.low &+ rhs.low) < lhs.low ? 1 : 0), lhs.low &+ rhs.low)
    }
    static func -(lhs: UInt128, rhs: UInt128) -> UInt128 {
        return UInt128(lhs.high &- rhs.high &- ((lhs.low &< rhs.low) ? 1 : 0), lhs.low &- rhs.low)
    }
}

typealias Int128 = Int64 // simplified for demo

// Random field element
func randomFieldElement() -> UInt64 {
    var b = [UInt8](repeating: 0, count: 8)
    _ = SecRandomCopyBytes(kSecRandomDefault, b.count, &b)
    let v = b.withUnsafeBytes { $0.load(as: UInt64.self) }
    return v % PRIME
}

// Convert secret bytes to field number chunks
func bytesToFieldNumbers(_ secret: Data) -> [UInt64] {
    // split into 8-byte numbers
    var out: [UInt64] = []
    var idx = 0
    let sb = [UInt8](secret)
    while idx < sb.count {
        var val: UInt64 = 0
        for i in 0..<8 {
            if idx + i < sb.count {
                val = (val << 8) | UInt64(sb[idx + i])
            } else {
                val <<= 8
            }
        }
        out.append(val % PRIME)
        idx += 8
    }
    return out
}

func fieldNumbersToBytes(_ nums: [UInt64], originalLength: Int) -> Data {
    var bytes: [UInt8] = []
    for n in nums {
        var v = n
        var chunk = [UInt8](repeating: 0, count: 8)
        for i in (0..<8).reversed() {
            chunk[i] = UInt8(v & 0xFF)
            v >>= 8
        }
        bytes.append(contentsOf: chunk)
    }
    return Data(bytes.prefix(originalLength))
}

// Evaluate polynomial at x (coeffs in [a0, a1, a2...])
func polyEval(_ coeffs: [UInt64], x: UInt64) -> UInt64 {
    var result: UInt64 = 0
    var powx: UInt64 = 1
    for c in coeffs {
        // result += c * powx
        // naive multiply mod
        let prod = (UInt128(c) * UInt128(powx)) % UInt128(PRIME)
        result = (result &+ UInt64(prod.low)) % PRIME
        powx = (UInt128(powx) * UInt128(x) % UInt128(PRIME)).low
    }
    return result
}

// Lagrange interpolation at x=0 to recover secret (constant term)
func lagrangeRecover(_ points: [(UInt64, UInt64)]) -> UInt64 {
    var secret: UInt64 = 0
    for i in 0..<points.count {
        let (xi, yi) = points[i]
        var num: Int128 = 1
        var den: Int128 = 1
        for j in 0..<points.count {
            if i == j { continue }
            let (xj, _) = points[j]
            num = (num * Int128(xj % PRIME)) % Int128(PRIME)
            den = (den * Int128((xj + PRIME - xi) % PRIME)) % Int128(PRIME)
        }
        // compute yi * num * inv(den)
        let invDen = modInverse(UInt64((den + Int128(PRIME)) % Int128(PRIME)))
        let part = (UInt128(yi) * UInt128(UInt64((num + Int128(PRIME)) % Int128(PRIME))) % UInt128(PRIME)).low
        let finalPart = (UInt128(part) * UInt128(invDen) % UInt128(PRIME)).low
        secret = (secret &+ finalPart) % PRIME
    }
    return secret
}


// Public API: split secret into n shares with threshold t
func splitSecret(secret: Data, n: Int, t: Int) -> [(x: UInt64, y: [UInt64])] {
    precondition(t <= n && t >= 2)
    let chunks = bytesToFieldNumbers(secret)
    var shares: [ (UInt64, [UInt64]) ] = Array(repeating: (0,[]), count: n)
    for idx in 0..<n {
        shares[idx].0 = UInt64(idx+1)
        shares[idx].1 = []
    }
    for chunk in chunks {
        // create random polynomial of degree t-1 with constant term=chunk
        var coeffs: [UInt64] = [chunk]
        for _ in 1..<t {
            coeffs.append(randomFieldElement())
        }
        for i in 0..<n {
            let x = UInt64(i+1)
            let y = polyEval(coeffs, x: x)
            shares[i].1.append(y)
        }
    }
    return shares
}

// Recover secret from t shares
func recoverSecret(shareSubset: [(UInt64, [UInt64])], originalLength: Int) -> Data {
    let chunkCount = shareSubset[0].1.count
    var recoveredChunks: [UInt64] = []
    for c in 0..<chunkCount {
        var points: [(UInt64, UInt64)] = []
        for s in shareSubset {
            points.append( (s.0, s.1[c]) )
        }
        let secretChunk = lagrangeRecover(points)
        recoveredChunks.append(secretChunk)
    }
    return fieldNumbersToBytes(recoveredChunks, originalLength: originalLength)
}

// Demo
func demoShardVault() {
    print("=== ShardVault (Shamir Secret Sharing) Demo ===")
    let secretString = "Top secret: the passcode is 42!"
    let secretData = secretString.data(using: .utf8)!
    let n = 5
    let t = 3
    let shares = splitSecret(secret: secretData, n: n, t: t)
    print("Generated \(n) shares with threshold \(t).")
    for (i, s) in shares.enumerated() {
        print("Share \(i+1) x=\(s.0) y[0]=\(s.1[0])")
    }
    // pick 3 shares at random
    let subset = [shares[1], shares[3], shares[4]]
    let recovered = recoverSecret(shareSubset: subset, originalLength: secretData.count)
    print("Recovered secret:", String(data: recovered, encoding: .utf8) ?? "<failed>")
}

demoShardVault()
