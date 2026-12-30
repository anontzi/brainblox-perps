import LeanSVM
/-! ML-DSA-44 signature verification (FIPS 204, Algorithm 8) for lean-svm.
The matrix and `t1` are prepared beforehand. Preparing the key once follows the approach of
Blueshift's solana-ml-dsa (MIT); the layout and arithmetic here are our own (plain mod q, no Montgomery). -/
open LeanSVM
namespace MlDsa

def Q : UInt64 := 8380417
def GAMMA1 : UInt64 := 131072
def GAMMA2 : UInt64 := 95232
def BETA : UInt64 := 78
def OMEGA : UInt64 := 80
def ERR_SIG : UInt64 := 1

theorem dec1 (n : UInt64) (h : ¬(n == 0) = true) : (n - 1).toNat < n.toNat := by
  have hne : n.toNat ≠ 0 := by
    intro hz
    have h0 : n = 0 := UInt64.toNat_inj.mp (by rw [hz]; rfl)
    exact h (by rw [h0]; rfl)
  have h1 : (1 : UInt64).toNat = 1 := rfl
  change (n - 1).toNat < n.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
  omega

@[noinline] def zero (p n : UInt64) : SolanaM Unit := do
  if h : n == 0 then return ()
  else
    storeU64 p 0 0
    zero (p + 8) (n - 1)
termination_by n.toNat
decreasing_by exact dec1 n h

/-- Copies 64 bytes. -/
@[noinline] def copy64 (dst src : UInt64) : SolanaM Unit := do
  storeU64 dst 0 (← loadU64 src 0)
  storeU64 dst 8 (← loadU64 src 8)
  storeU64 dst 16 (← loadU64 src 16)
  storeU64 dst 24 (← loadU64 src 24)
  storeU64 dst 32 (← loadU64 src 32)
  storeU64 dst 40 (← loadU64 src 40)
  storeU64 dst 48 (← loadU64 src 48)
  storeU64 dst 56 (← loadU64 src 56)

@[noinline] def copyWords (dst src n : UInt64) : SolanaM Unit := do
  if h : n == 0 then return ()
  else
    storeU64 dst 0 (← loadU64 src 0)
    copyWords (dst + 8) (src + 8) (n - 1)
termination_by n.toNat
decreasing_by exact dec1 n h

@[noinline] def xorWords (s p n : UInt64) : SolanaM Unit := do
  if h : n == 0 then return ()
  else
    storeU64 s 0 ((← loadU64 s 0) ^^^ (← loadU64 p 0))
    xorWords (s + 8) (p + 8) (n - 1)
termination_by n.toNat
decreasing_by exact dec1 n h

@[noinline] def xorBytes (s p n : UInt64) : SolanaM Unit := do
  if h : n == 0 then return ()
  else
    storeU8 s 0 ((← loadU8 s 0) ^^^ (← loadU8 p 0))
    xorBytes (s + 1) (p + 1) (n - 1)
termination_by n.toNat
decreasing_by exact dec1 n h

@[noinline] def round (s : Ptr) (rc : UInt64) : SolanaM Unit := do
  let a0 ← loadU64 s 0
  let a1 ← loadU64 s 8
  let a2 ← loadU64 s 16
  let a3 ← loadU64 s 24
  let a4 ← loadU64 s 32
  let a5 ← loadU64 s 40
  let a6 ← loadU64 s 48
  let a7 ← loadU64 s 56
  let a8 ← loadU64 s 64
  let a9 ← loadU64 s 72
  let a10 ← loadU64 s 80
  let a11 ← loadU64 s 88
  let a12 ← loadU64 s 96
  let a13 ← loadU64 s 104
  let a14 ← loadU64 s 112
  let a15 ← loadU64 s 120
  let a16 ← loadU64 s 128
  let a17 ← loadU64 s 136
  let a18 ← loadU64 s 144
  let a19 ← loadU64 s 152
  let a20 ← loadU64 s 160
  let a21 ← loadU64 s 168
  let a22 ← loadU64 s 176
  let a23 ← loadU64 s 184
  let a24 ← loadU64 s 192
  let c0 := a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20
  let c1 := a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21
  let c2 := a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22
  let c3 := a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23
  let c4 := a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24
  let d0 := c4 ^^^ ((c1 <<< 1) ||| (c1 >>> 63))
  let d1 := c0 ^^^ ((c2 <<< 1) ||| (c2 >>> 63))
  let d2 := c1 ^^^ ((c3 <<< 1) ||| (c3 >>> 63))
  let d3 := c2 ^^^ ((c4 <<< 1) ||| (c4 >>> 63))
  let d4 := c3 ^^^ ((c0 <<< 1) ||| (c0 >>> 63))
  let t0 := a0 ^^^ d0
  let b0 := t0
  let t5 := a5 ^^^ d0
  let b16 := ((t5 <<< 36) ||| (t5 >>> 28))
  let t10 := a10 ^^^ d0
  let b7 := ((t10 <<< 3) ||| (t10 >>> 61))
  let t15 := a15 ^^^ d0
  let b23 := ((t15 <<< 41) ||| (t15 >>> 23))
  let t20 := a20 ^^^ d0
  let b14 := ((t20 <<< 18) ||| (t20 >>> 46))
  let t1 := a1 ^^^ d1
  let b10 := ((t1 <<< 1) ||| (t1 >>> 63))
  let t6 := a6 ^^^ d1
  let b1 := ((t6 <<< 44) ||| (t6 >>> 20))
  let t11 := a11 ^^^ d1
  let b17 := ((t11 <<< 10) ||| (t11 >>> 54))
  let t16 := a16 ^^^ d1
  let b8 := ((t16 <<< 45) ||| (t16 >>> 19))
  let t21 := a21 ^^^ d1
  let b24 := ((t21 <<< 2) ||| (t21 >>> 62))
  let t2 := a2 ^^^ d2
  let b20 := ((t2 <<< 62) ||| (t2 >>> 2))
  let t7 := a7 ^^^ d2
  let b11 := ((t7 <<< 6) ||| (t7 >>> 58))
  let t12 := a12 ^^^ d2
  let b2 := ((t12 <<< 43) ||| (t12 >>> 21))
  let t17 := a17 ^^^ d2
  let b18 := ((t17 <<< 15) ||| (t17 >>> 49))
  let t22 := a22 ^^^ d2
  let b9 := ((t22 <<< 61) ||| (t22 >>> 3))
  let t3 := a3 ^^^ d3
  let b5 := ((t3 <<< 28) ||| (t3 >>> 36))
  let t8 := a8 ^^^ d3
  let b21 := ((t8 <<< 55) ||| (t8 >>> 9))
  let t13 := a13 ^^^ d3
  let b12 := ((t13 <<< 25) ||| (t13 >>> 39))
  let t18 := a18 ^^^ d3
  let b3 := ((t18 <<< 21) ||| (t18 >>> 43))
  let t23 := a23 ^^^ d3
  let b19 := ((t23 <<< 56) ||| (t23 >>> 8))
  let t4 := a4 ^^^ d4
  let b15 := ((t4 <<< 27) ||| (t4 >>> 37))
  let t9 := a9 ^^^ d4
  let b6 := ((t9 <<< 20) ||| (t9 >>> 44))
  let t14 := a14 ^^^ d4
  let b22 := ((t14 <<< 39) ||| (t14 >>> 25))
  let t19 := a19 ^^^ d4
  let b13 := ((t19 <<< 8) ||| (t19 >>> 56))
  let t24 := a24 ^^^ d4
  let b4 := ((t24 <<< 14) ||| (t24 >>> 50))
  storeU64 s 0 ((b0 ^^^ ((b1 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b2)) ^^^ rc)
  storeU64 s 8 (b1 ^^^ ((b2 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b3))
  storeU64 s 16 (b2 ^^^ ((b3 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b4))
  storeU64 s 24 (b3 ^^^ ((b4 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b0))
  storeU64 s 32 (b4 ^^^ ((b0 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b1))
  storeU64 s 40 (b5 ^^^ ((b6 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b7))
  storeU64 s 48 (b6 ^^^ ((b7 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b8))
  storeU64 s 56 (b7 ^^^ ((b8 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b9))
  storeU64 s 64 (b8 ^^^ ((b9 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b5))
  storeU64 s 72 (b9 ^^^ ((b5 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b6))
  storeU64 s 80 (b10 ^^^ ((b11 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b12))
  storeU64 s 88 (b11 ^^^ ((b12 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b13))
  storeU64 s 96 (b12 ^^^ ((b13 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b14))
  storeU64 s 104 (b13 ^^^ ((b14 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b10))
  storeU64 s 112 (b14 ^^^ ((b10 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b11))
  storeU64 s 120 (b15 ^^^ ((b16 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b17))
  storeU64 s 128 (b16 ^^^ ((b17 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b18))
  storeU64 s 136 (b17 ^^^ ((b18 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b19))
  storeU64 s 144 (b18 ^^^ ((b19 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b15))
  storeU64 s 152 (b19 ^^^ ((b15 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b16))
  storeU64 s 160 (b20 ^^^ ((b21 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b22))
  storeU64 s 168 (b21 ^^^ ((b22 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b23))
  storeU64 s 176 (b22 ^^^ ((b23 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b24))
  storeU64 s 184 (b23 ^^^ ((b24 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b20))
  storeU64 s 192 (b24 ^^^ ((b20 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b21))

def permute (s : Ptr) : SolanaM Unit := do
  round s 0x0000000000000001
  round s 0x0000000000008082
  round s 0x800000000000808A
  round s 0x8000000080008000
  round s 0x000000000000808B
  round s 0x0000000080000001
  round s 0x8000000080008081
  round s 0x8000000000008009
  round s 0x000000000000008A
  round s 0x0000000000000088
  round s 0x0000000080008009
  round s 0x000000008000000A
  round s 0x000000008000808B
  round s 0x800000000000008B
  round s 0x8000000000008089
  round s 0x8000000000008003
  round s 0x8000000000008002
  round s 0x8000000000000080
  round s 0x000000000000800A
  round s 0x800000008000000A
  round s 0x8000000080008081
  round s 0x8000000000008080
  round s 0x0000000080000001
  round s 0x8000000080008008

/-- Absorbs `len` bytes (`blocks` counts the full 136-byte blocks still to go), pads and permutes. -/
@[noinline] def absorb (s p len blocks : UInt64) : SolanaM Unit := do
  if h : blocks == 0 then
    xorBytes s p len
    storeU8 s len ((← loadU8 s len) ^^^ 0x1F)
    storeU8 s 135 ((← loadU8 s 135) ^^^ 0x80)
    permute s
  else
    xorWords s p 17
    permute s
    absorb s (p + 136) (len - 136) (blocks - 1)
termination_by blocks.toNat
decreasing_by exact dec1 blocks h

/-- SHAKE256 of `len` bytes: the output is the start of the state `s`. -/
@[noinline] def shake256 (s p len : UInt64) : SolanaM Unit := do
  zero s 25
  absorb s p len (len / 136)

@[noinline] def butterflies (p len z n : UInt64) : SolanaM Unit := do
  if h : n == 0 then return ()
  else
    let a := (← loadU32 p 0).toUInt64
    let t := (z * (← loadU32 (p + len) 0).toUInt64) % Q
    storeU32 p 0 ((a + t) % Q).toUInt32
    storeU32 (p + len) 0 ((a + Q - t) % Q).toUInt32
    butterflies (p + 4) len z (n - 1)
termination_by n.toNat
decreasing_by exact dec1 n h

@[noinline] def invButterflies (p len z n : UInt64) : SolanaM Unit := do
  if h : n == 0 then return ()
  else
    let a := (← loadU32 p 0).toUInt64
    let b := (← loadU32 (p + len) 0).toUInt64
    storeU32 p 0 ((a + b) % Q).toUInt32
    storeU32 (p + len) 0 ((z * (a + Q - b)) % Q).toUInt32
    invButterflies (p + 4) len z (n - 1)
termination_by n.toNat
decreasing_by exact dec1 n h

@[noinline] def layer (p zetas len k n : UInt64) : SolanaM Unit := do
  if h : n == 0 then return ()
  else
    let z := (← loadU32 (zetas + k * 4) 0).toUInt64
    butterflies p (len * 4) z len
    layer (p + len * 8) zetas len (k + 1) (n - 1)
termination_by n.toNat
decreasing_by exact dec1 n h

@[noinline] def invLayer (p zetas len k n : UInt64) : SolanaM Unit := do
  if h : n == 0 then return ()
  else
    let z := Q - (← loadU32 (zetas + k * 4) 0).toUInt64
    invButterflies p (len * 4) z len
    invLayer (p + len * 8) zetas len (k - 1) (n - 1)
termination_by n.toNat
decreasing_by exact dec1 n h

def ntt (p zetas : Ptr) : SolanaM Unit := do
  layer p zetas 128 1 1
  layer p zetas 64 2 2
  layer p zetas 32 4 4
  layer p zetas 16 8 8
  layer p zetas 8 16 16
  layer p zetas 4 32 32
  layer p zetas 2 64 64
  layer p zetas 1 128 128

@[noinline] def scale (p n : UInt64) : SolanaM Unit := do
  if h : n == 0 then return ()
  else
    storeU32 p 0 (((← loadU32 p 0).toUInt64 * 8347681) % Q).toUInt32
    scale (p + 4) (n - 1)
termination_by n.toNat
decreasing_by exact dec1 n h

def invNtt (p zetas : Ptr) : SolanaM Unit := do
  invLayer p zetas 1 255 128
  invLayer p zetas 2 127 64
  invLayer p zetas 4 63 32
  invLayer p zetas 8 31 16
  invLayer p zetas 16 15 8
  invLayer p zetas 32 7 4
  invLayer p zetas 64 3 2
  invLayer p zetas 128 1 1
  scale p 256

@[noinline] def unpackZ (out src n : UInt64) : SolanaM Unit := do
  if h : n == 0 then return ()
  else
    -- four 18-bit numbers in nine bytes
    let lo ← loadU64 src 0
    let hi := (← loadU8 src 8).toUInt64
    let a := lo &&& 0x3FFFF
    let b := (lo >>> 18) &&& 0x3FFFF
    let c := (lo >>> 36) &&& 0x3FFFF
    let d := ((lo >>> 54) ||| (hi <<< 10)) &&& 0x3FFFF
    SolanaM.require (BETA < a && a < 2 * GAMMA1 - BETA) ERR_SIG
    SolanaM.require (BETA < b && b < 2 * GAMMA1 - BETA) ERR_SIG
    SolanaM.require (BETA < c && c < 2 * GAMMA1 - BETA) ERR_SIG
    SolanaM.require (BETA < d && d < 2 * GAMMA1 - BETA) ERR_SIG
    storeU32 out 0 ((GAMMA1 + Q - a) % Q).toUInt32
    storeU32 out 4 ((GAMMA1 + Q - b) % Q).toUInt32
    storeU32 out 8 ((GAMMA1 + Q - c) % Q).toUInt32
    storeU32 out 12 ((GAMMA1 + Q - d) % Q).toUInt32
    unpackZ (out + 16) (src + 9) (n - 1)
termination_by n.toNat
decreasing_by exact dec1 n h

/-- `SampleInBall`: places the 39 signs. The next unread byte of the block is at `st`, the index being filled
(217 to 255, then 256) at `st + 8`: kept in memory so the compiler's analysis does not split on them. -/
@[noinline] def ball (s c signs st fuel : UInt64) : SolanaM Unit := do
  if h : fuel == 0 then return ()
  else
    let pos ← loadU64 st 0
    let i ← loadU64 st 8
    if i < 256 then
      if pos >= 136 then
        permute s
        storeU64 st 0 0
      else
        storeU64 st 0 (pos + 1)
        let j := (← loadU8 (s + pos) 0).toUInt64
        if j <= i then
          storeU32 (c + (i &&& 255) * 4) 0 (← loadU32 (c + j * 4) 0)
          let neg := (signs >>> ((i - 217) &&& 63)) &&& 1
          storeU32 (c + j * 4) 0 (if neg == 0 then 1 else 8380416)
          storeU64 st 8 (i + 1)
    ball s c signs st (fuel - 1)
termination_by fuel.toNat
decreasing_by exact dec1 fuel h

/-- Walks all 80 hint bytes. The counts at bytes 80..83 say which polynomial a position belongs to:
positions increase strictly within one polynomial, and unused bytes are zero. -/
@[noinline] def hints (y h i row prev : UInt64) (n : UInt64) : SolanaM Unit := do
  if hn : n == 0 then return ()
  else
    let l0 := (← loadU8 (y + 80) 0).toUInt64
    let l1 := (← loadU8 (y + 81) 0).toUInt64
    let l2 := (← loadU8 (y + 82) 0).toUInt64
    let l3 := (← loadU8 (y + 83) 0).toUInt64
    SolanaM.require (l0 <= l1 && l1 <= l2 && l2 <= l3 && l3 <= OMEGA) ERR_SIG
    let at_ := (← loadU8 (y + i) 0).toUInt64
    if i >= l3 then
      SolanaM.require (at_ == 0) ERR_SIG
      hints y h (i + 1) 4 256 (n - 1)
    else
      let now := if i < l0 then 0 else if i < l1 then 1 else if i < l2 then 2 else 3
      SolanaM.require (now != row || prev < at_) ERR_SIG
      storeU8 (h + now * 256 + at_) 0 1
      hints y h (i + 1) now at_ (n - 1)
termination_by n.toNat
decreasing_by all_goals exact dec1 n hn

/-- One coefficient of `A z - c t1 2^d`, over `n` coefficients. -/
@[noinline] def row (w a z t1c n : UInt64) : SolanaM Unit := do
  if h : n == 0 then return ()
  else
    -- `z` points at polynomial 0 of z, 1024 bytes per polynomial; `t1c` at (c, t1) pairs
    let x0 := (← loadU32 a 0).toUInt64 * (← loadU32 z 0).toUInt64
    let x1 := (← loadU32 (a + 1024) 0).toUInt64 * (← loadU32 (z + 1024) 0).toUInt64
    let x2 := (← loadU32 (a + 2048) 0).toUInt64 * (← loadU32 (z + 2048) 0).toUInt64
    let x3 := (← loadU32 (a + 3072) 0).toUInt64 * (← loadU32 (z + 3072) 0).toUInt64
    let ct := (← loadU32 t1c 0).toUInt64
    storeU32 w 0 ((x0 + x1 + x2 + x3 + Q - ct) % Q).toUInt32
    row (w + 4) (a + 4) (z + 4) (t1c + 8) (n - 1)
termination_by n.toNat
decreasing_by exact dec1 n h

@[noinline] def pointwise (out c t n : UInt64) : SolanaM Unit := do
  if h : n == 0 then return ()
  else
    storeU32 out 0 (((← loadU32 c 0).toUInt64 * (← loadU32 t 0).toUInt64) % Q).toUInt32
    pointwise (out + 8) (c + 4) (t + 4) (n - 1)
termination_by n.toNat
decreasing_by exact dec1 n h

/-- `UseHint` on one coefficient. -/
@[inline] def useHint (r : UInt64) (hint : UInt8) : UInt64 :=
  let m := r % 190464
  let q := r / 190464
  let high := if m <= GAMMA2 then q else q + 1
  let r1 := if high == 44 then 0 else high
  if hint == 0 then r1
  else if m != 0 && m <= GAMMA2 && high != 44 then (r1 + 1) % 44 else (r1 + 43) % 44

@[noinline] def encode (out w hp n : UInt64) : SolanaM Unit := do
  if h : n == 0 then return ()
  else
    -- four 6-bit numbers in three bytes
    let a := useHint (← loadU32 w 0).toUInt64 (← loadU8 hp 0)
    let b := useHint (← loadU32 w 4).toUInt64 (← loadU8 hp 1)
    let c := useHint (← loadU32 w 8).toUInt64 (← loadU8 hp 2)
    let d := useHint (← loadU32 w 12).toUInt64 (← loadU8 hp 3)
    let v := a ||| (b <<< 6) ||| (c <<< 12) ||| (d <<< 18)
    storeU8 out 0 v.toUInt8
    storeU8 out 1 (v >>> 8).toUInt8
    storeU8 out 2 (v >>> 16).toUInt8
    encode (out + 3) (w + 16) (hp + 4) (n - 1)
termination_by n.toNat
decreasing_by exact dec1 n h

/-- `mu = H(tr || 0 || 0 || M, 64)`: an empty context, and `M` is a 32-byte hash. -/
@[noinline] def hashMu (key msg s buf mu : UInt64) : SolanaM Unit := do
  copy64 buf (key + 20480)
  storeU8 buf 64 0
  storeU8 buf 65 0
  copyWords (buf + 66) msg 4
  shake256 s buf 98
  copy64 mu s

/-- Decodes `z`, checking its bound, and the hint. -/
@[noinline] def decode (sig z h : UInt64) : SolanaM Unit := do
  unpackZ z (sig + 32) 64
  unpackZ (z + 1024) (sig + 608) 64
  unpackZ (z + 2048) (sig + 1184) 64
  unpackZ (z + 3072) (sig + 1760) 64
  zero h 128
  hints (sig + 2336) h 0 4 256 80

/-- The challenge `c`, and everything into the NTT domain. -/
@[noinline] def transform (sig zetas s z c st : UInt64) : SolanaM Unit := do
  zero c 128
  shake256 s sig 32
  let signs ← loadU64 s 0
  storeU64 st 0 8
  storeU64 st 8 217
  ball s c signs st 400
  SolanaM.require ((← loadU64 st 8) == 256) ERR_SIG
  ntt z zetas
  ntt (z + 1024) zetas
  ntt (z + 2048) zetas
  ntt (z + 3072) zetas
  ntt c zetas

/-- Row `i` of `w1' = A z - c t1 2^d`. -/
@[noinline] def wRow (key z c ct w i : UInt64) : SolanaM Unit := do
  pointwise ct c (key + 16384 + i * 1024) 256
  row (w + i * 1024) (key + i * 4096) z ct 256
  invNtt (w + i * 1024) (key + 20544)

/-- `c~ = H(mu || w1Encode(w1), 32)` must be the one in the signature. -/
@[noinline] def check (sig s buf mu w h : UInt64) : SolanaM Unit := do
  copy64 buf mu
  encode (buf + 64) w h 64
  encode (buf + 256) (w + 1024) (h + 256) 64
  encode (buf + 448) (w + 2048) (h + 512) 64
  encode (buf + 640) (w + 3072) (h + 768) 64
  shake256 s buf 832
  SolanaM.require ((← loadU64 s 0) == (← loadU64 sig 0)) ERR_SIG
  SolanaM.require ((← loadU64 s 8) == (← loadU64 sig 8)) ERR_SIG
  SolanaM.require ((← loadU64 s 16) == (← loadU64 sig 16)) ERR_SIG
  SolanaM.require ((← loadU64 s 24) == (← loadU64 sig 24)) ERR_SIG

/-- Verifies `sig` (2420 bytes) over the 32 bytes at `msg` with the prepared key `key`
(matrix 16384 | t1 4096 | tr 64 | zetas 1024), using 13400 bytes at `work`. Fails the instruction if the
signature is not valid. -/
@[noinline] def verify (key sig msg work : UInt64) : SolanaM Unit := do
  let s := work
  let buf := work + 200
  let mu := work + 1032
  let z := work + 1096
  let c := work + 5192
  let ct := work + 6216
  let w := work + 8264
  let h := work + 12360
  hashMu key msg s buf mu
  decode sig z h
  transform sig (key + 20544) s z c (work + 13384)
  wRow key z c ct w 0
  wRow key z c ct w 1
  wRow key z c ct w 2
  wRow key z c ct w 3
  check sig s buf mu w h

/-- Account: prepared key 21568 | signature 2420 | 4 unused | message 32 | workspace 13400 at 24504. -/
def entry (input : Ptr) : SolanaM Unit := do
  let (acc, _, _) ← Input.parse1 input
  let dlen ← AccountView.dataLen acc
  SolanaM.require (dlen >= 37888) ERR_SIG
  let p := AccountView.dataPtr acc
  verify p (p + 21568) (p + 23992) (p + 24504)

end MlDsa
