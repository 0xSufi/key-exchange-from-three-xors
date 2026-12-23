import Mathlib
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.KeyAgreement

/-! # The protocol

Protocols, encryption schemes, laws and security against circuits are those of the shared library. -/

noncomputable section
namespace ThreeXorsKeyExchange
open Complexity Cryptography

variable {PK SK C R : Type}

/-- **The key exchange.** Alice draws a pair of keys and sends the public one. Bob computes a ciphertext and his key
from the public key and his coins `r`, as `bob pk r`, and sends the ciphertext. Alice's key is the decryption of what
she received, or 0 if it is rejected.

A message is a pair of a public key and a ciphertext, and each party leaves the other half at zero. A party reads the
first message as `t.headD 0` and the second as `t.tail.headD 0`, which are zero if the message is missing. -/
def exchange [Zero PK] [Zero C] (E : Encryption PK SK F2 C) (coins : Law R) (bob : PK → R → C × F2) :
    Protocol (PK × SK) R (PK × C) F2 where
  secretA := E.gen
  secretB := coins
  messages := 2
  sayA a _ := (a.1, 0)
  sayB r t := (0, (bob (t.headD 0).1 r).1)
  keyA a t := (E.dec a.2 (t.tail.headD 0).2).getD 0
  keyB r t := (bob (t.headD 0).1 r).2

/-- Bob encrypts a uniform bit and keeps it: for every public key, his ciphertext and his key are distributed as an
encryption of a uniform bit together with that bit. -/
def EncryptsUniformBit (E : Encryption PK SK F2 C) (coins : Law R) (bob : PK → R → C × F2) : Prop :=
  ∀ pk, coins.map (bob pk) = (unif F2).bind fun m => (E.enc pk m).map fun c => (c, m)

/-- The number of outputs n^σ, rounded up. `power (7 / 5)` is n^1.4. -/
def power (σ : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ σ⌉₊

end ThreeXorsKeyExchange
