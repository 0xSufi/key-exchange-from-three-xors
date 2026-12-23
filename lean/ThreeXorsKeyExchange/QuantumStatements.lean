import ThreeXorsKeyExchange.QuantumDefinitions
import ThreeXors.Paper.QuantumStatements

/-! # Key exchange against quantum eavesdroppers

The assumption is that of the quantum theorem of note 000018: Goldreich's function is hard to invert for quantum
circuits over an admissible set of gates `G`, which find a preimage with probability at most `η`, for a constant
`η < 1/2`. -/

noncomputable section
namespace ThreeXorsKeyExchange
open Complexity Cryptography Shared.Quantum ThreeXors.Paper

/-- Some efficient encryption scheme for one bit, with an efficient way `bob` of encrypting a uniform bit, makes
`exchange` an efficient protocol in which, at the level `L`, the keys differ with probability at most `ε` and Alice's
key looks uniform to quantum circuits of size `S` that see both messages. -/
def QuantumExchangeExists (G : Set QGate) (advice : Advice) (L : Level) : Prop :=
  ∃ (p s c r : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n)))
    (bob : ∀ n, Str (p n) → Str (r n) → Str (c n) × F2),
    Encryption.IsEfficient E ∧ (∀ n, EncryptsUniformBit (E n) (unif (Str (r n))) (bob n)) ∧
    Protocol.IsEfficient (fun n => exchange (E n) (unif (Str (r n))) (bob n)) ∧
    L fun n S ε =>
      (exchange (E n) (unif (Str (r n))) (bob n)).error ≤ ε ∧
      QSecure G advice (exchange (E n) (unif (Str (r n))) (bob n)) S ε

/-- **The theorem against quantum eavesdroppers.** If Goldreich's function with three XORs and an AND gate is hard to
invert for quantum circuits of polynomial size, then the exchange hides its key from quantum circuits of polynomial
size. If the function is subexponentially hard for them, the eavesdropper may have subexponential size. -/
def QuantumTheorem : Prop :=
  ∀ G advice, IsAdmissible G → ∀ η : ℝ, η < 1 / 2 → ∀ d, 0 < d →
    ((quantumCircuits G advice).HardToInvert triSumAnd (outputs d) η Polynomially →
      QuantumExchangeExists G advice Polynomially) ∧
    ((quantumCircuits G advice).HardToInvert triSumAnd (outputs d) η Subexponentially →
      QuantumExchangeExists G advice Subexponentially)

/-- **The theorem against quantum eavesdroppers for any number of outputs.** The number m(n) of outputs may be any that
is at least n^σ for some σ > 1 and at most a polynomial. -/
def QuantumAnyStretch : Prop :=
  ∀ G advice, IsAdmissible G → ∀ η : ℝ, η < 1 / 2 → ∀ m, HasPolynomialStretch m →
    ((quantumCircuits G advice).HardToInvert triSumAnd m η Polynomially →
      QuantumExchangeExists G advice Polynomially) ∧
    ((quantumCircuits G advice).HardToInvert triSumAnd m η Subexponentially →
      QuantumExchangeExists G advice Subexponentially)

/-- **The theorem against quantum eavesdroppers with n^1.4 outputs.** -/
def QuantumSevenFifths : Prop :=
  ∀ G advice, IsAdmissible G → ∀ η : ℝ, η < 1 / 2 →
    ((quantumCircuits G advice).HardToInvert triSumAnd (power (7 / 5)) η Polynomially →
      QuantumExchangeExists G advice Polynomially) ∧
    ((quantumCircuits G advice).HardToInvert triSumAnd (power (7 / 5)) η Subexponentially →
      QuantumExchangeExists G advice Subexponentially)

/-- **The exchange is as good as the encryption against quantum attackers,** at every length and with no assumption
about the function. Public keys have `p` bits and ciphertexts `c` bits. If the scheme decrypts a fixed bit wrongly with
probability at most `δ` and resists chosen-ciphertext attacks by quantum circuits of size `T` up to advantage `ε`, then
the keys differ with probability at most `δ`, and quantum circuits of size `S` tell Alice's key from a uniform bit
with advantage at most `δ + ε`, where `S + 12 (p + c) + 11 ≤ T`. -/
def QuantumExchangeIsSecure : Prop :=
  ∀ (G : Set QGate) (advice : Advice), toffoliHadamard ⊆ G →
    ∀ (p c : ℕ) (SK R : Type) (E : Encryption (Str p) SK F2 (Str c)) (coins : Law R) (bob : Str p → R → Str c × F2)
      (S T : ℕ) (δ ε : ℝ), 0 ≤ ε → EncryptsUniformBit E coins bob → E.Correct δ → PostQuantumCCA G advice E T ε →
        S + 12 * (p + c) + 11 ≤ T →
        (exchange E coins bob).error ≤ δ ∧ QSecure G advice (exchange E coins bob) S (δ + ε)

/-- **Quantum eavesdroppers include classical ones.** Security against quantum circuits of size `T` gives the
library's security against Boolean circuits of size `S`, where `9 S + 2 ≤ T`. -/
def QuantumIncludesClassical : Prop :=
  ∀ (G : Set QGate) (advice : Advice), toffoliHadamard ⊆ G → ∀ (A B M : Type) [Bits M] (P : Protocol A B M F2)
    (S T : ℕ) (ε : ℝ), QSecure G advice P T ε → 9 * S + 2 ≤ T → P.Secure S ε

end ThreeXorsKeyExchange
