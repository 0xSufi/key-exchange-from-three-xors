import ThreeXorsKeyExchange.Definitions
import ThreeXors.Paper.Definitions

/-! # Key exchange from three XORs and an AND gate

The only assumption is `HardToInvert triSumAnd m` of note 000018: Goldreich's function with the predicate
x₁ + x₂ + x₃ + x₄x₅ and m(n) outputs is hard to invert for circuits. The number of outputs is `outputs d`, which is about
n^(1 + 1/d), or any m with `HasPolynomialStretch m`, such as `power (7 / 5)`, which is n^1.4. -/

noncomputable section
namespace ThreeXorsKeyExchange
open Complexity Cryptography ThreeXors.Paper

/-- **The main theorem.** If Goldreich's function with three XORs and an AND gate is one-way, then two parties can
agree on a secret bit in two messages, in polynomial time, in view of an eavesdropper of polynomial size. If the function
is subexponentially hard to invert, the eavesdropper may have subexponential size. -/
def MainTheorem : Prop :=
  ∀ d, 0 < d →
    (HardToInvert triSumAnd (outputs d) Polynomially → KeyAgreementIn (fun _ => 2) Polynomially) ∧
    (HardToInvert triSumAnd (outputs d) Subexponentially → KeyAgreementIn (fun _ => 2) Subexponentially)

/-- **The protocol of the main theorem.** Under the same assumption, some efficient encryption scheme `E` for one bit
and some efficient way `bob` of encrypting a uniform bit with `r n` fair coins make `exchange` an efficient protocol in
which the keys differ with negligible probability, and Alice's key looks uniform to every circuit of polynomial size
that sees both messages. -/
def ProtocolTheorem : Prop :=
  ∀ d, 0 < d → HardToInvert triSumAnd (outputs d) Polynomially →
    ∃ (p s c r : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n)))
      (bob : ∀ n, Str (p n) → Str (r n) → Str (c n) × F2),
      Encryption.IsEfficient E ∧ (∀ n, EncryptsUniformBit (E n) (unif (Str (r n))) (bob n)) ∧
      Protocol.IsEfficient (fun n => exchange (E n) (unif (Str (r n))) (bob n)) ∧
      Polynomially fun n S ε =>
        (exchange (E n) (unif (Str (r n))) (bob n)).error ≤ ε ∧ (exchange (E n) (unif (Str (r n))) (bob n)).Secure S ε

/-- **The exchange is as good as the encryption,** at every length and with no assumption. If the scheme decrypts a
fixed bit wrongly with probability at most `δ`, and circuits of size `S` tell encryptions of 0 from encryptions of 1
with advantage at most `ε`, then the keys differ with probability at most `δ`, and circuits of size `S` tell Alice's
key from a uniform bit with advantage at most `δ + ε`. -/
def ExchangeIsSecure : Prop :=
  ∀ (PK SK C R : Type) [Bits PK] [Bits C] [Zero PK] [Zero C] (E : Encryption PK SK F2 C) (coins : Law R)
    (bob : PK → R → C × F2) (S : ℕ) (δ ε : ℝ), EncryptsUniformBit E coins bob → E.Correct δ → E.Hides S ε →
      (exchange E coins bob).error ≤ δ ∧ (exchange E coins bob).Secure S (δ + ε)

/-! ## Any number of outputs -/

/-- Some efficient encryption scheme `E` for one bit and some efficient way `bob` of encrypting a uniform bit with
`r n` fair coins make `exchange` an efficient protocol in which, at the level `L`, the keys differ with probability at
most `ε` and Alice's key looks uniform to circuits of size `S` that see both messages. -/
def ExchangeExists (L : Level) : Prop :=
  ∃ (p s c r : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n)))
    (bob : ∀ n, Str (p n) → Str (r n) → Str (c n) × F2),
    Encryption.IsEfficient E ∧ (∀ n, EncryptsUniformBit (E n) (unif (Str (r n))) (bob n)) ∧
    Protocol.IsEfficient (fun n => exchange (E n) (unif (Str (r n))) (bob n)) ∧
    L fun n S ε =>
      (exchange (E n) (unif (Str (r n))) (bob n)).error ≤ ε ∧ (exchange (E n) (unif (Str (r n))) (bob n)).Secure S ε

/-- **The main theorem for any number of outputs.** The number m(n) of outputs may be any that is at least n^σ for some
σ > 1 and at most a polynomial. -/
def AnyStretch : Prop :=
  ∀ m, HasPolynomialStretch m →
    (HardToInvert triSumAnd m Polynomially → KeyAgreementIn (fun _ => 2) Polynomially) ∧
    (HardToInvert triSumAnd m Subexponentially → KeyAgreementIn (fun _ => 2) Subexponentially)

/-- **The protocol for any number of outputs,** at both levels. -/
def AnyStretchProtocol : Prop :=
  ∀ m, HasPolynomialStretch m →
    (HardToInvert triSumAnd m Polynomially → ExchangeExists Polynomially) ∧
    (HardToInvert triSumAnd m Subexponentially → ExchangeExists Subexponentially)

/-- **The main theorem with n^σ outputs,** for any exponent σ above 1. -/
def AnyExponent : Prop :=
  ∀ σ : ℝ, 1 < σ →
    (HardToInvert triSumAnd (power σ) Polynomially → KeyAgreementIn (fun _ => 2) Polynomially) ∧
    (HardToInvert triSumAnd (power σ) Subexponentially → KeyAgreementIn (fun _ => 2) Subexponentially)

/-- **The main theorem with n^1.4 outputs.** -/
def SevenFifths : Prop :=
  (HardToInvert triSumAnd (power (7 / 5)) Polynomially → KeyAgreementIn (fun _ => 2) Polynomially) ∧
  (HardToInvert triSumAnd (power (7 / 5)) Subexponentially → KeyAgreementIn (fun _ => 2) Subexponentially)

end ThreeXorsKeyExchange
