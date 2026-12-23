import ThreeXorsKeyExchange.QuantumMain
import Shared.Cryptography.OneWay.FromKeyAgreement

/-! # Tests of the statements

The conclusions are not empty: key agreement in two messages gives encryption and one-way functions, and the
conclusion against quantum eavesdroppers gives the one against Boolean circuits. -/

noncomputable section
namespace ThreeXorsKeyExchange
open Complexity Cryptography Shared.Quantum ThreeXors.Paper

variable {L : Level} [L.IsStandard] {G : Set QGate} {advice : Advice}

/-- The conclusion of the main theorem gives one-way functions. -/
theorem conclusion_gives_one_way_functions (h : KeyAgreementIn (fun _ => 2) L) : OneWayFunctionExists L :=
  KeyAgreementExists.oneWayFunctionExists ⟨_, h⟩

/-- The conclusion of the main theorem gives public-key encryption, so nothing was lost on the way from note 000018,
except that the scheme there also resists chosen-ciphertext attacks. -/
theorem conclusion_gives_encryption (h : KeyAgreementIn (fun _ => 2) L) : EncryptionExists L :=
  h.encryptionExists

/-- The conclusion against quantum eavesdroppers gives the conclusion of the main theorem. -/
theorem quantum_conclusion_is_stronger (hG : toffoliHadamard ⊆ G) (h : QuantumExchangeExists G advice L) :
    KeyAgreementIn (fun _ => 2) L := by
  obtain ⟨p, s, c, r, E, bob, efficient, uniform, eff, secure⟩ := h
  obtain ⟨hp, hc, -⟩ := exchange_efficient efficient
  refine .of_protocol eff (fun _ => le_rfl) (Level.of_reduces secure ?_)
  refine .linear (fun _ _ _ _ _ h hS hε => ⟨h.1.trans hε, QIndist.mono h.2 hS hε⟩) (by monotonic) (.const 9) (.const 2)
    (.const 1) (.of_forall fun n S ε _ h => ?_)
  exact ⟨h.1.trans (by push_cast; linarith),
    (quantum_includes_classical G advice hG _ _ _ _ S _ ε h.2 le_rfl).mono le_rfl (by push_cast; linarith)⟩

/-- `power (7 / 5)` is n^1.4: for n = 2^(5u) it is 2^(7u), with nothing to round. -/
theorem power_seven_fifths (u : ℕ) : power (7 / 5) (2 ^ (5 * u)) = 2 ^ (7 * u) := by
  have eq : ((2 ^ (5 * u) : ℕ) : ℝ) ^ (7 / 5 : ℝ) = ((2 ^ (7 * u) : ℕ) : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [power, eq, Nat.ceil_natCast]

/-- The exchange of `ExchangeExists` is key agreement in two messages. -/
theorem exchange_gives_key_agreement (h : ExchangeExists L) : KeyAgreementIn (fun _ => 2) L := by
  obtain ⟨p, s, c, r, E, bob, efficient, -, eff, secure⟩ := h
  obtain ⟨hp, hc, -⟩ := exchange_efficient efficient
  exact .of_protocol eff (fun _ => le_rfl) secure

end ThreeXorsKeyExchange
