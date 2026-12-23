import ThreeXorsKeyExchange.Quantum
import ThreeXorsKeyExchange.Main
import ThreeXors.Paper.QuantumMain
import Shared.Cryptography.Pseudorandom.Generators

/-! # Proof of the theorem against quantum eavesdroppers

The encryption scheme comes from the quantum theorem of note 000018. -/

noncomputable section
namespace ThreeXorsKeyExchange
open Complexity Cryptography Shared.Quantum ThreeXors.Paper

variable {G : Set QGate} {advice : Advice}

/-- Security at the size 2^n gives subexponential security. -/
theorem subexponential_of_exponential (h : (quantumCircuits G advice).CCAEncryptionExists Exponentially) :
    (quantumCircuits G advice).CCAEncryptionExists Subexponentially :=
  let ⟨p, s, c, E, efficient, secure⟩ := h
  ⟨p, s, c, E, efficient, Level.of_exponential secure fun _ _ _ _ _ h hS hε =>
    ⟨h.1.mono hε, fun A hA allowed => (h.2 A (hA.trans hS) allowed).trans hε⟩⟩

/-- Encryption that resists chosen-ciphertext attacks by quantum circuits gives the exchange, at either level. -/
theorem quantumExchangeExists_of_encryption {L : Level} [L.IsStandard] (hG : toffoliHadamard ⊆ G)
    (h : (quantumCircuits G advice).CCAEncryptionExists L) : QuantumExchangeExists G advice L := by
  obtain ⟨p, s, c, E, efficient, secure⟩ := h
  obtain ⟨hp, hc, r, g, uniform, eff⟩ := exchange_efficient efficient
  refine ⟨p, s, c, r, E, g, efficient, uniform, eff, Level.of_reduces secure ?_⟩
  refine .of_polynomial_loss (fun n S => S + 12 * (p n + c n) + 11) (fun _ _ => 2) (.of_forall fun n S ε pos h => ?_)
    (by ptime) (fun _ _ _ _ _ h hS hε => ⟨h.1.mono hε, fun A hA allowed => (h.2 A (hA.trans hS) allowed).trans hε⟩)
    (fun _ _ _ _ _ h hS hε => ⟨h.1.trans hε, QIndist.mono h.2 hS hε⟩)
  have both := quantum_exchange_is_secure G advice hG _ _ _ _ (E n) _ (g n) S _ ε ε pos.le (uniform n) h.1.correct h.2
    le_rfl
  exact ⟨both.1.trans (by push_cast; linarith), QIndist.mono both.2 le_rfl (by push_cast; linarith)⟩

theorem quantum_any_stretch : QuantumAnyStretch := fun G advice admissible η hη m stretch =>
  have encryption := ThreeXors.Paper.quantum_theorem G advice admissible η hη 5 triSumAnd m triSumAnd_balanced stretch
  ⟨fun hard => quantumExchangeExists_of_encryption admissible.1 (encryption.1 hard),
    fun hard => quantumExchangeExists_of_encryption admissible.1 (subexponential_of_exponential (encryption.2 hard).1)⟩

theorem quantum_theorem : QuantumTheorem := fun G advice admissible η hη _ hd =>
  quantum_any_stretch G advice admissible η hη _ (outputs_has_polynomial_stretch hd)

theorem quantum_seven_fifths : QuantumSevenFifths := fun G advice admissible η hη =>
  quantum_any_stretch G advice admissible η hη _ (power_has_polynomial_stretch (by norm_num))

end ThreeXorsKeyExchange
