import ThreeXorsKeyExchange.QuantumStatements
import ThreeXorsKeyExchange.Main
import Shared.Quantum.Interactive.Eavesdropper
import Shared.Quantum.Circuits.Indist
import Shared.Cryptography.PublicKey.Conversions

/-! # The exchange against quantum eavesdroppers, at one length

The steps are those of the shared library for Boolean circuits. A projection is free for a Boolean circuit, while a
quantum circuit pays four gates for each bit that it rearranges, which is where the loss in size comes from. -/

noncomputable section
namespace ThreeXorsKeyExchange
open Complexity Cryptography Shared.Quantum

variable {G : Set QGate} {advice : Advice} {S T : ℕ} {δ ε : ℝ}

/-- If encryptions of any two bits look alike, then the encrypted uniform bit looks uniform, given the public key and
the ciphertext. -/
theorem qIndist_session {PK SK C : Type} [Bits PK] [Bits C] (hG : toffoliHadamard ⊆ G) {E : Encryption PK SK F2 C}
    (h : ∀ m m' : F2, QIndist G advice T ε (E.view fun _ => m) (E.view fun _ => m'))
    (le : S + 4 * len ((PK × C) × F2) ≤ T) :
    QIndist G advice S ε E.toKEM.session ((E.toKEM.session.map Prod.fst).prod (unif F2)) := by
  have session : E.toKEM.session = (unif F2).bind fun m => (E.view fun _ => m).map (·, m) :=
    E.gen.bind_comm (unif F2) fun k m => (E.enc k.1 m).map fun c => ((k.1, c), m)
  have ideal (μ : Law (PK × C)) : μ.prod (unif F2) = (unif F2).bind fun m => μ.map (·, m) :=
    μ.bind_comm (unif F2) fun v m => .pure (v, m)
  have average (m : F2) : QIndist G advice T ε (E.view fun _ => m) ((unif F2).bind fun m' => E.view fun _ => m') := by
    simpa only [Law.bind_const] using QIndist.bind (unif F2) (h m)
  rw [ideal, session]
  refine .bind _ fun m => ?_
  have proj : IsProj fun v : PK × C => (v, m) := by fun_prop
  exact (average m).map hG (proj.hasCirc (s := 0)) (by omega)

/-- The key may be replaced by one that almost always equals it, and the view by a part of it. -/
theorem qIndist_of_agree {Ω X X' : Type} [Bits X] [Bits X'] {ρ : Law Ω} {V : Ω → X} {k k' : Ω → F2} {f : X → X'}
    (hG : toffoliHadamard ⊆ G)
    (h : QIndist G advice T ε (ρ.map fun ω => (V ω, k ω)) (((ρ.map fun ω => (V ω, k ω)).map Prod.fst).prod (unif F2)))
    (hf : IsProj f) (agree : (ρ.pr fun ω => k' ω ≠ k ω) ≤ δ) (le : S + 4 * len (X' × F2) ≤ T) :
    QIndist G advice S (δ + ε) (ρ.map fun ω => (f (V ω), k' ω))
      (((ρ.map fun ω => (f (V ω), k' ω)).map Prod.fst).prod (unif F2)) :=
  ((close_map_map ρ (fun ω => (f (V ω), k' ω)) fun ω => (f (V ω), k ω)).mono
    ((ρ.pr_mono fun _ ne eq => ne (by rw [eq])).trans agree)).qIndist.trans
    (h.map hG (((hf.comp IsProj.id.fst).prodMk IsProj.id.snd).hasCirc (s := 0)) (by omega))

theorem quantum_exchange_is_secure : QuantumExchangeIsSecure := by
  intro G advice hG p c SK R E coins bob S T δ ε nonneg uniform correct secure le
  have eq (pk : Str p) : E.toKEM.encaps pk = coins.map (bob pk) := (uniform pk).symm
  have error : (E.toKEM.toProtocol coins bob).error ≤ δ := (KEM.error_toProtocol _ eq).trans correct.toKEM
  have bits : ∀ m : F2, m = 0 ∨ m = 1 := by decide
  have apart : QIndist G advice (T - 3) ε (E.view fun _ => 0) (E.view fun _ => 1) :=
    secure.qIndist_view hG (by omega)
  have hides (m m' : F2) : QIndist G advice (T - 3) ε (E.view fun _ => m) (E.view fun _ => m') := by
    rcases bits m with rfl | rfl <;> rcases bits m' with rfl | rfl
    exacts [(QIndist.refl _).mono le_rfl nonneg, apart, apart.symm, (QIndist.refl _).mono le_rfl nonneg]
  have short : len ((Str p × Str c) × F2) = p + c + 1 := by simp
  have long : len ((Fin 2 → Str p × Str c) × F2) = 2 * (p + c) + 1 := by simp
  have room : S + 4 * (2 * (p + c) + 1) + 4 * len ((Str p × Str c) × F2) ≤ T - 3 := by
    rw [short]
    omega
  have h := qIndist_session hG hides room
  let layout (v : Str p × Str c) (i : Fin 2) : Str p × Str c := if i = 0 then (v.1, 0) else (0, v.2)
  have view (a b) : (E.toKEM.toProtocol coins bob).view a b = layout (a.1, (bob a.1 b).1) :=
    funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  simp only [KEM.session, eq] at h
  rw [exchange_eq]
  refine ⟨error, ?_⟩
  show QIndist G advice S (δ + ε) (E.toKEM.toProtocol coins bob).session
    (((E.toKEM.toProtocol coins bob).session.map Prod.fst).prod (unif F2))
  simp only [Protocol.session, view]
  exact qIndist_of_agree (ρ := E.gen.prod coins) (V := fun ω => (ω.1.1, (bob ω.1.1 ω.2).1))
    (k := fun ω => (bob ω.1.1 ω.2).2) (k' := fun ω => (E.dec ω.1.2 (bob ω.1.1 ω.2).1).getD 0) (f := layout) hG h
    (.pi fun _ => .ite _ (by fun_prop) (by fun_prop)) error (by rw [long])

theorem quantum_includes_classical : QuantumIncludesClassical :=
  fun _ _ hG _ _ _ _ _ _ _ _ secure le => QIndist.indist hG secure le

end ThreeXorsKeyExchange
