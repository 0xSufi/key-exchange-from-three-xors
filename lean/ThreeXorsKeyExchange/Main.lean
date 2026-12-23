import ThreeXorsKeyExchange.Statements
import ThreeXors.Paper.Main
import ThreeXors.Paper.Sanity
import Shared.Cryptography.PublicKey.Conversions
import Shared.Cryptography.PublicKey.Notions
import Shared.Cryptography.Exponential

/-! # Proofs

The encryption scheme comes from the main theorem of note 000018. The steps from encryption to key agreement are those
of the shared library. -/

noncomputable section
namespace ThreeXorsKeyExchange
open Complexity Cryptography ThreeXors.Paper

variable {PK SK C R : Type}

/-- The exchange is the library's protocol for the scheme that encrypts a uniform bit. -/
theorem exchange_eq [Zero PK] [Zero C] (E : Encryption PK SK F2 C) (coins : Law R) (bob : PK → R → C × F2) :
    exchange E coins bob = E.toKEM.toProtocol coins bob := by
  have first (t : List (PK × C)) : t.headD 0 = t.getD 0 0 := by cases t <;> rfl
  have second (t : List (PK × C)) : t.tail.headD 0 = t.getD 1 0 := by rcases t with _ | ⟨_, _ | _⟩ <;> rfl
  simp only [exchange, second]
  simp only [first]
  rfl

/-- What is sent, and what each party outputs. -/
theorem exchange_run [Zero PK] [Zero C] (E : Encryption PK SK F2 C) (coins : Law R) (bob : PK → R → C × F2)
    (a : PK × SK) (r : R) :
    (exchange E coins bob).transcript a r = [(a.1, 0), (0, (bob a.1 r).1)] ∧
    (exchange E coins bob).keyA a ((exchange E coins bob).transcript a r) = (E.dec a.2 (bob a.1 r).1).getD 0 ∧
    (exchange E coins bob).keyB r ((exchange E coins bob).transcript a r) = (bob a.1 r).2 :=
  ⟨rfl, rfl, rfl⟩

/-- Bob may toss the bit himself and pass his other coins to the encryption algorithm. -/
theorem encrypts_with_coins (E : Encryption PK SK F2 C) (coins : Law R) (enc : PK → F2 → R → C)
    (h : ∀ pk m, E.enc pk m = coins.map (enc pk m)) :
    EncryptsUniformBit E ((unif F2).prod coins) fun pk b => (enc pk b.1 b.2, b.1) := fun pk => by
  simp only [Law.prod, h, Law.bind_map, Law.map_map]

theorem exchange_is_secure : ExchangeIsSecure := by
  intro PK SK C R _ _ _ _ E coins bob S δ ε uniform correct hides
  have eq (pk : PK) : E.toKEM.encaps pk = coins.map (bob pk) := (uniform pk).symm
  have error : E.toKEM.error ≤ δ := correct.toKEM
  rw [exchange_eq]
  exact ⟨(KEM.error_toProtocol _ eq).trans error, (hides.toKEM.toProtocol eq).mono le_rfl (by linarith)⟩

/-- With an efficient encryption scheme, Bob's step is a function of the public key and fair coins, and the exchange is an
efficient protocol. The lengths of public keys and ciphertexts are computable in polynomial time. -/
theorem exchange_efficient {p s c : ℕ → ℕ} {E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))}
    (efficient : Encryption.IsEfficient E) :
    PTime enc p ∧ PTime enc c ∧ ∃ (r : ℕ → ℕ) (bob : ∀ n, Str (p n) → Str (r n) → Str (c n) × F2),
      (∀ n, EncryptsUniformBit (E n) (unif (Str (r n))) (bob n)) ∧
      Protocol.IsEfficient (fun n => exchange (E n) (unif (Str (r n))) (bob n)) := by
  obtain ⟨k, hk, -⟩ := (samplable_iff.1 efficient.gen).exists_ptime
  have hp : PTime enc p := (PSample.pure hk.fst).length
  have hc : PTime enc c := (efficient.enc.call₂ .self hk.fst (.const 0)).length
  obtain ⟨r, g, hr, hg, eq⟩ := PSample.common (e := enc) (f := fun n => (E n).toKEM.encaps)
    (ppt_iff.1 efficient.toKEM.encaps) (by ptime)
  have hg : Efficient fun n => Function.uncurry (g n) := by efficient
  refine ⟨hp, hc, r, g, fun n pk => (eq n pk).symm, ?_⟩
  obtain ⟨b, hb, le⟩ : Bounded enc fun n => Str (p n) × Str (c n) := by ptime
  obtain ⟨e, he⟩ := polyBounded_of_pbound hb
  refine ⟨efficient.gen, ?_, ?_, ⟨e, fun n m => (codeLength_eq m).trans_le ((le n m).trans (he n))⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp only [exchange_eq] <;> dsimp only [KEM.toProtocol, Encryption.toKEM] <;>
    efficient [hg.call₂, efficient.dec.call₂]

/-- Encryption gives the exchange, at either level. -/
theorem exchangeExists_of_encryption {L : Level} [L.IsStandard] (h : EncryptionExists L) : ExchangeExists L := by
  obtain ⟨p, s, c, E, efficient, secure⟩ := h
  obtain ⟨-, -, r, g, uniform, eff⟩ := exchange_efficient efficient
  refine ⟨p, s, c, r, E, g, efficient, uniform, eff, Level.of_reduces secure ?_⟩
  refine .linear (by monotonic) (by monotonic) (.const 1) (.const 0) (.const 2) (.of_forall fun n S ε _ h => ?_)
  have both := exchange_is_secure _ _ _ _ (E n) (unif (Str (r n))) (g n) (1 * S + 0) ε ε (uniform n) h.1 h.2
  exact ⟨both.1.trans (by push_cast; linarith), both.2.mono (by omega) (by push_cast; linarith)⟩

/-- Encryption from the function with m outputs, at both levels. This is Theorem 1.1 of note 000018 for the predicate
of the title. -/
theorem encryption_of_hard {m : ℕ → ℕ} (stretch : HasPolynomialStretch m) :
    (HardToInvert triSumAnd m Polynomially → EncryptionExists Polynomially) ∧
    (HardToInvert triSumAnd m Subexponentially → EncryptionExists Subexponentially) :=
  have h := for_any_predicate 5 triSumAnd m triSumAnd_balanced stretch
  ⟨fun hard => (h.1 hard).encryptionExists,
    fun hard => (CCAEncryptionExists.of_exponential (h.2 hard).1).encryptionExists⟩

theorem any_stretch_protocol : AnyStretchProtocol := fun _ stretch =>
  ⟨fun hard => exchangeExists_of_encryption ((encryption_of_hard stretch).1 hard),
    fun hard => exchangeExists_of_encryption ((encryption_of_hard stretch).2 hard)⟩

theorem any_stretch : AnyStretch := fun _ stretch =>
  ⟨fun hard => ((encryption_of_hard stretch).1 hard).keyAgreementIn,
    fun hard => ((encryption_of_hard stretch).2 hard).keyAgreementIn⟩

/-- n^σ outputs are allowed for every σ above 1. -/
theorem power_has_polynomial_stretch {σ : ℝ} (hσ : 1 < σ) : HasPolynomialStretch (power σ) :=
  ThreeXors.Paper.power_has_polynomial_stretch hσ

theorem any_exponent : AnyExponent := fun _ hσ => any_stretch _ (power_has_polynomial_stretch hσ)

theorem seven_fifths : SevenFifths := any_exponent (7 / 5) (by norm_num)

theorem protocol_theorem : ProtocolTheorem := fun _ hd hard =>
  (any_stretch_protocol _ (outputs_has_polynomial_stretch hd)).1 hard

theorem main_theorem : MainTheorem := fun _ hd => any_stretch _ (outputs_has_polynomial_stretch hd)

end ThreeXorsKeyExchange
