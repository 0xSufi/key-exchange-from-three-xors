import ThreeXorsKeyExchange.Sanity

/-! Prints the axioms under each theorem, and has Lean accept two theorems against their statements written out. -/

#print axioms ThreeXorsKeyExchange.any_stretch
#print axioms ThreeXorsKeyExchange.any_stretch_protocol
#print axioms ThreeXorsKeyExchange.any_exponent
#print axioms ThreeXorsKeyExchange.seven_fifths
#print axioms ThreeXorsKeyExchange.main_theorem
#print axioms ThreeXorsKeyExchange.protocol_theorem
#print axioms ThreeXorsKeyExchange.exchange_is_secure
#print axioms ThreeXorsKeyExchange.quantum_any_stretch
#print axioms ThreeXorsKeyExchange.quantum_seven_fifths
#print axioms ThreeXorsKeyExchange.quantum_theorem
#print axioms ThreeXorsKeyExchange.quantum_exchange_is_secure
#print axioms ThreeXorsKeyExchange.quantum_includes_classical
#print axioms ThreeXorsKeyExchange.conclusion_gives_one_way_functions
#print axioms ThreeXorsKeyExchange.conclusion_gives_encryption
#print axioms ThreeXorsKeyExchange.quantum_conclusion_is_stronger
#print axioms ThreeXorsKeyExchange.power_seven_fifths
#print axioms ThreeXorsKeyExchange.exchange_gives_key_agreement
#print axioms ThreeXors.Paper.for_any_predicate
#print axioms ThreeXors.Paper.quantum_theorem

open ThreeXors.Paper Cryptography in
#check (ThreeXorsKeyExchange.seven_fifths :
  (HardToInvert triSumAnd (fun n => ⌈(n : ℝ) ^ (7 / 5 : ℝ)⌉₊) Polynomially → KeyAgreementIn (fun _ => 2) Polynomially) ∧
  (HardToInvert triSumAnd (fun n => ⌈(n : ℝ) ^ (7 / 5 : ℝ)⌉₊) Subexponentially →
    KeyAgreementIn (fun _ => 2) Subexponentially))

open ThreeXors.Paper Cryptography in
#check (ThreeXorsKeyExchange.quantum_any_stretch : ∀ G advice, IsAdmissible G → ∀ η : ℝ, η < 1 / 2 →
  ∀ m, HasPolynomialStretch m →
    ((quantumCircuits G advice).HardToInvert triSumAnd m η Polynomially →
      ThreeXorsKeyExchange.QuantumExchangeExists G advice Polynomially) ∧
    ((quantumCircuits G advice).HardToInvert triSumAnd m η Subexponentially →
      ThreeXorsKeyExchange.QuantumExchangeExists G advice Subexponentially))
