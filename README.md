# Key exchange from three XORs and an AND gate

<p align="center"><img src="figures/banner.svg" width="880" alt="If Goldreich's function is hard to invert, two strangers can agree on a secret bit. Five secret bits pass through three XOR gates and one AND gate and give one public bit."></p>

<p align="center">
<a href="#the-protocol">Protocol</a> ·
<a href="#the-statements">Statements</a> ·
<a href="#prototype">Prototype</a> ·
<a href="#checking-it">Checking it</a> ·
<a href="#audit-of-the-definitions">Audit</a> ·
<a href="#limits">Limits</a>
</p>

Goldreich's function takes a secret string *s* of *n* bits. For each output, five positions are picked at random and
published together with the bit

> *s*<sub>i</sub> + *s*<sub>j</sub> + *s*<sub>k</sub> + *s*<sub>l</sub> *s*<sub>m</sub> (mod 2).

<p align="center"><img src="figures/function.svg" width="880" alt="A row of secret bits. Five are picked: three go into XOR gates and two into an AND gate. The result is one bit in a longer row of public output bits."></p>

**Theorem.** If this function, with *n*<sup>1.4</sup> outputs, is hard to invert for circuits of polynomial
size, then two parties can agree on a secret bit in two messages, in polynomial time, and no eavesdropper of polynomial
size can tell that bit from a coin toss. If the function is subexponentially hard to invert, the eavesdropper may have
subexponential size. The same holds for any number of outputs that is at least *n*<sup>σ</sup> for some σ > 1 and at
most a polynomial.

**Theorem, against quantum eavesdroppers.** The same holds with quantum circuits in place of circuits, in the
assumption and in the conclusion: if the function is hard to invert for quantum circuits of polynomial size, then no
quantum eavesdropper of polynomial size can tell the agreed bit from a coin toss. The protocol and its messages stay
classical.

Both theorems are proved in Lean 4 with Mathlib, with no axioms beyond Lean's standard three and no other assumption.
Lean's kernel and two other kernels, con-leche and nanoda, accept the proofs.

## What is new here and what is not

<p align="center"><img src="figures/proof.svg" width="880" alt="The assumption gives public-key encryption by note 000018 of crypto-notes, about 100,000 lines of Lean. Encryption gives key exchange in two messages by this folder."></p>

The hard part is not new. Note [000018](https://github.com/anthropics/crypto-notes/tree/main/notes/000018-pke-from-three-xors)
of the crypto-notes repository proves in Lean that the same assumption gives public-key encryption secure against
chosen-ciphertext attacks. That proof is about a hundred thousand lines long. This folder adds the key exchange on
top of it:

- the protocol, written out as a definition (`exchange`);
- a theorem that the protocol is as good as the encryption scheme, at every length and with no assumption
  (`exchange_is_secure`);
- the theorem above (`main_theorem`), and a second form that names the protocol (`protocol_theorem`);
- the same three against quantum eavesdroppers (`quantum_exchange_is_secure`, `quantum_theorem`), on top of the
  quantum theorem of note 000018, and a theorem that security against quantum circuits gives security against
  Boolean circuits (`quantum_includes_classical`).

The steps from encryption to key agreement use lemmas of the repository's shared library.

## The protocol

<p align="center"><img src="figures/protocol.svg" width="880" alt="Alice sends a public key. Bob encrypts a coin toss under it and sends the ciphertext. Alice decrypts. Eve reads both messages and cannot tell the key from a coin toss."></p>

1. Alice draws a pair of keys of the encryption scheme and sends the public key.
2. Bob tosses a coin, encrypts the outcome under the public key and sends the ciphertext. The outcome is his key.
3. Alice decrypts the ciphertext. The result is her key.

```lean
def exchange (E : Encryption PK SK F2 C) (coins : Law R) (bob : PK → R → C × F2) : Protocol (PK × SK) R (PK × C) F2 where
  secretA := E.gen
  secretB := coins
  messages := 2
  sayA a _ := (a.1, 0)
  sayB r t := (0, (bob (t.headD 0).1 r).1)
  keyA a t := (E.dec a.2 (t.tail.headD 0).2).getD 0
  keyB r t := (bob (t.headD 0).1 r).2
```

`t` is the list of messages so far, so `t.headD 0` is the first message and `t.tail.headD 0` the second.

`bob pk r` is Bob's ciphertext and key as a function of the public key and his coins `r`. `EncryptsUniformBit` says
that this pair is distributed as an encryption of a uniform bit, together with that bit.

## The statements

They are in [`lean/ThreeXorsKeyExchange/Statements.lean`](lean/ThreeXorsKeyExchange/Statements.lean), and the protocol
is in [`Definitions.lean`](lean/ThreeXorsKeyExchange/Definitions.lean) beside it. The quantum statements are in
[`QuantumStatements.lean`](lean/ThreeXorsKeyExchange/QuantumStatements.lean) and
[`QuantumDefinitions.lean`](lean/ThreeXorsKeyExchange/QuantumDefinitions.lean). The four files have 210 lines.

```lean
def power (σ : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ σ⌉₊

def SevenFifths : Prop :=
  (HardToInvert triSumAnd (power (7 / 5)) Polynomially → KeyAgreementIn (fun _ => 2) Polynomially) ∧
  (HardToInvert triSumAnd (power (7 / 5)) Subexponentially → KeyAgreementIn (fun _ => 2) Subexponentially)

def AnyStretch : Prop :=
  ∀ m, HasPolynomialStretch m →
    (HardToInvert triSumAnd m Polynomially → KeyAgreementIn (fun _ => 2) Polynomially) ∧
    (HardToInvert triSumAnd m Subexponentially → KeyAgreementIn (fun _ => 2) Subexponentially)
```

`HasPolynomialStretch m`, of note 000018, says that for some σ > 1 and c, and all large *n*, the number *m*(*n*) of
outputs is between *n*<sup>σ</sup> and *n*<sup>c</sup>.

| Statement | Theorem | What it says |
|:-|:-|:-|
| `AnyStretch` | `any_stretch` | One-wayness of the function with *m*(*n*) outputs gives key agreement in two messages, for any *m* with polynomial stretch. |
| `AnyExponent` | `any_exponent` | The same with *n*<sup>σ</sup> outputs, rounded up, for any σ > 1. |
| `SevenFifths` | `seven_fifths` | The same with *n*<sup>1.4</sup> outputs. |
| `MainTheorem` | `main_theorem` | The same with `outputs d n` outputs, which is about *n*<sup>1 + 1/d</sup>, for a whole number d > 0. |
| `AnyStretchProtocol` | `any_stretch_protocol` | For any *m* with polynomial stretch and at both levels, `exchange` with some efficient encryption scheme is an efficient protocol whose keys differ with small probability and whose key looks uniform to circuits of the allowed size. |
| `ProtocolTheorem` | `protocol_theorem` | Under the same assumption, `exchange` with some efficient encryption scheme is an efficient protocol whose keys differ with negligible probability and whose key looks uniform to circuits of polynomial size. |
| `ExchangeIsSecure` | `exchange_is_secure` | If the scheme errs with probability at most δ and hides a bit from circuits of size *S* up to advantage ε, then the keys differ with probability at most δ and the key is hidden from size *S* up to advantage δ + ε. |

Against quantum eavesdroppers:

```lean
def QSecure (G : Set QGate) (advice : Advice) (P : Protocol A B M F2) (S : ℕ) (ε : ℝ) : Prop :=
  QIndist G advice S ε P.session ((P.session.map Prod.fst).prod (unif F2))

def QuantumTheorem : Prop :=
  ∀ G advice, IsAdmissible G → ∀ η : ℝ, η < 1 / 2 → ∀ d, 0 < d →
    ((quantumCircuits G advice).HardToInvert triSumAnd (outputs d) η Polynomially →
      QuantumExchangeExists G advice Polynomially) ∧
    ((quantumCircuits G advice).HardToInvert triSumAnd (outputs d) η Subexponentially →
      QuantumExchangeExists G advice Subexponentially)
```

| Statement | Theorem | What it says |
|:-|:-|:-|
| `QuantumAnyStretch` | `quantum_any_stretch` | The statement of the next row for any number of outputs with polynomial stretch. |
| `QuantumSevenFifths` | `quantum_seven_fifths` | The same with *n*<sup>1.4</sup> outputs. |
| `QuantumTheorem` | `quantum_theorem` | With `outputs d n` outputs: | If no quantum circuit of the allowed size inverts the function with probability above η, then `exchange` with some efficient encryption scheme is an efficient protocol whose keys differ with negligible probability and whose key looks uniform to quantum circuits of that size. |
| `QuantumExchangeIsSecure` | `quantum_exchange_is_secure` | If the scheme errs with probability at most δ and resists quantum chosen-ciphertext attackers of size *T* up to advantage ε, then the keys differ with probability at most δ and the key is hidden from quantum circuits of size *S* up to advantage δ + ε, where *S* + 12 (*p* + *c*) + 11 ≤ *T* for public keys of *p* bits and ciphertexts of *c* bits. |
| `QuantumIncludesClassical` | `quantum_includes_classical` | A protocol that is `QSecure` at size *T* is secure in the library's sense against Boolean circuits of size *S*, where 9 *S* + 2 ≤ *T*. |

A quantum eavesdropper is a circuit over a set of gates `G`, which holds NOT, CNOT, Toffoli and Hadamard and of which
every gate is unitary. Its size counts gates and ancillas. It reads the two messages, which are classical, and one of
its qubits is measured at the end. Its advice is classical or a quantum state, and is of the same kind in the
assumption and in the conclusion.

[`Sanity.lean`](lean/ThreeXorsKeyExchange/Sanity.lean) tests the conclusions. Key agreement in two messages gives
one-way functions (`conclusion_gives_one_way_functions`) and encryption (`conclusion_gives_encryption`), so the
conclusion of the main theorem is not something that could be proved with no assumption today. The conclusion against
quantum eavesdroppers gives the conclusion of the main theorem (`quantum_conclusion_is_stronger`). For *n* =
2<sup>5u</sup>, `power (7 / 5) n` is 2<sup>7u</sup>, which is *n*<sup>1.4</sup> with nothing to round
(`power_seven_fifths`).

The assumption and the notions of security come from elsewhere:

- `HardToInvert`, `triSumAnd` and `outputs` are in `ThreeXors/Paper/Definitions.lean` of note 000018. The positions of
  an output are uniform and may repeat. Hard to invert means that no circuit of the allowed size finds a preimage with
  probability above 1/2. The lengths *n* are powers of two, and `outputs d n` is *n*<sup>1 + 1/d</sup> rounded down to a
  power of two.
- `Protocol`, `KeyAgreementIn`, `Encryption`, `Polynomially` and `Subexponentially` are in
  `Shared/Cryptography/Definitions` of the shared library. Honest parties are Turing machines without advice, and the
  eavesdropper is a family of circuits. `KeyAgreementIn (fun _ => 2) L` asks for an efficient protocol with at most
  two messages in which, at the level `L`, the keys differ with probability at most ε and Alice's key looks uniform
  to circuits of size *S* that see both messages.
- `quantumCircuits`, `IsAdmissible` and the quantum `HardToInvert` are in `ThreeXors/Paper` of note 000018. `QIndist`,
  `PostQuantumCCA`, gates and circuits are in `Shared/Quantum/Definitions` of the shared library.

## Prototype

[`prototype/`](prototype) runs the exchange between a client and a server over TCP, in C, C++ and TypeScript. It
keeps the exchange and replaces the encryption scheme, which cannot be run, by a small one on the same function. It
is **not secure**: an eavesdropper that reads a session in under a second is included. Its README says what the
prototype shows and what it does not.

<p align="center"><img src="figures/prototype.svg" width="880" alt="A session of the prototype: a public key of 4,460 bytes, then 128 ciphertexts and a confirmation, 7.3 MB, then one encrypted record each way. An eavesdropper that relays the session reads both records."></p>

In the picture the eavesdropper sits on the line, as in the last step of `prototype/test.sh`. Without it the client
talks to the server directly, and the messages are the same.

## Checking it

    NOTES=/path/to/crypto-notes MATHLIB=/path/to/mathlib4 ./check.sh

This runs the repository's checker on this folder. It compiles the proofs and all they import, compiles the
statements again in an empty folder, replays in Lean's kernel every declaration that the theorems depend on, including
the proofs of note 000018, and passes a theorem only if it proves its named statement from `propext`,
`Classical.choice` and `Quot.sound` alone. [`check.sh`](check.sh) says which commits it expects.

    NOTES=… MATHLIB=… LEAN435=/path/to/lean-4.35.0-linux ./kernels.sh

This runs the repository's audit and then two kernels other than Lean's, con-leche and nanoda, which the release of
Lean 4.35.0 ships. Each theorem is exported with everything it depends on, Mathlib and Lean's library included, and
both kernels check the export from the start. It needs `./check.sh` to have run, and Python 3.11 or later. The
inputs are in [`kernels/`](kernels).

The last runs are in [`check.log`](check.log) and [`kernels.log`](kernels.log). They used Lean 4.34.1, Mathlib at
commit `d13f23b` and crypto-notes at commit `a9d52cd`:

<p align="center"><img src="figures/checks.svg" width="880" alt="3 kernels agree: Lean, con-leche, nanoda. 3 standard axioms. 12 theorems and 5 tests. 1,190 modules compiled, none failed. 90,443 declarations exported to con-leche and nanoda."></p>

- 1190 modules compiled, none failed;
- all twelve theorems of the tables above passed, with 23,151 declarations replayed in Lean's kernel for the
  classical theorems and 24,669 for the quantum ones;
- the axioms were `propext`, `Classical.choice` and `Quot.sound`;
- a wrong proof, a theorem restated as `True` and an ill-typed definition, planted as controls, were all rejected;
- con-leche and nanoda both accepted the twelve theorems and the five tests of `Sanity.lean`, in an export of 90,443
  declarations;
- the audit passed with one listed exception, which is described below.

## Audit of the definitions

Lean checks that the proofs follow from the definitions. Whether the definitions say what the words above say is a
separate question, and this is how it was examined.

**What was read.** The twelve statements depend on definitions in 4 files of this folder, 3 files of note 000018 and 18
files of the shared library. That list was computed from the compiled statements by [`audit/Reach.lean`](audit/Reach.lean), not from the imports. Every definition
on it was read, and compared with the usual definitions of the field. They are short: the checker counts 506 lines of
statements and 2063 lines of library definitions, part of which the statements do not use. Mathlib's definitions
(real numbers, matrices, finite sums) were not read.

**What was changed.** The audit found that `exchange` reached an opaque constant of Lean's library,
`String.Internal.append`. The definition read a message as `t.getD 0 0`, and the library instance behind list
indexing also holds the text of a panic message for `l[i]!`. No value depended on it, but the definition now reads
the messages by `headD` and `tail`, which do not touch it. The shared library's Turing machine reads its input by
`x[i]?` and reaches the same constant in the same way. That file is not ours to change, so the constant is listed in
[`kernels/basis.txt`](kernels/basis.txt), as the repository's own notes list it.

**What can be run again.** `NOTES=… MATHLIB=… audit/run.sh` runs the two files of [`audit/`](audit) after
`./check.sh`, and [`audit/audit.log`](audit/audit.log) is their last output. `Reach.lean` lists the definitions
under the statements and shows through which definitions a statement reaches the opaque constant. `Axioms.lean` asks
Lean itself for the axioms under each theorem, and has it accept two theorems against their statements written out
in full.

**What was checked by machine.** The files of this folder declare no instance, notation, attribute, option or macro,
so they cannot change how a statement is read. No statement reaches any other opaque, partial or unsafe constant, or
a constant whose compiled code replaces its definition. No declaration uses `sorry`.

**What a reader should know.** None of these is an error, but each is part of what the theorems say.

- *The number of outputs.* `outputs d n` is *n*<sup>1 + 1/d</sup> for a whole number d, so it gives *n*<sup>2</sup>,
  *n*<sup>1.5</sup>, *n*<sup>1.33</sup> and so on, but not *n*<sup>1.4</sup>. An earlier version of this folder had
  only that case. `AnyStretch` now allows any number of outputs, and `power σ n` is *n*<sup>σ</sup> rounded up. The
  lengths *n* are powers of two, so *n*<sup>1.4</sup> is a whole number only when log₂ *n* is a multiple of 5.
  Each number of outputs gives its own assumption. Fewer outputs tell an attacker less, but this folder proves no
  implication from one number of outputs to another.
- *The assumption.* The level's advantage is not used: the function counts as hard if no circuit of the allowed size
  inverts it with probability above 1/2. This asks for less than the usual negligible probability, so the theorem is
  stronger. Against quantum circuits the bound is any constant η below 1/2, which asks for slightly more than the
  classical assumption does. The positions are uniform and may repeat within an output. The lengths *n* are powers of
  two.
- *Attackers have advice, parties do not.* An attacker is a family of circuits whose gates are arbitrary functions of
  two bits. Its size is its number of gates, and reading inputs and constants is free. The parties are multitape
  Turing machines that run in polynomial time and draw fair coins. Hardness against circuits is a stronger assumption
  than hardness against algorithms, and security against circuits is a stronger conclusion.
- *How data is written.* Machines read numbers in unary and strings as tables, so a string of *n* bits takes about
  *n*<sup>2</sup> bits of tape. This changes running times by a polynomial. Circuits read the bits themselves. The
  classes `Bits` and `Coded` leave the encoding to an instance, so an instance is part of a statement. The statements
  here use only the library's instances for bits, strings, pairs and tables.
- *Whose key.* `Secure` is about Alice's key. Bob's key equals it except with the probability bounded beside it.
- *Levels.* `Polynomially` means that for every c and all large *n*, circuits of size *n*<sup>c</sup> have advantage at
  most *n*<sup>-c</sup>. `Subexponentially` means that for some δ > 0 and all large *n*, circuits of size
  2<sup>*n*^δ</sup> have advantage at most 2<sup>-*n*^δ</sup>. In the assumption *n* is the length of the function's
  input. In the conclusion it is the security parameter, and the statements do not say how the two are related.
- *Quantum circuits.* Every gate of `G` costs one step, whatever its size. The theorem holds for every `G` that is
  allowed, but for a `G` with very large gates the assumption is false and the theorem says nothing. The finite
  universal sets and the set of all gates on at most three qubits are allowed. `quantum_exchange_is_secure` assumes
  security against chosen-ciphertext attacks because that is what note 000018 provides. The exchange needs less.
- *Probabilities.* A `Law` is a distribution of finite support with real probabilities. A party samples exactly, from
  fair coins.

**What was not done.** The definitions of note 000018 were compared with the usual notions, not line by line with
its paper. The proofs were not read, since the kernels check them.

## Limits

<p align="center"><img src="figures/stretch.svg" width="880" alt="With n to the power sigma outputs, the known attacks take time about exp(n to the power 3 minus 2 sigma): exp(n to the 0.2) at n to the 1.4 outputs, and polynomial time from n to the 1.5 outputs on."></p>

The figure draws the running time of the known algorithms that tell the outputs from random bits. The output agrees
with the sum of its three XOR inputs three times in four, so the algorithms that refute random 3-XOR apply
(Raghavendra, Rao and Schramm, 2017). With *n*<sup>σ</sup> outputs and σ below 1.5 they take time about
exp(*n*<sup>3 − 2σ</sup>).

- **The assumption is unproven.** It is of interest below *n*<sup>1.5</sup> outputs, as at *n*<sup>1.4</sup>, where
  no polynomial-time attack is known. From about *n*<sup>1.5</sup> outputs on, attacks in polynomial time are known,
  so there the assumption is likely false and the theorem then says nothing. Below
  *n*<sup>1.5</sup> there are attacks in subexponential time, for instance about exp(*n*<sup>0.2</sup>) at
  *n*<sup>1.4</sup> outputs, so the function is not exponentially hard. [`experiments/`](experiments) runs such an attack
  at toy size.
- **Nobody will run this protocol.** The encryption scheme of note 000018 has keys of λ<sup>C</sup> bits for a constant
  C above 2^2^2^2^42000. The theorem is about what key exchange requires, not about a usable system.
- **The eavesdropper only listens.** Key agreement here is against a passive attacker, as in Diffie and Hellman's
  setting. Nothing is authenticated.
- **Quantum hardness is a further assumption.** The quantum theorem assumes that the function is hard for quantum
  circuits. That is believed by analogy with the classical case, with less study behind it. The parties and the
  messages are classical, and the eavesdropper cannot query the parties in superposition, since it only listens.
- **One bit.** The parties agree on one bit. Longer keys follow by repeating the protocol, which is not formalized here.
- **The theorems say that a protocol exists.** `protocol_theorem` fixes the protocol's shape, but the encryption scheme
  inside it is the one whose existence note 000018 proves.
- **The definitions are trusted.** The audit above is one reading by the author of the proofs, not an independent
  review. The shared library tests its definitions in its `Sanity` folder.
- **The kernels share a front end.** The three kernels check the same compiled terms. That those terms are what the
  source text says rests on Lean's elaborator and on the exporter, which only Lean itself provides.

## Figures

The pictures are SVG files in [`figures/`](figures), written by [`figures/make.py`](figures/make.py). Each number in
them is copied from this README, from the prototype's README or from the two logs.
