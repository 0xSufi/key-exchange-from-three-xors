import ThreeXorsKeyExchange.Definitions
import Shared.Quantum.Definitions.Efficient

/-! # Quantum eavesdroppers

The protocol and its messages are classical. The eavesdropper is a quantum circuit of the shared library, over a set
of gates `G` and with classical or quantum advice. -/

noncomputable section
namespace ThreeXorsKeyExchange
open Complexity Cryptography Shared.Quantum

/-- Alice's key looks uniform to a quantum circuit of size `S` that sees all the messages: no such circuit tells the
messages and her key from the messages and an independent uniform bit with advantage above `ε`. This is the library's
`Protocol.Secure` with quantum circuits in place of Boolean ones. -/
def QSecure (G : Set QGate) (advice : Advice) {A B M : Type} [Bits M] (P : Protocol A B M F2) (S : ℕ) (ε : ℝ) : Prop :=
  QIndist G advice S ε P.session ((P.session.map Prod.fst).prod (unif F2))

end ThreeXorsKeyExchange
