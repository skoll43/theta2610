import Std

/-!
# AllTwistedBooleanLemmas: Boolean Ingredients for an All-Twisted Ribbon Construction

Integrated from the collaborator's verified `theta2610_all_twisted_boolean_lemmas` package
(SHA-256 `35116faac185bbd697e444a338673a24ff0a700434ca92f5962bb82f98b86cf0`).

These lemmas do not assert that a thrackle produces the intersection form below,
or that the form determines an Euler characteristic. Those are separate obligations.
The state convention is explicit: cross an edge, xor its twist into the side bit,
then turn at the arrival vertex according to that bit.
-/

namespace AllTwistedBoolean

def bandStep {Dart : Type} (across : Dart → Dart)
    (turn : Bool → Dart → Dart) (twist : Dart → Bool)
    (state : Dart × Bool) : Dart × Bool :=
  let arrival := across state.1
  let side := Bool.xor state.2 (twist state.1)
  (turn side arrival, side)

def switchState {Dart : Type} (color : Dart → Bool)
    (state : Dart × Bool) : Dart × Bool :=
  (state.1, Bool.xor state.2 (color state.1))

def switchedTwist {Dart : Type} (across : Dart → Dart)
    (twist color : Dart → Bool) (dart : Dart) : Bool :=
  Bool.xor (Bool.xor (twist dart) (color dart)) (color (across dart))

def switchedTurn {Dart : Type} (turn : Bool → Dart → Dart)
    (color : Dart → Bool) (side : Bool) (dart : Dart) : Dart :=
  turn (Bool.xor side (color dart)) dart

theorem switchState_involutive {Dart : Type} (color : Dart → Bool)
    (state : Dart × Bool) :
    switchState color (switchState color state) = state := by
  rcases state with ⟨dart, side⟩
  cases h : color dart <;> cases side <;> simp [switchState, h]

theorem switching_conjugates_steps {Dart : Type}
    (across : Dart → Dart) (turn : Bool → Dart → Dart)
    (twist color : Dart → Bool)
    (color_preserved : ∀ side dart, color (turn side dart) = color dart)
    (state : Dart × Bool) :
    switchState color (bandStep across turn twist state) =
      bandStep across (switchedTurn turn color)
        (switchedTwist across twist color) (switchState color state) := by
  rcases state with ⟨dart, side⟩
  simp only [switchState, bandStep, switchedTurn, switchedTwist]
  rw [color_preserved]
  generalize color dart = departureColor
  generalize color (across dart) = arrivalColor
  generalize twist dart = edgeTwist
  cases side <;> cases departureColor <;> cases arrivalColor <;> cases edgeTwist <;> rfl

def follow {State : Type} (step : State → State) : Nat → State → State
  | 0, state => state
  | count + 1, state => step (follow step count state)

theorem switching_conjugates_walks {Dart : Type}
    (across : Dart → Dart) (turn : Bool → Dart → Dart)
    (twist color : Dart → Bool)
    (color_preserved : ∀ side dart, color (turn side dart) = color dart)
    (count : Nat) (state : Dart × Bool) :
    switchState color (follow (bandStep across turn twist) count state) =
      follow (bandStep across (switchedTurn turn color)
        (switchedTwist across twist color)) count (switchState color state) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [follow, follow, switching_conjugates_steps across turn twist color color_preserved, ih]

theorem bipartite_clears_all_twists {Dart : Type}
    (across : Dart → Dart) (color : Dart → Bool)
    (opposite_colors : ∀ dart, color dart ≠ color (across dart)) :
    switchedTwist across (fun _ => true) color = (fun _ => false) := by
  funext dart
  have different := opposite_colors dart
  cases departure : color dart <;> cases arrival : color (across dart) <;>
    simp_all [switchedTwist]

def switchedEdgeTwist {Vertex Edge : Type} (endpoints : Edge → Vertex × Vertex)
    (color : Vertex → Bool) (twist : Edge → Bool) (edge : Edge) : Bool :=
  Bool.xor (Bool.xor (twist edge) (color (endpoints edge).1))
    (color (endpoints edge).2)

theorem bipartite_clears_edge_twists {Vertex Edge : Type}
    (endpoints : Edge → Vertex × Vertex) (color : Vertex → Bool)
    (opposite_colors : ∀ edge, color (endpoints edge).1 ≠ color (endpoints edge).2) :
    switchedEdgeTwist endpoints color (fun _ => true) = (fun _ => false) := by
  funext edge
  have different := opposite_colors edge
  cases departure : color (endpoints edge).1 <;>
    cases arrival : color (endpoints edge).2 <;> simp_all [switchedEdgeTwist]

def parityRow {Cycle : Type} (lengthParity : Cycle → Bool)
    (cycle : Cycle) : Cycle → Bool :=
  fun other => lengthParity cycle && lengthParity other

theorem parityRow_has_only_two_values {Cycle : Type}
    (lengthParity : Cycle → Bool) (cycle : Cycle) :
    parityRow lengthParity cycle = (fun _ => false) ∨
      parityRow lengthParity cycle = lengthParity := by
  cases h : lengthParity cycle with
  | false =>
    left
    funext other
    simp [parityRow, h]
  | true =>
    right
    funext other
    simp [parityRow, h]

theorem all_even_gives_zero_form {Cycle : Type} (lengthParity : Cycle → Bool)
    (all_even : ∀ cycle, lengthParity cycle = false) :
    ∀ first second, parityRow lengthParity first second = false := by
  intro first second
  simp [parityRow, all_even]

theorem same_row_iff_same_parity {Cycle : Type} (lengthParity : Cycle → Bool)
    (oddCycle : Cycle) (is_odd : lengthParity oddCycle = true)
    (first second : Cycle) :
    parityRow lengthParity first = parityRow lengthParity second ↔
      lengthParity first = lengthParity second := by
  constructor
  · intro equal_rows
    have at_odd := congrFun equal_rows oddCycle
    simpa [parityRow, is_odd] using at_odd
  · intro equal_parities
    funext other
    simp [parityRow, equal_parities]

theorem zero_row_iff_even {Cycle : Type} (lengthParity : Cycle → Bool)
    (oddCycle : Cycle) (is_odd : lengthParity oddCycle = true) (cycle : Cycle) :
    parityRow lengthParity cycle = (fun _ => false) ↔ lengthParity cycle = false := by
  constructor
  · intro zero_row
    have at_odd := congrFun zero_row oddCycle
    simpa [parityRow, is_odd] using at_odd
  · intro is_even
    funext other
    simp [parityRow, is_even]

end AllTwistedBoolean
