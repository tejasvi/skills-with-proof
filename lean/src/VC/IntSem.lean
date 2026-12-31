/-
VC.IntSem: the meaning of the compiler's objects in whole numbers at a mark (definitions only): the value of a linear form, what one
unit adds to an output channel, the whole numbers after one stage and after the stages of a builder state.  Used by the lemma list
(VC.Lemmas) and the proofs of the template lemmas.
-/
import VC.Compile

namespace VC

/-- the sum of the terms of a linear form when column c holds the whole number val c -/
def evalTerms (t : List (ℕ × ℤ × ℤ)) (val : ℕ → ℤ) : ℤ := (t.map fun e => e.2.1 * val e.1).sum

/-- the value of a linear form when column c holds the whole number val c (at its scale) -/
def Lin.eval (L : Lin) (val : ℕ → ℤ) : ℤ := L.const + evalTerms L.terms val

/-- what a unit adds to output channel ch at a mark, as an exact rational, when every column holds a whole number val c at scale
2^-14 (normalised to val c 2^(sig-14)) and the constant anchor 1 (normalised to 2^sig): down entry times max(gate, 0) times up, the
gate and the up value being the exact sums of their rows against the normalised row (the veto part meets only zeros at a mark and is
left out) -/
def SUnit.contrib (sig anchor : ℕ) (u : SUnit) (val : ℕ → ℤ) (ch : ℕ) : ℚ :=
  let h : ℕ → ℚ := fun c => if c = anchor then pow2 sig else (val c : ℚ) * pow2 ((sig : ℤ) - 14)
  let g : ℚ := (u.gate.map fun e => e.2 * h e.1).sum
  let up : ℚ := (u.up.map fun e => e.2 * h e.1).sum
  ((u.down.lookup ch).getD 0) * max g 0 * up

/-- the whole numbers at a mark after one stage: every column gets (old value) + (sum of the contributions) / 2^-14 -/
def stageVal (sig anchor : ℕ) (us : List SUnit) (val : ℕ → ℤ) : ℕ → ℚ :=
  fun c => (val c : ℚ) + (us.map fun u => SUnit.contrib sig anchor u val c).sum * 16384

/-- the whole numbers at a mark after the stages of the layers first, ..., first + n - 1 of a builder state (rounded down; the
lemmas say that no rounding happens) -/
def runStages (sig anchor : ℕ) (s : BState) (first : ℕ) (val : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => val
  | n + 1 => fun c => (stageVal sig anchor (unitsAt s (first + n)) (runStages sig anchor s first val n) c).floor

end VC
