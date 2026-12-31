/-
VC.MarkRow: the canonical row of a mark.  Between the gate layers the row of a mark is fixed by the row the reading layers left there
(at the anchors and the separator columns) and by the whole numbers of its program's state (everywhere else: the code z 2^-14 as
bits, `codeBits`, +0 for 0): `canonRow`.  One step: a row that is canonical for the state val, plus exact added values that are 0 at
the anchors and the separator columns and (val' - val) 2^-14 elsewhere, finite and +0 or nonzero, is canonical for val'
(`canon_step`).  The reading row itself is canonical for its whole numbers (b14 is the code 1).
-/
import VC.LayerMark
import VC.Statement

open B16 NetSem NetSem2

namespace VC

/-- every code of at most 255 in size at scale 2^-14 is a bf16 number -/
theorem encOk_code (z : ℤ) (hz : |z| ≤ 255) : Cert.encOk z CODE_EXP = true := by
  have hc : CODE_EXP = -14 := rfl
  rw [hc]
  unfold Cert.encOk
  by_cases h0 : z = 0
  · simp [h0]
  · have hna : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
    have hle : z.natAbs < 256 := by
      rw [Int.abs_eq_natAbs] at hz
      omega
    have hlog : Nat.log2 z.natAbs < 8 := (Nat.log2_lt hna).mpr (by norm_num; omega)
    simp only [Bool.or_eq_true, beq_iff_eq, h0, false_or, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_cases h7 : Nat.log2 z.natAbs < 7
    · left
      exact h7
    · right
      have e : Nat.log2 z.natAbs - 7 = 0 := by omega
      rw [e, pow_zero]
      exact Nat.mod_one _

/-- the bits of the code z 2^-14 -/
def codeBits (z : ℤ) : B16 := Cert.encB z CODE_EXP

theorem codeBits_zero : codeBits 0 = 0#16 := by
  first
    | rfl
    | decide
    | simp [codeBits, Cert.encB, Cert.encode]

theorem codeBits_spec (z : ℤ) (hz : |z| ≤ 255) :
    (codeBits z).fin ∧ (codeBits z).val = (z : ℝ) * (2:ℝ) ^ (-14:ℤ) ∧ PZ (codeBits z) := by
  obtain ⟨h1, h2⟩ := Cert.encode_val z CODE_EXP (encOk_code z hz)
  have hc : CODE_EXP = -14 := rfl
  rw [hc] at h2
  refine ⟨h1, h2, ?_⟩
  by_cases h0 : z = 0
  · left
    rw [h0]
    exact codeBits_zero
  · right
    show (Cert.encB z CODE_EXP).val ≠ 0
    rw [hc, h2]
    exact mul_ne_zero (by exact_mod_cast h0) (by positivity)

/-- the bits of 2^-14 that the reading writes are the code 1 -/
theorem b14_eq : b14 = codeBits 1 := by
  first
    | rfl
    | decide

/-- **the canonical row of a mark**: the reading row's entries at the anchors and the separator columns, the code of the integer
state everywhere else -/
def canonRow (Rd : Reading) {d : ℕ} (r : Fin d → B16) (val : ℕ → ℤ) : Fin d → B16 :=
  fun c => if c.val ∈ Rd.anchors ∨ c.val ∈ Rd.sepCols then r c else codeBits (val c.val)

/-- **one step of the canonical row**: exact added values, 0 at the anchors and the separator columns and the change of the integer
state elsewhere, finite results that are +0 or nonzero: the row is canonical for the new state -/
theorem canon_step {d : ℕ} (Rd : Reading) (r : Fin d → B16) (val val' : ℕ → ℤ) (x y : Fin d → B16) (s : Fin d → ℝ)
    (hx : ∀ c, x c = canonRow Rd r val c)
    (hrPZ : ∀ c : Fin d, (c.val ∈ Rd.anchors ∨ c.val ∈ Rd.sepCols) → PZ (r c))
    (hrange : ∀ c, |val c| ≤ 255) (hrange' : ∀ c, |val' c| ≤ 255)
    (hy : ∀ c, (y c).fin ∧ (y c).val = (x c).val + s c ∧ PZ (y c))
    (hs : ∀ c : Fin d, s c = if c.val ∈ Rd.anchors ∨ c.val ∈ Rd.sepCols then 0
      else ((val' c.val - val c.val : ℤ) : ℝ) * (2:ℝ) ^ (-14:ℤ)) :
    ∀ c, y c = canonRow Rd r val' c := by
  intro c
  obtain ⟨hy1, hy2, hy3⟩ := hy c
  by_cases h : c.val ∈ Rd.anchors ∨ c.val ∈ Rd.sepCols
  · have hxc : x c = r c := by
      rw [hx c]
      unfold canonRow
      rw [if_pos h]
    have hc' : canonRow Rd r val' c = r c := by
      unfold canonRow
      rw [if_pos h]
    rw [hc']
    apply eq_of_PZ hy3 (hrPZ c h)
    rw [hy2, hs c, if_pos h, add_zero, hxc]
  · have hxc : x c = codeBits (val c.val) := by
      rw [hx c]
      unfold canonRow
      rw [if_neg h]
    have hc' : canonRow Rd r val' c = codeBits (val' c.val) := by
      unfold canonRow
      rw [if_neg h]
    rw [hc']
    obtain ⟨-, h2, -⟩ := codeBits_spec (val c.val) (hrange c.val)
    obtain ⟨-, h2', h3'⟩ := codeBits_spec (val' c.val) (hrange' c.val)
    apply eq_of_PZ hy3 h3'
    rw [hy2, hs c, if_neg h, hxc, h2, h2']
    push_cast
    ring

end VC
