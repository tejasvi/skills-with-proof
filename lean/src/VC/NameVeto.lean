/-
VC.NameVeto: lemma M8 of the plan, the name veto, in whole numbers.  At a mark where the token just before it is not the name of the
program (its name column holds 0, the constant column 1), the gate of every unit that `mkUnit` makes sums to at most -128 against the
normalised row, whatever the other columns hold within [-255, 255] (`name_veto`): the rest of the gate is at most its size bound G
(`gateG`), and the veto term is -128 K with 128 K >= G (1 + 2^-7) + 256.  So the unit adds 0 to every channel there (`contrib_veto`).
-/
import VC.EvalSum
import VC.TemplateB

namespace VC

open VC.TB

/-- the rest of a gate row against the normalised row is at most its size bound, for whole numbers of at most 255 in size -/
theorem gate_le_gateG (C : Ctx) (val : ℕ → ℤ) (hrange : ∀ c, c ≠ C.anchor → |val c| ≤ 255) :
    ∀ gate : List (ℕ × ℚ), (gate.map fun e => e.2 * hN C val e.1).sum ≤ gateG C gate
  | [] => by simp [gateG]
  | e :: rest => by
    have ih := gate_le_gateG C val hrange rest
    have hp1 := pow2_pos (C.sig : ℤ)
    have hp2 := pow2_pos ((C.sig : ℤ) - 14)
    have hb : |hN C val e.1| ≤ (if e.1 = C.anchor then pow2 C.sig else 255 * pow2 ((C.sig : ℤ) - 14)) := by
      unfold hN
      split_ifs with h
      · rw [abs_of_pos hp1]
      · rw [abs_mul, abs_of_pos hp2]
        have : |(val e.1 : ℚ)| ≤ 255 := by exact_mod_cast hrange e.1 h
        exact mul_le_mul_of_nonneg_right this hp2.le
    have he : e.2 * hN C val e.1 ≤ |e.2| * (if e.1 = C.anchor then pow2 C.sig else 255 * pow2 ((C.sig : ℤ) - 14)) :=
      calc e.2 * hN C val e.1 ≤ |e.2 * hN C val e.1| := le_abs_self _
        _ = |e.2| * |hN C val e.1| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    unfold gateG at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    linarith

theorem gateG_nonneg (C : Ctx) (gate : List (ℕ × ℚ)) : 0 ≤ gateG C gate := by
  unfold gateG
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨e, _, rfl⟩ := hx
  apply mul_nonneg (abs_nonneg _)
  split_ifs
  · exact (pow2_pos _).le
  · exact mul_nonneg (by norm_num) (pow2_pos _).le

/-- **(M8, plan L7) The name veto**: at a mark whose name column holds 0 (the token before the mark is not the program's name) and
whose constant column holds 1, with whole numbers of at most 255 in size off the anchor, the gate of every unit of the program sums to
at most -128 against the normalised row. -/
theorem name_veto (C : Ctx) (gL uL : Lin) (down : List (ℕ × ℚ)) (u : SUnit)
    (hrun : mkUnit C gL uL down = .ok u) (val : ℕ → ℤ) (hrange : ∀ c, c ≠ C.anchor → |val c| ≤ 255)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor)
    (hname : val C.nameCol = 0) (hconst : val C.constCol = 1) :
    (u.gate.map fun e => e.2 * hN C val e.1).sum ≤ -128 := by
  unfold mkUnit at hrun
  simp only at hrun
  split_ifs at hrun <;> try (cases hrun; done)
  split at hrun <;> try (cases hrun; done)
  rename_i j hj
  try simp only at hrun
  split at hrun <;> try (cases hrun; done)
  cases hrun
  have hjp := (leastFrom_spec _ _ _ _ hj).1
  simp only [decide_eq_true_eq] at hjp
  have hG0 := gateG_nonneg C (baseRows C gL uL).1
  have hle := gate_le_gateG C val hrange (baseRows C gL uL).1
  have hn : hN C val C.nameCol = 0 := by
    unfold hN
    rw [if_neg hna, hname]
    simp
  have hc : hN C val C.constCol = pow2 (CODE_EXP + (C.sig : ℤ)) := by
    unfold hN
    rw [if_neg hca, hconst]
    unfold CODE_EXP
    rw [show (C.sig : ℤ) - 14 = -14 + (C.sig : ℤ) by ring]
    simp
  simp only [vetoGate, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hn, hc, mul_zero, div_mul_cancel₀ _ (pow2_ne _)]
  linarith

/-- at such a mark the unit adds 0 to every channel -/
theorem contrib_veto (C : Ctx) (gL uL : Lin) (down : List (ℕ × ℚ)) (u : SUnit)
    (hrun : mkUnit C gL uL down = .ok u) (val : ℕ → ℤ) (hrange : ∀ c, c ≠ C.anchor → |val c| ≤ 255)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor)
    (hname : val C.nameCol = 0) (hconst : val C.constCol = 1) (ch : ℕ) :
    SUnit.contrib C.sig C.anchor u val ch = 0 := by
  have h := name_veto C gL uL down u hrun val hrange hna hca hname hconst
  show ((u.down.lookup ch).getD 0) * max ((u.gate.map fun e => e.2 * hN C val e.1).sum) 0 *
    ((u.up.map fun e => e.2 * hN C val e.1).sum) = 0
  rw [max_eq_right (by linarith)]
  ring

end VC
