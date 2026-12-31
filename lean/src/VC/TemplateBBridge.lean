/-
VC.TemplateBBridge: two facts of the bf16 bridge for Template B, where the evaluated integers and the final state reach 255 (Template
A's versions, VC.WriterBridge and VC.EvalBridge2, assume at most 16).
* `TBB.writer_unitsAt255`: at a mark where the final state z holds a value of at most 255, every unit of the answer writer
  (`writerUnits`) is made by `mkUnit` with the gate 1 or z - x and the up 1, so it meets M2's hypotheses (the gate at most 256, the
  up value 1, the product at most 256).
* `TBB.evalConst_units255`: the units of one evaluation of a fixed table with values in [0, 256), at an integer z <= zh <= 255, meet
  M2's hypotheses, write only the output column, add whole multiples of 2^-14 (`UnitAt`), and the sizes of their contributions add up
  to at most 2^24 units of 2^-14.  The budget is TB.downsum_le: |g(0)| + Σ_{x < zh} (zh - x) |d2c g x| <= 16,646,655 < 2^24, since the
  ramp at x contributes (z - x)_+ |d2c g x| <= (zh - x) |d2c g x| units.
* `TBB.evaluate_units255`: the same for `evaluate` on a table of constants (Template B's tables of residues, classes and stages),
  with n <= 256 from evaluate's own check.
-/
import VC.WriterBridge
import VC.TemplateBDownSum
import VC.EvalSum

open scoped BigOperators
open B16 NetSem NetSem2

namespace VC

namespace TBB

/-- **the writer's units meet M2** at a mark where the final state holds a value of at most 255 -/
theorem writer_unitsAt255 (C : Ctx) (lib : AnsLib) (z : Lin) (labels : List (Option String)) (us : List SUnit)
    (hrun : writerUnits C lib z labels = .ok us) (val : ℕ → ℤ) (hz : FormOK C z) (hz255 : z.eval val ≤ 255) :
    ∀ u ∈ us, ∃ (gL uL : Lin) (down : List (ℕ × ℚ)), mkUnit C gL uL down = .ok u ∧ FormOK C gL ∧ FormOK C uL ∧
      gL.eval val ≤ 256 ∧ (∃ (mb : ℤ) (tb : ℕ), uL.eval val = mb * 2 ^ tb ∧ |mb| ≤ 256 ∧ tb ≤ 100) ∧
      (0 < gL.eval val → ∃ (mm : ℤ) (t : ℕ), gL.eval val * uL.eval val = mm * 2 ^ t ∧ |mm| ≤ 256 ∧ t ≤ 100) := by
  have hone : ∀ (gL : Lin) (down : List (ℕ × ℚ)) (u : SUnit), mkUnit C gL (Lin.ofConst 1) down = .ok u → FormOK C gL →
      gL.eval val ≤ 255 → ∃ (gL' uL : Lin) (down' : List (ℕ × ℚ)), mkUnit C gL' uL down' = .ok u ∧ FormOK C gL' ∧
        FormOK C uL ∧ gL'.eval val ≤ 256 ∧ (∃ (mb : ℤ) (tb : ℕ), uL.eval val = mb * 2 ^ tb ∧ |mb| ≤ 256 ∧ tb ≤ 100) ∧
        (0 < gL'.eval val → ∃ (mm : ℤ) (t : ℕ), gL'.eval val * uL.eval val = mm * 2 ^ t ∧ |mm| ≤ 256 ∧ t ≤ 100) :=
    fun gL down u hu hg hle => ⟨gL, Lin.ofConst 1, down, hu, hg, FormOK.ofConst C 1, by omega,
      ⟨1, 0, by rw [Lin.eval_ofConst]; norm_num, by norm_num, by norm_num⟩,
      fun hpos => ⟨gL.eval val, 0, by rw [Lin.eval_ofConst]; ring, by rw [abs_of_pos hpos]; omega, by norm_num⟩⟩
  have hramp : ∀ x : ℕ, (z.plus (Lin.ofConst (-(x : ℤ)))).eval val ≤ 255 := by
    intro x
    rw [Lin.eval_plus _ _ hz.2, Lin.eval_ofConst]
    omega
  unfold writerUnits at hrun
  obtain ⟨vecs, hvecs, h2⟩ := bind_ok hrun
  simp only at h2
  by_cases hv : ((vecs.getD 0 []).any fun (x : ℤ) => decide (x ≠ 0)) = true
  · rw [if_pos hv] at h2
    obtain ⟨c0, hc0, h3⟩ := bind_ok h2
    obtain ⟨u0, hu0, rfl⟩ := fmap_ok hc0
    obtain ⟨rs, hrs, h4⟩ := bind_ok h3
    split_ifs at h4 with hmx
    · obtain ⟨r, hr, _⟩ := bind_ok h4
      cases hr
    · cases h4
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · rw [List.mem_singleton] at h
        rw [h]
        exact hone _ _ _ hu0 (FormOK.ofConst C 1) (by rw [Lin.eval_ofConst]; norm_num)
      · obtain ⟨x, _, hxu⟩ := f2_mem_right (mapM_ok _ _ _ hrs) u h
        exact hone _ _ _ hxu (FormOK.plus hz (FormOK.ofConst C _)) (hramp x)
  · rw [if_neg hv] at h2
    obtain ⟨c0, hc0, h3⟩ := bind_ok h2
    cases hc0
    obtain ⟨rs, hrs, h4⟩ := bind_ok h3
    split_ifs at h4 with hmx
    · obtain ⟨r, hr, _⟩ := bind_ok h4
      cases hr
    · cases h4
      intro u hu
      rw [List.nil_append] at hu
      obtain ⟨x, _, hxu⟩ := f2_mem_right (mapM_ok _ _ _ hrs) u hu
      exact hone _ _ _ hxu (FormOK.plus hz (FormOK.ofConst C _)) (hramp x)

/-- a sum over related lists, term by term -/
theorem sum_le_forall2_pt {α β : Type} {R : α → β → Prop} (G : β → ℚ) (F : α → ℚ) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → (∀ x ∈ xs, ∀ y, R x y → G y ≤ F x) →
      (ys.map G).sum ≤ (xs.map F).sum
  | _, _, .nil, _ => le_refl _
  | _, _, @List.Forall₂.cons _ _ _ a b _ _ h t, hFG => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact add_le_add (hFG a (by simp) b h) (sum_le_forall2_pt G F t (fun x hx y hxy => hFG x (by simp [hx]) y hxy))

/-- a sum over `List.range n` of whole numbers, as the cast of the Finset sum -/
theorem sum_range_list_cast (f : ℕ → ℤ) : ∀ n : ℕ,
    ((List.range n).map fun x => ((f x : ℤ) : ℚ)).sum = ((∑ x ∈ Finset.range n, f x : ℤ) : ℚ)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_list_cast f n, Finset.sum_range_succ]
    simp

/-- **the units of one evaluation of a fixed table** with values in [0, 256), at an integer z <= zh <= 255: each meets M2's
hypotheses and writes only the output column a whole multiple of 2^-14 (`UnitAt`), and the sizes of their contributions add up to at
most 2^24 units of 2^-14 (TB.downsum_le) -/
theorem evalConst_units255 (C : Ctx) (val : ℕ → ℤ) (z : Lin) (g : List ℤ) (outCol : ℕ) (zh : ℕ) (us : List SUnit)
    (hrun : evalConst C z g outCol (pow2 CODE_EXP / 128) (List.range zh) = .ok us) (hz : FormOK C z)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) (hzz : z.eval val ≤ zh) (hzh : zh ≤ 255)
    (hg : ∀ v ∈ g, 0 ≤ v ∧ v < 256) :
    (∀ u ∈ us, UnitAt C val outCol u) ∧
      (us.map fun u => |SUnit.contrib C.sig C.anchor u val outCol|).sum ≤ 2 ^ 24 * pow2 (-14) := by
  unfold evalConst at hrun
  obtain ⟨c0, hc0, h2⟩ := bind_ok hrun
  obtain ⟨rs, hrs, h3⟩ := bind_ok h2
  cases h3
  have hF0 := mapM_ok _ _ _ hc0
  have hFr := mapM_ok _ _ _ hrs
  have hgx : ∀ x : ℕ, FormOK C (z.plus (Lin.ofConst (-(x : ℤ)))) := fun x => FormOK.plus hz (FormOK.ofConst C _)
  have hgxv : ∀ x : ℕ, (z.plus (Lin.ofConst (-(x : ℤ)))).eval val = z.eval val - x := by
    intro x
    rw [Lin.eval_plus _ _ hz.2, Lin.eval_ofConst]
    ring
  -- the constant units
  have hU0 : ∀ u ∈ c0, UnitAt C val outCol u := by
    intro u hu
    obtain ⟨part, _, hpu⟩ := f2_mem_right hF0 u hu
    exact (unitAt_part C val (Lin.ofConst 1) outCol part u hpu (FormOK.ofConst C 1) hna hca hnexp hname hconst
      (by rw [Lin.eval_ofConst]; norm_num)).1
  have hS0 : (c0.map fun u => |SUnit.contrib C.sig C.anchor u val outCol|).sum ≤
      pow2 (-14) * ((|g.getD 0 0| : ℤ) : ℚ) := by
    rw [sum_forall2 (fun (part : ℤ) => pow2 (-14) * (|(part : ℚ)| * max (((Lin.ofConst 1).eval val : ℤ) : ℚ) 0)) _ hF0
      (fun part _ u hpu => (unitAt_part C val (Lin.ofConst 1) outCol part u hpu (FormOK.ofConst C 1) hna hca hnexp hname
        hconst (by rw [Lin.eval_ofConst]; norm_num)).2)]
    rw [Lin.eval_ofConst, List.sum_map_mul_left]
    have hm : max (((1 : ℤ) : ℚ)) 0 = 1 := by norm_num
    simp only [hm, mul_one]
    have habs : ((if g.getD 0 0 ≠ 0 then split8 (g.getD 0 0) else []).map fun (part : ℤ) => |(part : ℚ)|).sum ≤
        ((|g.getD 0 0| : ℤ) : ℚ) := by
      split_ifs
      · exact le_of_eq (by rw [sum_abs_cast, split8_abs])
      · simp only [List.map_nil, List.sum_nil]
        positivity
    exact mul_le_mul_of_nonneg_left habs (pow2_pos _).le
  -- the ramps
  have hUr : ∀ r ∈ rs, ∀ u ∈ r, UnitAt C val outCol u := by
    intro r hr u hu
    obtain ⟨x, _, hxr⟩ := f2_mem_right hFr r hr
    obtain ⟨part, _, hpu⟩ := f2_mem_right (mapM_ok _ _ _ hxr) u hu
    exact (unitAt_part C val _ outCol part u hpu (hgx x) hna hca hnexp hname hconst (by rw [hgxv]; omega)).1
  have hSr : ∀ x ∈ List.range zh, ∀ r, ((if d2c g x ≠ 0 then split8 (d2c g x) else []).mapM fun (part : ℤ) =>
      mkUnit C (z.plus (Lin.ofConst (-(x : ℤ)))) (Lin.ofConst 1) [(outCol, pow2 CODE_EXP / 128 * (part : ℚ))]) = .ok r →
      (r.map fun u => |SUnit.contrib C.sig C.anchor u val outCol|).sum ≤
        pow2 (-14) * (((((zh - x : ℕ) : ℤ) * |d2c g x|) : ℤ) : ℚ) := by
    intro x hx r hxr
    have hxlt : x < zh := List.mem_range.mp hx
    rw [sum_forall2 (fun (part : ℤ) => pow2 (-14) * (|(part : ℚ)| * max ((z.plus (Lin.ofConst (-(x : ℤ)))).eval val : ℚ) 0))
      _ (mapM_ok _ _ _ hxr)
      (fun part _ u hpu => (unitAt_part C val _ outCol part u hpu (hgx x) hna hca hnexp hname hconst
        (by rw [hgxv]; omega)).2)]
    rw [List.sum_map_mul_left]
    -- the ramp's gate (z - x)_+ is at most zh - x
    have hmx : max ((z.plus (Lin.ofConst (-(x : ℤ)))).eval val : ℚ) 0 ≤ (((zh - x : ℕ) : ℤ) : ℚ) := by
      rw [hgxv]
      exact max_le (Int.cast_le.mpr (by omega)) (by positivity)
    have hab : ((if d2c g x ≠ 0 then split8 (d2c g x) else []).map fun (part : ℤ) => |(part : ℚ)|).sum =
        ((|d2c g x| : ℤ) : ℚ) := by
      split_ifs with hd
      · rw [sum_abs_cast, split8_abs]
      · rw [not_not.mp hd]
        simp
    have habs : ((if d2c g x ≠ 0 then split8 (d2c g x) else []).map fun (part : ℤ) =>
        |(part : ℚ)| * max ((z.plus (Lin.ofConst (-(x : ℤ)))).eval val : ℚ) 0).sum ≤
        (((((zh - x : ℕ) : ℤ) * |d2c g x|) : ℤ) : ℚ) := by
      rw [List.sum_map_mul_right, hab, Int.cast_mul]
      calc ((|d2c g x| : ℤ) : ℚ) * max ((z.plus (Lin.ofConst (-(x : ℤ)))).eval val : ℚ) 0
          ≤ ((|d2c g x| : ℤ) : ℚ) * (((zh - x : ℕ) : ℤ) : ℚ) := mul_le_mul_of_nonneg_left hmx (by positivity)
        _ = (((zh - x : ℕ) : ℤ) : ℚ) * ((|d2c g x| : ℤ) : ℚ) := mul_comm _ _
    exact mul_le_mul_of_nonneg_left habs (pow2_pos _).le
  refine ⟨fun u hu => ?_, ?_⟩
  · rcases List.mem_append.mp hu with h | h
    · exact hU0 u h
    · obtain ⟨r, hr, hur⟩ := List.mem_flatten.mp h
      exact hUr r hr u hur
  · rw [List.map_append, List.sum_append, sum_flatten_map]
    have hrs' : (rs.map fun r => (r.map fun u => |SUnit.contrib C.sig C.anchor u val outCol|).sum).sum ≤
        pow2 (-14) * ((∑ x ∈ Finset.range zh, ((zh - x : ℕ) : ℤ) * |d2c g x| : ℤ) : ℚ) := by
      refine le_of_le_of_eq (sum_le_forall2_pt _ (fun x => pow2 (-14) * (((((zh - x : ℕ) : ℤ) * |d2c g x|) : ℤ) : ℚ)) hFr
        (fun x hx r hxr => hSr x hx r hxr)) ?_
      rw [List.sum_map_mul_left]
      congr 1
      exact sum_range_list_cast _ zh
    have hdQ : ((|g.getD 0 0| + ∑ x ∈ Finset.range zh, ((zh - x : ℕ) : ℤ) * |d2c g x| : ℤ) : ℚ) ≤
        ((16646655 : ℤ) : ℚ) :=
      Int.cast_le.mpr (TB.downsum_le g zh hzh hg)
    calc _ ≤ pow2 (-14) * ((|g.getD 0 0| : ℤ) : ℚ) +
          pow2 (-14) * ((∑ x ∈ Finset.range zh, ((zh - x : ℕ) : ℤ) * |d2c g x| : ℤ) : ℚ) := add_le_add hS0 hrs'
      _ = pow2 (-14) * ((|g.getD 0 0| + ∑ x ∈ Finset.range zh, ((zh - x : ℕ) : ℤ) * |d2c g x| : ℤ) : ℚ) := by
          rw [Int.cast_add]; ring
      _ ≤ pow2 (-14) * ((16646655 : ℤ) : ℚ) := mul_le_mul_of_nonneg_left hdQ (pow2_pos _).le
      _ ≤ pow2 (-14) * 2 ^ 24 := mul_le_mul_of_nonneg_left (by norm_num) (pow2_pos _).le
      _ = 2 ^ 24 * pow2 (-14) := mul_comm _ _

/-- **the facts of the bf16 bridge for the units of one evaluation of a table of constants** with values in [0, 256) (Template B's
tables of residues, classes and stages), at an integer of at most the evaluation's own bound zh <= n - 1 <= 255 -/
theorem evaluate_units255 (C : Ctx) (z : Lin) (table : List Lin) (outCol : ℕ) (us : List SUnit)
    (hrun : evaluate C z table outCol CODE_EXP = .ok us) (val : ℕ → ℤ)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1)
    (hz : FormOK C z) (htc : table.all (fun g => g.terms.isEmpty) = true)
    (hzh : z.eval val ≤ z.hi.getD ((table.length : ℤ) - 1))
    (hts : ∀ i < table.length, 0 ≤ (table.getD i default).eval val ∧ (table.getD i default).eval val < 256) :
    (∀ u ∈ us, UnitAt C val outCol u) ∧
      (us.map fun u => |SUnit.contrib C.sig C.anchor u val outCol|).sum ≤ 2 ^ 24 * pow2 (-14) := by
  unfold evaluate at hrun
  simp only at hrun
  -- the branch of tables with terms is closed by htc; the two checks fail into errors
  split_ifs at hrun with c1 c2
  -- the checks passed: the integer's bound lies in [0, n - 1] and n <= 256
  have hzh' : z.hi.getD ((table.length : ℤ) - 1) ≤ (table.length : ℤ) - 1 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at c1
    omega
  apply evalConst_units255 C val z _ outCol _ us hrun hz hna hca hnexp hname hconst (by omega) (by omega)
  intro v hv
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hv
  have hi' : i < table.length := by simpa using hi
  have e : v = (table.getD i default).eval val := by
    rw [← getD_const_eval table htc i val, List.getD_eq_getElem _ _ hi, hiv]
  rw [e]
  exact hts i hi'

theorem ofConst_terms_nil (c : ℤ) : (Lin.ofConst c).terms = [] := by
  unfold Lin.ofConst
  rw [(TB.make_const_terms _ _ _ _ _).2]
  simp

/-- `evaluate_units255` for a table of constants written `vals.map Lin.ofConst` -/
theorem evaluate_units255_ofConst (C : Ctx) (z : Lin) (vals : List ℤ) (outCol : ℕ) (us : List SUnit)
    (hrun : evaluate C z (vals.map Lin.ofConst) outCol CODE_EXP = .ok us) (val : ℕ → ℤ)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) (hz : FormOK C z)
    (hzh : z.eval val ≤ z.hi.getD ((vals.length : ℤ) - 1)) (hv : ∀ v ∈ vals, 0 ≤ v ∧ v < 256) :
    (∀ u ∈ us, UnitAt C val outCol u) ∧
      (us.map fun u => |SUnit.contrib C.sig C.anchor u val outCol|).sum ≤ 2 ^ 24 * pow2 (-14) := by
  refine evaluate_units255 C z _ outCol us hrun val hna hca hnexp hname hconst hz ?_ (by rw [List.length_map]; exact hzh) ?_
  · rw [List.all_eq_true]
    intro L hL
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hL
    simp [ofConst_terms_nil]
  · intro i hi
    have hi' : i < vals.length := by simpa using hi
    rw [List.getD_eq_getElem _ _ hi, List.getElem_map, Lin.eval_ofConst]
    exact hv _ (List.getElem_mem hi')

/-! ## The two propositions of Template B's assembly, word for word (`TB.EvalUnitsB`, `TB.WriterUnitsB` of VC.TemplateBJobs) -/

/-- the bf16 bridge for the units of one evaluation of a constant table with values in [0, 256) at a form in the table's range:
the type is `TB.EvalUnitsB` -/
theorem evalUnitsB_holds : ∀ (C : Ctx) (z : Lin) (tab : List ℤ) (outCol : ℕ) (us : List SUnit) (val : ℕ → ℤ),
    evaluate C z (tab.map Lin.ofConst) outCol CODE_EXP = .ok us →
    C.nameCol ≠ C.anchor → C.constCol ≠ C.anchor → C.nameExp = CODE_EXP →
    val C.nameCol = 1 → val C.constCol = 1 → FormOK C z →
    0 ≤ z.eval val → z.eval val ≤ z.hi.getD ((tab.length : ℤ) - 1) → (∀ x ∈ tab, 0 ≤ x ∧ x < 256) →
    (∀ u ∈ us, UnitAt C val outCol u) ∧
      (us.map fun u => |SUnit.contrib C.sig C.anchor u val outCol|).sum ≤ 2 ^ 24 * pow2 (-14) :=
  fun C z tab outCol us val hrun hna hca hnexp hname hconst hz _ hzh htab =>
    evaluate_units255_ofConst C z tab outCol us hrun val hna hca hnexp hname hconst hz hzh htab

/-- the writer's units for a form of value at most 255: the type is `TB.WriterUnitsB` -/
theorem writerUnitsB_holds : ∀ (C : Ctx) (lib : AnsLib) (z : Lin) (labels : List (Option String)) (us : List SUnit)
    (val : ℕ → ℤ),
    writerUnits C lib z labels = .ok us → FormOK C z → z.eval val ≤ 255 →
    ∀ u ∈ us, ∃ (gL uL : Lin) (down : List (ℕ × ℚ)), mkUnit C gL uL down = .ok u ∧ FormOK C gL ∧ FormOK C uL ∧
      gL.eval val ≤ 256 ∧ (∃ (mb : ℤ) (tb : ℕ), uL.eval val = mb * 2 ^ tb ∧ |mb| ≤ 256 ∧ tb ≤ 100) ∧
      (0 < gL.eval val → ∃ (mm : ℤ) (t : ℕ), gL.eval val * uL.eval val = mm * 2 ^ t ∧ |mm| ≤ 256 ∧ t ≤ 100) :=
  fun C lib z labels us val hrun hz hz255 => writer_unitsAt255 C lib z labels us hrun val hz hz255

end TBB

end VC
