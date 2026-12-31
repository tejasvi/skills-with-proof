/-
VC.EvalBridge2: the facts of the bf16 bridge for the units of one evaluation, part 2.  At a mark of the program (name and constant
column 1) where the evaluated integer z and the forms of the table hold values in [0, S) with S <= 16 and the table's forms are sound:
every unit of the evaluation is made by `mkUnit` from forms whose values meet M2 (gate at most 256, up value and product of 8
significant bits; the products by the compiler's check `checkProducts`), writes only the output column, and adds a whole multiple
of 2^-14 (`UnitAt`); the sizes of the contributions add up to at most 2^24 units of 2^-14 (`evaluate_units`).
-/
import VC.EvalBridge

open B16 NetSem NetSem2

namespace VC

/-- the facts of the bf16 bridge for one unit of the called program at a mark with the whole numbers val, writing only column col -/
structure UnitAt (C : Ctx) (val : ℕ → ℤ) (col : ℕ) (u : SUnit) : Prop where
  made : ∃ (gL uL : Lin) (down : List (ℕ × ℚ)), mkUnit C gL uL down = .ok u ∧ FormOK C gL ∧ FormOK C uL ∧
    gL.eval val ≤ 256 ∧ (∃ (mb : ℤ) (tb : ℕ), uL.eval val = mb * 2 ^ tb ∧ |mb| ≤ 256 ∧ tb ≤ 100) ∧
    (0 < gL.eval val → ∃ (mm : ℤ) (t : ℕ), gL.eval val * uL.eval val = mm * 2 ^ t ∧ |mm| ≤ 256 ∧ t ≤ 100) ∧
    (∀ ch, ch ≠ col → down.lookup ch = none)
  int : ∃ k : ℤ, SUnit.contrib C.sig C.anchor u val col = k * pow2 (-14)

theorem f2_mem_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction h with
  | nil => intro y hy; exact absurd hy List.not_mem_nil
  | cons hab _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨x, hx, hxy⟩ := ih y hy'
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

theorem lookup_single_ne (c ch : ℕ) (x : ℚ) (h : ch ≠ c) : ([(c, x)].lookup ch) = none := by
  have hb : (ch == c) = false := beq_eq_false_iff_ne.mpr h
  simp [List.lookup, hb]

theorem downW_eq : pow2 CODE_EXP / 128 * 128 = pow2 (-14) := by
  rw [div_mul_cancel₀ _ (by norm_num : (128:ℚ) ≠ 0)]
  rfl

/-- a unit with up 1 and the down entry 2^-21 part -/
theorem unitAt_part (C : Ctx) (val : ℕ → ℤ) (gL : Lin) (outCol : ℕ) (part : ℤ) (u : SUnit)
    (hu : mkUnit C gL (Lin.ofConst 1) [(outCol, pow2 CODE_EXP / 128 * (part : ℚ))] = .ok u) (hg : FormOK C gL)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) (hn : gL.eval val ≤ 256) :
    UnitAt C val outCol u ∧
      |SUnit.contrib C.sig C.anchor u val outCol| = pow2 (-14) * (|(part : ℚ)| * max (gL.eval val : ℚ) 0) := by
  have hc := contrib_mkUnit C val gL (Lin.ofConst 1) _ u hu hg.1 (FormOK.ofConst C 1).1 hna hca hnexp hname hconst outCol
  rw [lookup_single, Lin.eval_ofConst] at hc
  have hc' : SUnit.contrib C.sig C.anchor u val outCol = (part : ℚ) * max (gL.eval val : ℚ) 0 * pow2 (-14) := by
    rw [hc, ← downW_eq]
    rw [show max (128 * (gL.eval val : ℚ)) 0 = 128 * max (gL.eval val : ℚ) 0 by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 128), mul_zero]]
    push_cast
    ring
  refine ⟨⟨⟨gL, Lin.ofConst 1, _, hu, hg, FormOK.ofConst C 1, hn,
    ⟨1, 0, by rw [Lin.eval_ofConst]; norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩, ⟨part * max (gL.eval val) 0, ?_⟩⟩, ?_⟩
  · intro hpos
    refine ⟨gL.eval val, 0, by rw [Lin.eval_ofConst]; ring, ?_, by norm_num⟩
    rw [abs_of_pos hpos]
    exact hn
  · intro ch hch
    exact lookup_single_ne _ _ _ hch
  · rw [hc']
    push_cast
    ring
  · rw [hc', abs_mul, abs_mul, abs_of_pos (pow2_pos _), abs_of_nonneg (le_max_right (gL.eval val : ℚ) 0)]
    ring

/-- a unit with the up form p and the down entry 2^-21 -/
theorem unitAt_up (C : Ctx) (val : ℕ → ℤ) (gL p : Lin) (outCol : ℕ) (u : SUnit)
    (hu : mkUnit C gL p [(outCol, pow2 CODE_EXP / 128)] = .ok u) (hg : FormOK C gL) (hp : FormOK C p)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) (hn : gL.eval val ≤ 256) (hbu : |p.eval val| ≤ 256)
    (hprod : 0 < gL.eval val → ∃ (mm : ℤ) (t : ℕ), gL.eval val * p.eval val = mm * 2 ^ t ∧ |mm| ≤ 256 ∧ t ≤ 100) :
    UnitAt C val outCol u ∧
      |SUnit.contrib C.sig C.anchor u val outCol| = pow2 (-14) * (max (gL.eval val : ℚ) 0 * |(p.eval val : ℚ)|) := by
  have hc := contrib_mkUnit C val gL p _ u hu hg.1 hp.1 hna hca hnexp hname hconst outCol
  rw [lookup_single] at hc
  have hc' : SUnit.contrib C.sig C.anchor u val outCol = max (gL.eval val : ℚ) 0 * (p.eval val : ℚ) * pow2 (-14) := by
    rw [hc, ← downW_eq]
    rw [show max (128 * (gL.eval val : ℚ)) 0 = 128 * max (gL.eval val : ℚ) 0 by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 128), mul_zero]]
    ring
  refine ⟨⟨⟨gL, p, _, hu, hg, hp, hn, ⟨p.eval val, 0, by ring, hbu, by norm_num⟩, hprod, ?_⟩,
    ⟨max (gL.eval val) 0 * p.eval val, ?_⟩⟩, ?_⟩
  · intro ch hch
    exact lookup_single_ne _ _ _ hch
  · rw [hc']
    push_cast
    ring
  · rw [hc', abs_mul, abs_mul, abs_of_pos (pow2_pos _), abs_of_nonneg (le_max_right (gL.eval val : ℚ) 0)]
    ring

theorem sum_abs_cast (l : List ℤ) : (l.map fun (x : ℤ) => |(x : ℚ)|).sum = (((l.map fun x => |x|).sum : ℤ) : ℚ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
    push_cast
    rfl

/-- a sum of at most k terms each at most B -/
theorem sum_le_of_le {β : Type} (l : List β) (f : β → ℚ) (B : ℚ) (k : ℕ) (hl : l.length ≤ k) (hB0 : 0 ≤ B)
    (hf : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ k * B := by
  have h1 : (l.map f).sum ≤ (l.map f).length • B := List.sum_le_card_nsmul _ _ (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hf y hy)
  rw [List.length_map, nsmul_eq_mul] at h1
  have h2 : (l.length : ℚ) * B ≤ k * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hB0
  linarith

/-! ## A fixed table -/

theorem evalConst_units (C : Ctx) (val : ℕ → ℤ) (z : Lin) (g : List ℤ) (outCol : ℕ) (zh : ℕ) (us : List SUnit)
    (hrun : evalConst C z g outCol (pow2 CODE_EXP / 128) (List.range zh) = .ok us) (hz : FormOK C z)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) (hz16 : z.eval val ≤ 16) (hzh : zh ≤ 16)
    (hg : ∀ i, |g.getD i 0| ≤ 15) :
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
  have hS0 : (c0.map fun u => |SUnit.contrib C.sig C.anchor u val outCol|).sum ≤ pow2 (-14) * 15 := by
    rw [sum_forall2 (fun (part : ℤ) => pow2 (-14) * (|(part : ℚ)| * max (((Lin.ofConst 1).eval val : ℤ) : ℚ) 0)) _ hF0
      (fun part _ u hpu => (unitAt_part C val (Lin.ofConst 1) outCol part u hpu (FormOK.ofConst C 1) hna hca hnexp hname
        hconst (by rw [Lin.eval_ofConst]; norm_num)).2)]
    rw [Lin.eval_ofConst, List.sum_map_mul_left]
    have hm : max (((1 : ℤ) : ℚ)) 0 = 1 := by norm_num
    simp only [hm, mul_one]
    have habs : ((if g.getD 0 0 ≠ 0 then split8 (g.getD 0 0) else []).map fun (part : ℤ) => |(part : ℚ)|).sum ≤ 15 := by
      split_ifs
      · have e := split8_abs (g.getD 0 0)
        have e' : ((split8 (g.getD 0 0)).map fun (part : ℤ) => |(part : ℚ)|).sum = ((|g.getD 0 0| : ℤ) : ℚ) := by
          rw [sum_abs_cast, e]
        rw [e']
        exact_mod_cast hg 0
      · simp
    exact mul_le_mul_of_nonneg_left habs (pow2_pos _).le
  -- the ramps
  have hUr : ∀ r ∈ rs, ∀ u ∈ r, UnitAt C val outCol u := by
    intro r hr u hu
    obtain ⟨x, _, hxr⟩ := f2_mem_right hFr r hr
    obtain ⟨part, _, hpu⟩ := f2_mem_right (mapM_ok _ _ _ hxr) u hu
    exact (unitAt_part C val _ outCol part u hpu (hgx x) hna hca hnexp hname hconst (by rw [hgxv]; omega)).1
  have hSr : ∀ x ∈ List.range zh, ∀ r, ((if d2c g x ≠ 0 then split8 (d2c g x) else []).mapM fun (part : ℤ) =>
      mkUnit C (z.plus (Lin.ofConst (-(x : ℤ)))) (Lin.ofConst 1) [(outCol, pow2 CODE_EXP / 128 * (part : ℚ))]) = .ok r →
      (r.map fun u => |SUnit.contrib C.sig C.anchor u val outCol|).sum ≤ pow2 (-14) * 960 := by
    intro x _ r hxr
    rw [sum_forall2 (fun (part : ℤ) => pow2 (-14) * (|(part : ℚ)| * max ((z.plus (Lin.ofConst (-(x : ℤ)))).eval val : ℚ) 0))
      _ (mapM_ok _ _ _ hxr)
      (fun part _ u hpu => (unitAt_part C val _ outCol part u hpu (hgx x) hna hca hnexp hname hconst
        (by rw [hgxv]; omega)).2)]
    rw [List.sum_map_mul_left]
    have hmx : max ((z.plus (Lin.ofConst (-(x : ℤ)))).eval val : ℚ) 0 ≤ 16 := by
      rw [hgxv]
      have : ((z.eval val - x : ℤ) : ℚ) ≤ 16 := by exact_mod_cast (show z.eval val - x ≤ 16 by omega)
      exact max_le this (by norm_num)
    have hm0 : 0 ≤ max ((z.plus (Lin.ofConst (-(x : ℤ)))).eval val : ℚ) 0 := le_max_right _ _
    have hd2 : |d2c g x| ≤ 60 := by
      unfold d2c
      have h1 := hg (x + 1)
      have h2 := hg x
      have h3 : |(if x ≥ 1 then g.getD (x - 1) 0 else g.getD 0 0)| ≤ 15 := by
        split_ifs
        · exact hg _
        · exact hg _
      rw [abs_le] at h1 h2 h3 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    have habs : ((if d2c g x ≠ 0 then split8 (d2c g x) else []).map fun (part : ℤ) =>
        |(part : ℚ)| * max ((z.plus (Lin.ofConst (-(x : ℤ)))).eval val : ℚ) 0).sum ≤ 960 := by
      rw [List.sum_map_mul_right]
      have hab : ((if d2c g x ≠ 0 then split8 (d2c g x) else []).map fun (part : ℤ) => |(part : ℚ)|).sum ≤ 60 := by
        split_ifs
        · have e := split8_abs (d2c g x)
          have e' : ((split8 (d2c g x)).map fun (part : ℤ) => |(part : ℚ)|).sum = ((|d2c g x| : ℤ) : ℚ) := by
            rw [sum_abs_cast, e]
          rw [e']
          exact_mod_cast hd2
        · simp
      have hab0 : 0 ≤ ((if d2c g x ≠ 0 then split8 (d2c g x) else []).map fun (part : ℤ) => |(part : ℚ)|).sum :=
        List.sum_nonneg (fun y hy => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
          exact abs_nonneg _)
      nlinarith
    exact mul_le_mul_of_nonneg_left habs (pow2_pos _).le
  refine ⟨fun u hu => ?_, ?_⟩
  · rcases List.mem_append.mp hu with h | h
    · exact hU0 u h
    · obtain ⟨r, hr, hur⟩ := List.mem_flatten.mp h
      exact hUr r hr u hur
  · rw [List.map_append, List.sum_append, sum_flatten_map]
    have hrs' : (rs.map fun r => (r.map fun u => |SUnit.contrib C.sig C.anchor u val outCol|).sum).sum ≤
        zh * (pow2 (-14) * 960) := by
      have hlen : rs.length = zh := by rw [← List.Forall₂.length_eq hFr, List.length_range]
      apply sum_le_of_le rs _ _ zh hlen.le (by have hp := pow2_pos (-14); linarith)
      intro r hr
      obtain ⟨x, hx, hxr⟩ := f2_mem_right hFr r hr
      exact hSr x hx r hxr
    have hzhq : (zh : ℚ) ≤ 16 := by exact_mod_cast hzh
    have hp := pow2_pos (-14)
    have h24 : (2:ℚ) ^ 24 = 16777216 := by norm_num
    rw [h24]
    nlinarith

end VC
