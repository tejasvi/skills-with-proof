/-
VC.EvalBridge3: the facts of the bf16 bridge for the units of one evaluation, part 3: a table of forms (`evalForms`: the parts of
the ramps by `rampParts`, their products by the compiler's check) and the evaluation itself (`evaluate_units`).
-/
import VC.EvalBridge2

open B16 NetSem NetSem2

namespace VC

/-- the up parts of a ramp: the product check holds for them, at most three, sound forms of at most 60 in size -/
theorem rampParts_facts (C : Ctx) (val : ℕ → ℤ) (table : List Lin) (x nOn : ℕ) (parts : List Lin)
    (h : rampParts table x nOn = .ok parts) (htab : ∀ L ∈ table, FormOK C L)
    (hts : ∀ i ≤ x + 1, TB.Sound (table.getD i default) val ∧ 0 ≤ (table.getD i default).eval val ∧
      (table.getD i default).eval val ≤ 15) :
    checkProducts parts nOn = true ∧ parts.length ≤ 3 ∧
      ∀ p ∈ parts, FormOK C p ∧ TB.Sound p val ∧ |p.eval val| ≤ 60 := by
  have hF : ∀ i, FormOK C (table.getD i default) := FormOK.getD htab
  have hgm : FormOK C (if x ≥ 1 then table.getD (x - 1) default else table.getD 0 default) ∧
      (TB.Sound (if x ≥ 1 then table.getD (x - 1) default else table.getD 0 default) val ∧
      0 ≤ (if x ≥ 1 then table.getD (x - 1) default else table.getD 0 default).eval val ∧
      (if x ≥ 1 then table.getD (x - 1) default else table.getD 0 default).eval val ≤ 15) := by
    split_ifs
    · exact ⟨hF _, hts _ (by omega)⟩
    · exact ⟨hF _, hts _ (by omega)⟩
  have h1 := hts (x + 1) le_rfl
  have h0 := hts x (by omega)
  unfold rampParts at h
  simp only at h
  generalize (if x ≥ 1 then table.getD (x - 1) default else table.getD 0 default) = gm at h hgm ⊢
  obtain ⟨hgmF, hgmS, hgm0, hgm15⟩ := hgm
  have hA : FormOK C ((table.getD (x + 1) default).plus ((table.getD x default).scaled (-2))) :=
    FormOK.plus (hF _) (FormOK.scaled (hF _) _)
  have hD : FormOK C (((table.getD (x + 1) default).plus ((table.getD x default).scaled (-2))).plus gm) :=
    FormOK.plus hA hgmF
  have hAs : TB.Sound ((table.getD (x + 1) default).plus ((table.getD x default).scaled (-2))) val :=
    TB.plus_sound _ _ val (hF _).2 h1.1 (scaled_sound _ (-2) val h0.1)
  have hDs : TB.Sound (((table.getD (x + 1) default).plus ((table.getD x default).scaled (-2))).plus gm) val :=
    TB.plus_sound _ _ val hA.2 hAs hgmS
  have hDv : (((table.getD (x + 1) default).plus ((table.getD x default).scaled (-2))).plus gm).eval val =
      (table.getD (x + 1) default).eval val - 2 * (table.getD x default).eval val + gm.eval val := by
    rw [Lin.eval_plus _ _ hA.2, Lin.eval_plus _ _ (hF _).2, Lin.eval_scaled]
    ring
  have hD60 : |(((table.getD (x + 1) default).plus ((table.getD x default).scaled (-2))).plus gm).eval val| ≤ 60 := by
    rw [hDv, abs_le]
    constructor <;> linarith [h1.2.1, h1.2.2, h0.2.1, h0.2.2]
  split_ifs at h with c1 c2 c3 <;> try (cases h; done)
  · cases h
    exact ⟨by simp [checkProducts], by simp, fun p hp => absurd hp List.not_mem_nil⟩
  · cases h
    refine ⟨c2, by simp, fun p hp => ?_⟩
    rw [List.mem_singleton] at hp
    rw [hp]
    exact ⟨hD, hDs, hD60⟩
  · cases h
    refine ⟨c3, (List.length_filter_le _ _).trans (by simp), fun p hp => ?_⟩
    have hp' := List.mem_of_mem_filter hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · refine ⟨hF _, h1.1, ?_⟩
      rw [abs_le]
      constructor <;> linarith [h1.2.1, h1.2.2]
    · refine ⟨hgmF, hgmS, ?_⟩
      rw [abs_le]
      constructor <;> linarith
    · refine ⟨FormOK.scaled (hF _) _, scaled_sound _ (-2) val h0.1, ?_⟩
      rw [Lin.eval_scaled, abs_le]
      constructor <;> linarith [h0.2.1, h0.2.2]

/-! ## A table of forms -/

/-- one unit of a ramp of a table of forms -/
theorem ramp_unit_one (C : Ctx) (val : ℕ → ℤ) (z : Lin) (outCol : ℕ) (zh : ℤ) (hz : FormOK C z)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1)
    (hz0 : 0 ≤ z.eval val) (hzh : z.eval val ≤ zh) (hzh15 : zh ≤ 15)
    (x : ℕ) (parts : List Lin) (hcp : checkProducts parts (zh - (x : ℤ)).toNat = true)
    (p : Lin) (hp : p ∈ parts) (hpF : FormOK C p) (hpS : TB.Sound p val) (hp60 : |p.eval val| ≤ 60) (u : SUnit)
    (hpu : mkUnit C (z.plus (Lin.ofConst (-(x : ℤ)))) p [(outCol, pow2 CODE_EXP / 128)] = .ok u) :
    UnitAt C val outCol u ∧ |SUnit.contrib C.sig C.anchor u val outCol| =
      pow2 (-14) * (max ((z.plus (Lin.ofConst (-(x : ℤ)))).eval val : ℚ) 0 * |(p.eval val : ℚ)|) := by
  have hgx : FormOK C (z.plus (Lin.ofConst (-(x : ℤ)))) := FormOK.plus hz (FormOK.ofConst C _)
  have hgxv : (z.plus (Lin.ofConst (-(x : ℤ)))).eval val = z.eval val - x := by
    rw [Lin.eval_plus _ _ hz.2, Lin.eval_ofConst]
    ring
  apply unitAt_up C val _ p outCol u hpu hgx hpF hna hca hnexp hname hconst (by rw [hgxv]; omega) (by linarith)
  intro hpos
  rw [hgxv] at hpos ⊢
  have ha : (z.eval val - x - 1).toNat < (zh - (x : ℤ)).toNat := by omega
  have hs := checkProducts_mem parts _ hcp p hp _ ha (p.eval val) (values_mem p val hpS)
  have he : (((z.eval val - x - 1).toNat : ℕ) : ℤ) + 1 = z.eval val - x := by omega
  rw [he] at hs
  apply sigbits_rep _ hs
  rw [abs_mul]
  have h1 : |z.eval val - (x : ℤ)| ≤ 16 := by rw [abs_le]; constructor <;> omega
  have h2 := abs_nonneg (z.eval val - (x : ℤ))
  have h3 := abs_nonneg (p.eval val)
  calc |z.eval val - (x : ℤ)| * |p.eval val| ≤ 16 * 60 := by nlinarith
    _ ≤ 2 ^ 20 := by norm_num

/-- a sum over a list paired with another one, every term at most B -/
theorem sum_le_forall2 {α β : Type} {R : α → β → Prop} (G : β → ℚ) (B : ℚ) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → (∀ x ∈ xs, ∀ y, R x y → G y ≤ B) →
      (ys.map G).sum ≤ xs.length * B
  | _, _, .nil, _ => by simp
  | _, _, @List.Forall₂.cons _ _ _ a b _ _ h t, hb => by
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hb a (by simp) b h
    have h2 := sum_le_forall2 G B t (fun x hx y hxy => hb x (by simp [hx]) y hxy)
    push_cast
    linarith

/-- the units of one ramp of a table of forms -/
theorem ramp_units (C : Ctx) (val : ℕ → ℤ) (z : Lin) (table : List Lin) (outCol : ℕ) (zhN : ℕ) (zh : ℤ)
    (hz : FormOK C z) (htab : ∀ L ∈ table, FormOK C L)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1)
    (hz0 : 0 ≤ z.eval val) (hzh : z.eval val ≤ zh) (hzhN : zh = (zhN : ℤ)) (hzh15 : zhN ≤ 15)
    (hts : ∀ i ≤ zhN, TB.Sound (table.getD i default) val ∧ 0 ≤ (table.getD i default).eval val ∧
      (table.getD i default).eval val ≤ 15)
    (x : ℕ) (hxz : x < zhN) (parts : List Lin) (hparts : rampParts table x (zh - (x : ℤ)).toNat = .ok parts)
    (r : List SUnit)
    (hr2 : parts.mapM (fun p => mkUnit C (z.plus (Lin.ofConst (-(x : ℤ)))) p [(outCol, pow2 CODE_EXP / 128)]) = .ok r) :
    (∀ u ∈ r, UnitAt C val outCol u) ∧
      (r.map fun u => |SUnit.contrib C.sig C.anchor u val outCol|).sum ≤ 3 * (pow2 (-14) * 960) := by
  obtain ⟨hcp, hlen, hpf⟩ := rampParts_facts C val table x _ parts hparts htab (fun i hi => hts i (by omega))
  have hF2 := mapM_ok _ _ _ hr2
  have hzh15' : zh ≤ 15 := by omega
  have hgxv : (z.plus (Lin.ofConst (-(x : ℤ)))).eval val = z.eval val - x := by
    rw [Lin.eval_plus _ _ hz.2, Lin.eval_ofConst]
    ring
  refine ⟨fun u hu => ?_, ?_⟩
  · obtain ⟨p, hp, hpu⟩ := f2_mem_right hF2 u hu
    exact (ramp_unit_one C val z outCol zh hz hna hca hnexp hname hconst hz0 hzh hzh15' x parts hcp p hp (hpf p hp).1
      (hpf p hp).2.1 (hpf p hp).2.2 u hpu).1
  · have hpt : ∀ p ∈ parts, ∀ u, mkUnit C (z.plus (Lin.ofConst (-(x : ℤ)))) p [(outCol, pow2 CODE_EXP / 128)] = .ok u →
        |SUnit.contrib C.sig C.anchor u val outCol| ≤ pow2 (-14) * 960 := by
      intro p hp u hpu
      obtain ⟨_, _, hp60⟩ := hpf p hp
      rw [(ramp_unit_one C val z outCol zh hz hna hca hnexp hname hconst hz0 hzh hzh15' x parts hcp p hp (hpf p hp).1
        (hpf p hp).2.1 (hpf p hp).2.2 u hpu).2]
      apply mul_le_mul_of_nonneg_left _ (pow2_pos _).le
      have hm : max ((z.plus (Lin.ofConst (-(x : ℤ)))).eval val : ℚ) 0 ≤ 16 := by
        rw [hgxv]
        have : ((z.eval val - x : ℤ) : ℚ) ≤ 16 := by exact_mod_cast (show z.eval val - x ≤ 16 by omega)
        exact max_le this (by norm_num)
      have hm0 : 0 ≤ max ((z.plus (Lin.ofConst (-(x : ℤ)))).eval val : ℚ) 0 := le_max_right _ _
      have hb : |(p.eval val : ℚ)| ≤ 60 := by
        have : ((|p.eval val| : ℤ) : ℚ) ≤ 60 := by exact_mod_cast hp60
        simpa using this
      have hb0 := abs_nonneg (p.eval val : ℚ)
      nlinarith
    have h := sum_le_forall2 (fun u => |SUnit.contrib C.sig C.anchor u val outCol|) (pow2 (-14) * 960) hF2 hpt
    have hl : (parts.length : ℚ) ≤ 3 := by exact_mod_cast hlen
    have hp := pow2_pos (-14)
    nlinarith

/-- the units of all the ramps of a table of forms -/
theorem ramps_units (C : Ctx) (val : ℕ → ℤ) (z : Lin) (table : List Lin) (outCol : ℕ) (zhN : ℕ) (zh : ℤ)
    (hz : FormOK C z) (htab : ∀ L ∈ table, FormOK C L)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1)
    (hz0 : 0 ≤ z.eval val) (hzh : z.eval val ≤ zh) (hzhN : zh = (zhN : ℤ)) (hzh15 : zhN ≤ 15)
    (hts : ∀ i ≤ zhN, TB.Sound (table.getD i default) val ∧ 0 ≤ (table.getD i default).eval val ∧
      (table.getD i default).eval val ≤ 15)
    (rs : List (List SUnit))
    (hrs : (List.range zhN).mapM (fun (x : ℕ) => rampParts table x (zh - (x : ℤ)).toNat >>= fun parts =>
      parts.mapM fun p => mkUnit C (z.plus (Lin.ofConst (-(x : ℤ)))) p [(outCol, pow2 CODE_EXP / 128)]) = .ok rs) :
    (∀ r ∈ rs, ∀ u ∈ r, UnitAt C val outCol u) ∧
      (rs.map fun r => (r.map fun u => |SUnit.contrib C.sig C.anchor u val outCol|).sum).sum ≤
        15 * (3 * (pow2 (-14) * 960)) := by
  have hFr := mapM_ok _ _ _ hrs
  have hone : ∀ x ∈ List.range zhN, ∀ r, (rampParts table x (zh - (x : ℤ)).toNat >>= fun parts =>
      parts.mapM fun p => mkUnit C (z.plus (Lin.ofConst (-(x : ℤ)))) p [(outCol, pow2 CODE_EXP / 128)]) = .ok r →
      (∀ u ∈ r, UnitAt C val outCol u) ∧
        (r.map fun u => |SUnit.contrib C.sig C.anchor u val outCol|).sum ≤ 3 * (pow2 (-14) * 960) := by
    intro x hx r hxr
    obtain ⟨parts, hparts, hr2⟩ := bind_ok hxr
    exact ramp_units C val z table outCol zhN zh hz htab hna hca hnexp hname hconst hz0 hzh hzhN hzh15 hts x
      (List.mem_range.mp hx) parts hparts r hr2
  refine ⟨fun r hr u hu => ?_, ?_⟩
  · obtain ⟨x, hx, hxr⟩ := f2_mem_right hFr r hr
    exact (hone x hx r hxr).1 u hu
  · have hlen : rs.length ≤ 15 := by rw [← List.Forall₂.length_eq hFr, List.length_range]; exact hzh15
    apply sum_le_of_le rs _ _ 15 hlen (by have hp := pow2_pos (-14); linarith)
    intro r hr
    obtain ⟨x, hx, hxr⟩ := f2_mem_right hFr r hr
    exact (hone x hx r hxr).2

theorem evalForms_units (C : Ctx) (val : ℕ → ℤ) (z : Lin) (table : List Lin) (outCol : ℕ) (zhN : ℕ) (zh : ℤ)
    (us : List SUnit) (hrun : evalForms C z table outCol (pow2 CODE_EXP / 128) (List.range zhN) zh = .ok us)
    (hz : FormOK C z) (htab : ∀ L ∈ table, FormOK C L)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1)
    (hz0 : 0 ≤ z.eval val) (hzh : z.eval val ≤ zh) (hzhN : zh = (zhN : ℤ)) (hzh15 : zhN ≤ 15)
    (hts : ∀ i ≤ zhN, TB.Sound (table.getD i default) val ∧ 0 ≤ (table.getD i default).eval val ∧
      (table.getD i default).eval val ≤ 15) :
    (∀ u ∈ us, UnitAt C val outCol u) ∧
      (us.map fun u => |SUnit.contrib C.sig C.anchor u val outCol|).sum ≤ 2 ^ 24 * pow2 (-14) := by
  have ht0 := hts 0 (by omega)
  have hp := pow2_pos (-14)
  have h24 : (2:ℚ) ^ 24 = 16777216 := by norm_num
  have hR := fun rs hrs => ramps_units C val z table outCol zhN zh hz htab hna hca hnexp hname hconst hz0 hzh hzhN hzh15
    hts rs hrs
  unfold evalForms at hrun
  try simp only at hrun
  split_ifs at hrun with ht0z
  · obtain ⟨c0, hc0, h2⟩ := bind_ok hrun
    obtain ⟨rs, hrs, h3⟩ := bind_ok h2
    cases h3
    cases hc0
    obtain ⟨hU, hS⟩ := hR rs hrs
    refine ⟨fun u hu => ?_, ?_⟩
    · obtain ⟨r, hr, hur⟩ := List.mem_flatten.mp (by simpa using hu)
      exact hU r hr u hur
    · rw [List.map_append, List.sum_append, sum_flatten_map]
      simp only [List.map_nil, List.sum_nil, zero_add]
      rw [h24]
      linarith
  · obtain ⟨c0, hc0, h2⟩ := bind_ok hrun
    obtain ⟨rs, hrs, h3⟩ := bind_ok h2
    cases h3
    obtain ⟨u0, hu0, rfl⟩ := fmap_ok hc0
    obtain ⟨hU, hS⟩ := hR rs hrs
    have h0 := unitAt_up C val (Lin.ofConst 1) (table.getD 0 default) outCol u0 hu0 (FormOK.ofConst C 1)
      (FormOK.getD htab 0) hna hca hnexp hname hconst (by rw [Lin.eval_ofConst]; norm_num)
      (by rw [abs_le]; constructor <;> linarith [ht0.2.1, ht0.2.2])
      (fun _ => ⟨(table.getD 0 default).eval val, 0, by rw [Lin.eval_ofConst]; ring,
        by rw [abs_le]; constructor <;> linarith [ht0.2.1, ht0.2.2], by norm_num⟩)
    refine ⟨fun u hu => ?_, ?_⟩
    · rcases List.mem_append.mp hu with h | h
      · rw [List.mem_singleton] at h
        rw [h]
        exact h0.1
      · obtain ⟨r, hr, hur⟩ := List.mem_flatten.mp h
        exact hU r hr u hur
    · rw [List.map_append, List.sum_append, sum_flatten_map]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [h0.2, Lin.eval_ofConst]
      have hb : |(((table.getD 0 default).eval val : ℤ) : ℚ)| ≤ 15 := by
        have : ((|(table.getD 0 default).eval val| : ℤ) : ℚ) ≤ 15 := by
          exact_mod_cast (show |(table.getD 0 default).eval val| ≤ 15 by
            rw [abs_le]; constructor <;> linarith [ht0.2.1, ht0.2.2])
        simpa using this
      have hm1 : max (((1 : ℤ) : ℚ)) 0 = 1 := by norm_num
      rw [hm1, one_mul, h24]
      nlinarith

/-! ## The evaluation -/

/-- **the facts of the bf16 bridge for the units of one evaluation** (Template A: tables of states, S <= 16) -/
theorem evaluate_units (C : Ctx) (z : Lin) (table : List Lin) (outCol : ℕ) (us : List SUnit)
    (hrun : evaluate C z table outCol CODE_EXP = .ok us) (val : ℕ → ℤ)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1)
    (hz : FormOK C z) (htab : ∀ L ∈ table, FormOK C L) (hlen : table.length ≤ 16)
    (hz0 : 0 ≤ z.eval val) (hzh : z.eval val ≤ z.hi.getD ((table.length : ℤ) - 1))
    (hts : ∀ i < table.length, TB.Sound (table.getD i default) val ∧ 0 ≤ (table.getD i default).eval val ∧
      (table.getD i default).eval val ≤ 15) :
    (∀ u ∈ us, UnitAt C val outCol u) ∧
      (us.map fun u => |SUnit.contrib C.sig C.anchor u val outCol|).sum ≤ 2 ^ 24 * pow2 (-14) := by
  unfold evaluate at hrun
  simp only at hrun
  split_ifs at hrun with c1 c2 c3 <;> try (cases hrun; done)
  · -- the checks passed: the integer lies in [0, n - 1]
    have hzh' : z.hi.getD ((table.length : ℤ) - 1) ≤ (table.length : ℤ) - 1 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at c1
      omega
    apply evalConst_units C val z _ outCol _ us hrun hz hna hca hnexp hname hconst (by omega) (by omega)
    intro i
    rw [getD_const_eval table c3 i val]
    by_cases hi : i < table.length
    · obtain ⟨_, h1, h2⟩ := hts i hi
      rw [abs_le]
      constructor <;> omega
    · rw [List.getD_eq_default _ _ (by omega)]
      have hd : (default : Lin).eval val = 0 := by
        unfold Lin.eval
        rw [default_terms, evalTerms_nil]
        rfl
      rw [hd]
      norm_num
  · have hzh' : z.hi.getD ((table.length : ℤ) - 1) ≤ (table.length : ℤ) - 1 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at c1
      omega
    apply evalForms_units C val z table outCol _ _ us hrun hz htab hna hca hnexp hname hconst hz0 hzh
      (by omega) (by omega)
    intro i hi
    exact hts i (by omega)

end VC
