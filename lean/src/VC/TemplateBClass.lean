/-
VC.TemplateBClass: Template B with several sums (m > 1), lemma group L10 of the general theorem: the class codes of the sums
(`classCodes`, the first part of gates.py `plan_units`).
* every sum i is the sum of its place forms with the i-th values (`sumForms_getD`, `sumI_facts`, `sumI_terms`);
* `classCodes` keeps the shifted sum when its classes are its values in order, and otherwise evaluates the sum's class table into a
  fresh column of the pool (`classCodes_spec`, the jobs Jc with the index of their sum);
* the evaluation writes the class of the sum's value (`classJob_contrib`), and a kept shifted sum is that class itself
  (`classIdent_lookup`).
-/
import VC.TemplateBStages

namespace VC.TB

open VC

/-! ## The sums as forms, every index -/

/-- the place forms of sum i -/
def sumPlacesI (P : ProgB) (codes : ℕ → Codes) (i : ℕ) : Except String (List Lin) :=
  (List.range P.W).mapM fun q => placeForms (codes (q + 1)) (P.cls (q + 1)) (fun nm => (P.val (q + 1) nm).getD i 0)

theorem mapM_ok_getD_stg {ε α β : Type} [Inhabited β] (f : α → Except ε β) (d : α) :
    ∀ (l : List α) (l' : List β), l.mapM f = .ok l' →
      l'.length = l.length ∧ ∀ t, t < l.length → f (l.getD t d) = .ok (l'.getD t default)
  | [], l', h => by
    rw [List.mapM_nil] at h
    cases h
    exact ⟨rfl, fun t ht => by simp at ht⟩
  | x :: xs, l', h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h2⟩ := except_bind_ok _ _ _ h
    obtain ⟨bs, hbs, h3⟩ := except_bind_ok _ _ _ h2
    cases h3
    obtain ⟨hlen, hget⟩ := mapM_ok_getD_stg f d xs bs hbs
    refine ⟨by simp [hlen], fun t ht => ?_⟩
    cases t with
    | zero => simpa using hb
    | succ t =>
      simp only [List.getD_cons_succ]
      exact hget t (by simpa using ht)

theorem range_getD_stg (n i : ℕ) (hi : i < n) : (List.range n).getD i 0 = i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_range hi, Option.getD_some]

/-- **the sums as forms**: m of them, sum i the sum over the places of the place forms with the i-th values -/
theorem sumForms_getD (P : ProgB) (codes : ℕ → Codes) (sums : List Lin) (h : sumForms P codes = .ok sums) :
    sums.length = P.m ∧ ∀ i, i < P.m → ∃ fs, sumPlacesI P codes i = .ok fs ∧
      sums.getD i default = fs.foldl Lin.plus Lin.zero0 := by
  unfold sumForms at h
  obtain ⟨hlen, hget⟩ := mapM_ok_getD_stg _ 0 _ _ h
  refine ⟨by simpa using hlen, fun i hi => ?_⟩
  have h1 := hget i (by simpa using hi)
  rw [range_getD_stg P.m i hi] at h1
  obtain ⟨fs, hfs, hr⟩ := foldlM_plus _ _ _ _ h1
  exact ⟨fs, hfs, hr⟩

/-- sum i at the codes of any classes c: the sum of their i-th values; sound; well formed -/
theorem sumI_facts (P : ProgB) (codes : ℕ → Codes) (i : ℕ) (fs : List Lin) (hfs : sumPlacesI P codes i = .ok fs)
    (hnd : ∀ q, 1 ≤ q → q ≤ P.W → (P.cls q).Nodup)
    (c : ℕ → String) (hc : ∀ q, 1 ≤ q → q ≤ P.W → c q ∈ P.cls q) (val : ℕ → ℤ)
    (hval : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, ∀ col, (codes q).cols.lookup nm = some col →
      val col = if nm = c q then 1 else 0) :
    (fs.foldl Lin.plus Lin.zero0).eval val = ((List.range P.W).map fun q => (P.val (q + 1) (c (q + 1))).getD i 0).sum ∧
    Sound (fs.foldl Lin.plus Lin.zero0) val ∧ (fs.foldl Lin.plus Lin.zero0).WF := by
  have hev := foldl_plus_eval val fs Lin.zero0 wf_zero0
  refine ⟨?_, ?_, hev.2⟩
  · rw [hev.1, eval_zero0, zero_add]
    congr 1
    apply mapM_ok_map _ _ _ _ _ hfs
    intro q hq f hqf
    rw [List.mem_range] at hq
    exact placeForms_eval _ _ _ f hqf (hnd (q + 1) (by omega) (by omega)) (c (q + 1)) (hc (q + 1) (by omega) (by omega))
      val (hval (q + 1) (by omega) (by omega))
  · apply foldl_plus_sound val fs Lin.zero0 wf_zero0 (zero0_sound val)
    intro f hf
    obtain ⟨q, hq, hqf⟩ := mapM_ok_mem _ _ _ hfs f hf
    rw [List.mem_range] at hq
    exact placeForms_sound' _ _ _ f hqf (hnd (q + 1) (by omega) (by omega)) (c (q + 1)) (hc (q + 1) (by omega) (by omega))
      val (hval (q + 1) (by omega) (by omega))

/-- the columns and exponents of the terms of a sum over a list of forms come from the forms -/
theorem terms_foldl_plus_from : ∀ (fs : List Lin) (L : Lin), ∀ e ∈ (fs.foldl Lin.plus L).terms,
    ∃ e', (e' ∈ L.terms ∨ ∃ f ∈ fs, e' ∈ f.terms) ∧ e'.1 = e.1 ∧ e'.2.2 = e.2.2
  | [], L => fun e he => ⟨e, Or.inl he, rfl, rfl⟩
  | f :: fs, L => by
    intro e he
    rw [List.foldl_cons] at he
    obtain ⟨e', h1, h2, h3⟩ := terms_foldl_plus_from fs (L.plus f) e he
    rcases h1 with h1 | ⟨g, hg, h1⟩
    · obtain ⟨e'', h4, h5, h6⟩ := terms_plus_from L f e' h1
      rcases List.mem_append.mp h4 with h7 | h7
      · exact ⟨e'', Or.inl h7, h5.trans h2, h6.trans h3⟩
      · exact ⟨e'', Or.inr ⟨f, List.mem_cons.mpr (Or.inl rfl), h7⟩, h5.trans h2, h6.trans h3⟩
    · exact ⟨e', Or.inr ⟨g, List.mem_cons.mpr (Or.inr hg), h1⟩, h2, h3⟩

/-- the terms of sum i read the reading's code columns: code scale, not the anchor, the name or the constant column, not the pool -/
theorem sumI_terms (C : Ctx) (P : ProgB) (codes : ℕ → Codes) (i : ℕ) (fs : List Lin) (hfs : sumPlacesI P codes i = .ok fs)
    (hcodes : ∀ q, 1 ≤ q → q ≤ P.W → (codes q).exp = CODE_EXP ∧
      ∀ e ∈ (codes q).cols, e.2 ≠ C.anchor ∧ e.2 ≠ C.nameCol ∧ e.2 ≠ C.constCol ∧ e.2 ∉ C.pool) :
    ∀ e ∈ (fs.foldl Lin.plus Lin.zero0).terms, TermOK C e ∧ e.1 ∉ C.pool := by
  intro e he
  obtain ⟨e', h1, h2, h3⟩ := terms_foldl_plus_from fs Lin.zero0 e he
  rcases h1 with h1 | ⟨f, hf, h1⟩
  · rw [terms_zero0] at h1
    cases h1
  · obtain ⟨q, hq, hqf⟩ := mapM_ok_mem _ _ _ hfs f hf
    rw [List.mem_range] at hq
    obtain ⟨hexp, hcol⟩ := placeForms_terms _ _ _ f hqf e' h1
    obtain ⟨hcx, hcc⟩ := hcodes (q + 1) (by omega) (by omega)
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hcol
    obtain ⟨a1, a2, a3, a4⟩ := hcc p hp
    rw [hpe] at a1 a2 a3 a4
    refine ⟨⟨h3 ▸ hexp.trans hcx, h2 ▸ a1, h2 ▸ a2, h2 ▸ a3⟩, h2 ▸ a4⟩

/-- the tuple of the sums of the classes c, entry i -/
theorem sums_getD (P : ProgB) (c : ℕ → String) (i : ℕ) (hi : i < P.m) :
    (P.sums c).getD i 0 = ((List.range P.W).map fun q => (P.val (q + 1) (c (q + 1))).getD i 0).sum := by
  unfold ProgB.sums
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-! ## What `classCodes` builds -/

theorem map_fst_shift_stg (Jc : List (Job × ℕ)) : (Jc.map fun x => (x.1, x.2 + 1)).map (·.1) = Jc.map (·.1) := by
  induction Jc with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, ih]

/-- what `classCodes` makes of the t-th sum (i, s) (lo, hi the recorded range of s): the class code, its number of classes
n = sizes[i] and the layer from which it is ready.  Either the shifted sum itself, ready from `first`, when the classes of s are its
values in order; or a stored column 0 .. n - 1 that the job x of Jc (with x.2 = t) writes, ready from the layer after the job's,
the evaluation of the class table of s at the shifted sum (at most 256 values) -/
def ClassCodeOf (C : Ctx) (pl : PlanB) (first : ℕ) (Jc : List (Job × ℕ)) (t : ℕ) (is : ℕ × Lin) (code : Lin × ℕ × ℕ) :
    Prop :=
  code.2.1 = pl.sizes.getD is.1 0 ∧
  ((((code.2.1 : ℤ) = is.2.hi.getD 0 - is.2.lo.getD 0 + 1 ∧
      ∀ v ∈ rangeZ (is.2.lo.getD 0) (is.2.hi.getD 0),
        ((pl.sumMaps.getD is.1 []).lookup v).map (fun c => (c : ℤ)) = some (v - is.2.lo.getD 0)) ∧
    code.1 = is.2.shiftTo0 (is.2.lo.getD 0) (is.2.hi.getD 0) ∧ code.2.2 = first) ∨
   ∃ x ∈ Jc, x.2 = t ∧ code.1 = Lin.stored x.1.col CODE_EXP 0 ((code.2.1 : ℤ) - 1) ∧ code.2.2 = x.1.L + 1 ∧
     is.2.hi.getD 0 - is.2.lo.getD 0 + 1 ≤ 256 ∧
     evaluate C (is.2.shiftTo0 (is.2.lo.getD 0) (is.2.hi.getD 0))
       ((fillTable (pl.sumMaps.getD is.1 []) (rangeZ (is.2.lo.getD 0) (is.2.hi.getD 0))).map Lin.ofConst) x.1.col CODE_EXP =
       .ok x.1.us)

/-- the job of a sum (i, s) that is not kept: the evaluation of the class table of s (at most 256 values) at the shifted sum into
the job's column -/
def ClassJobOf (C : Ctx) (pl : PlanB) (is : ℕ × Lin) (j : Job) : Prop :=
  is.2.hi.getD 0 - is.2.lo.getD 0 + 1 ≤ 256 ∧
  evaluate C (is.2.shiftTo0 (is.2.lo.getD 0) (is.2.hi.getD 0))
    ((fillTable (pl.sumMaps.getD is.1 []) (rangeZ (is.2.lo.getD 0) (is.2.hi.getD 0))).map Lin.ofConst) j.col CODE_EXP = .ok j.us

theorem ClassCodeOf.shift {C : Ctx} {pl : PlanB} {first : ℕ} {Jc : List (Job × ℕ)} {t : ℕ} {is : ℕ × Lin}
    {code : Lin × ℕ × ℕ} (y : List (Job × ℕ)) (h : ClassCodeOf C pl first Jc t is code) :
    ClassCodeOf C pl first (y ++ Jc.map fun x => (x.1, x.2 + 1)) (t + 1) is code := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with h2 | ⟨x, hx, h3, h4, h5, h6, h7⟩
  · exact Or.inl h2
  · refine Or.inr ⟨(x.1, x.2 + 1), List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩), by simp [h3], h4, h5, h6, h7⟩

/-- **(B3) what `classCodes` builds**: one class code for every sum (`ClassCodeOf`), and the jobs Jc of the sums that are not kept,
each with the index of its sum, each in its own fresh column of the pool, placed from layer `first` on, the column's largest value
recorded, and the records of the other columns kept -/
theorem classCodes_spec (C : Ctx) (pl : PlanB) (first : ℕ) :
    ∀ (l : List (ℕ × Lin)) (s0 s1 : BState) (cc : List (Lin × ℕ × ℕ)),
      (classCodes C pl first l).run s0 = .ok (cc, s1) →
      ∃ Jc : List (Job × ℕ),
        cc.length = l.length ∧
        (∀ L, unitsAt s1 L = unitsAt s0 L ++ ((Jc.map (·.1)).filter (fun j => decide (j.L = L))).flatMap (·.us)) ∧
        s1.used = s0.used ++ Jc.map (·.1.col) ∧
        (Jc.map (·.1.col)).Nodup ∧ (∀ x ∈ Jc, x.1.col ∈ C.pool ∧ x.1.col ∉ s0.used) ∧
        (∀ x ∈ Jc, ∀ u ∈ x.1.us, ∀ ch, ch ≠ x.1.col → u.down.lookup ch = none) ∧
        (∀ e ∈ s0.codeMax, (∀ x ∈ Jc, e.1 ≠ x.1.col) → e ∈ s1.codeMax) ∧
        (∀ x ∈ Jc, first ≤ x.1.L ∧ x.2 < l.length ∧ ClassJobOf C pl (l.getD x.2 default) x.1 ∧
          (cc.getD x.2 default).2.2 = x.1.L + 1 ∧
          (x.1.col, max (0 : ℤ).natAbs ((((pl.sizes.getD (l.getD x.2 default).1 0 : ℕ) : ℤ) - 1)).natAbs) ∈ s1.codeMax) ∧
        ∀ t, t < l.length → ClassCodeOf C pl first Jc t (l.getD t default) (cc.getD t default)
  | [], s0, s1, cc, h => by
    have e : (classCodes C pl first []).run s0 = .ok ([], s0) := rfl
    rw [e] at h
    cases h
    exact ⟨[], rfl, fun L => by simp, by simp, by simp, by simp, by simp, fun e he _ => he, by simp,
      fun t ht => by simp at ht⟩
  | (i, s) :: rest, s0, s1, cc, h => by
    simp only [classCodes] at h
    split at h
    · -- the classes are the values in order: the shifted sum itself
      rename_i hid
      obtain ⟨r, s1', h1, h2⟩ := bind_run_ok _ _ _ _ _ h
      cases h2
      obtain ⟨Jc, hlen, hL, hU, hN, hF, hD, hM, hB, hC⟩ := classCodes_spec C pl first rest _ _ _ h1
      have hid' : ((pl.sizes.getD i 0 : ℕ) : ℤ) = s.hi.getD 0 - s.lo.getD 0 + 1 ∧
          ∀ v ∈ rangeZ (s.lo.getD 0) (s.hi.getD 0),
            ((pl.sumMaps.getD i []).lookup v).map (fun c => (c : ℤ)) = some (v - s.lo.getD 0) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hid
        exact hid
      refine ⟨Jc.map fun x => (x.1, x.2 + 1), by simp [hlen], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro L
        rw [hL L, map_fst_shift_stg]
      · rw [hU]
        simp
      · rw [List.map_map]
        exact hN
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hF y hy
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hD y hy
      · intro e he hne
        exact hM e he (fun y hy => hne (y.1, y.2 + 1) (List.mem_map.mpr ⟨y, hy, rfl⟩))
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨hy1, hy2, hy3, hy4, hy5⟩ := hB y hy
        refine ⟨hy1, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons]
          exact Nat.succ_lt_succ hy2
        · show ClassJobOf C pl (rest.getD y.2 default) y.1
          exact hy3
        · show (r.getD y.2 default).2.2 = y.1.L + 1
          exact hy4
        · show (y.1.col, max (0 : ℤ).natAbs ((((pl.sizes.getD (rest.getD y.2 default).1 0 : ℕ) : ℤ) - 1)).natAbs) ∈ s1.codeMax
          exact hy5
      · intro t ht
        cases t with
        | zero =>
          refine ⟨rfl, Or.inl ⟨hid', rfl, rfl⟩⟩
        | succ t =>
          have := ClassCodeOf.shift [] (hC t (by simpa using ht))
          simpa using this
    · -- otherwise: the class table evaluated into a fresh column
      split at h
      · cases h
      · rename_i h256
        obtain ⟨cols, sA, h1, h2⟩ := bind_run_ok _ _ _ _ _ h
        obtain ⟨col, rfl, hpool, hfresh, hsA⟩ := take1_run_ok C s0 sA cols h1
        obtain ⟨us, sB, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
        obtain ⟨hus, rfl⟩ := liftE_run_ok _ _ _ _ h3
        obtain ⟨layer, sC, h5, h6⟩ := bind_run_ok _ _ _ _ _ h4
        obtain ⟨st, sD, h7, h8⟩ := bind_run_ok _ _ _ _ _ h6
        obtain ⟨hcm1, hcm2⟩ := storedB_codeMax _ _ _ _ _ _ h7
        obtain ⟨hst, hsDu, hsDl⟩ := storedB_run_ok _ _ _ _ _ _ h7
        obtain ⟨hlay, hsC⟩ := placeJobs_one C _ us _ sC layer h5
        subst hst
        have hcC : sC.codeMax = s0.codeMax := by rw [hsC, addLayer_codeMax, hsA]
        obtain ⟨r, s1', h9, h10⟩ := bind_run_ok _ _ _ _ _ h8
        cases h10
        obtain ⟨Jc, hlen, hL, hU, hN, hF, hD, hM, hB, hC⟩ := classCodes_spec C pl first rest _ _ _ h9
        have hunitsD : ∀ L, unitsAt sD L = unitsAt s0 L ++ (if L = layer then us else []) := by
          intro L
          rw [unitsAt_of_layers sC sD hsDl L, hsC, unitsAt_addLayer, unitsAt_of_layers s0 sB (by rw [hsA]) L]
          by_cases hL0 : L = layer <;> simp [hL0]
        have husedD : sD.used = s0.used ++ [col] := by
          rw [hsDu, hsC, addLayer_used, hsA]
        have hcolJc : ∀ y ∈ Jc, y.1.col ≠ col := by
          intro y hy hyc
          apply (hF y hy).2
          rw [hyc, husedD]
          simp
        refine ⟨(⟨layer, col, us⟩, 0) :: Jc.map fun x => (x.1, x.2 + 1), by simp [hlen], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro L
          rw [hL L, hunitsD L, List.map_cons, map_fst_shift_stg]
          by_cases hLl : L = layer
          · subst hLl
            simp
          · have hlL : ¬ layer = L := fun h => hLl h.symm
            simp [hLl, hlL]
        · rw [hU, husedD]
          simp
        · rw [List.map_cons, List.map_map]
          refine List.nodup_cons.mpr ⟨?_, hN⟩
          intro hc
          obtain ⟨y, hy, hyc⟩ := List.mem_map.mp hc
          exact hcolJc y hy hyc
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨hpool, hfresh⟩
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            refine ⟨(hF y hy).1, fun hc => (hF y hy).2 ?_⟩
            rw [husedD]
            exact List.mem_append_left _ hc
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact evaluate_down' C _ _ col CODE_EXP us hus
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact hD y hy
        · intro e he hne
          apply hM e _ (fun y hy => hne (y.1, y.2 + 1) (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨y, hy, rfl⟩))))
          exact hcm2 e (by rw [hcC]; exact he) (hne _ (List.mem_cons.mpr (Or.inl rfl)))
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨hlay, by simp, ⟨?_, hus⟩, rfl, ?_⟩
            · show s.hi.getD 0 - s.lo.getD 0 + 1 ≤ 256
              omega
            · exact hM _ hcm1 (fun y hy hyc => hcolJc y hy hyc.symm)
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            obtain ⟨hy1, hy2, hy3, hy4, hy5⟩ := hB y hy
            refine ⟨hy1, ?_, ?_, ?_, ?_⟩
            · simp only [List.length_cons]
              exact Nat.succ_lt_succ hy2
            · show ClassJobOf C pl (rest.getD y.2 default) y.1
              exact hy3
            · show (r.getD y.2 default).2.2 = y.1.L + 1
              exact hy4
            · show (y.1.col, max (0 : ℤ).natAbs ((((pl.sizes.getD (rest.getD y.2 default).1 0 : ℕ) : ℤ) - 1)).natAbs) ∈
                s1.codeMax
              exact hy5
        · intro t ht
          cases t with
          | zero =>
            refine ⟨rfl, Or.inr ⟨(⟨layer, col, us⟩, 0), List.mem_cons.mpr (Or.inl rfl), rfl, rfl, rfl, ?_, hus⟩⟩
            show s.hi.getD 0 - s.lo.getD 0 + 1 ≤ 256
            omega
          | succ t =>
            have := ClassCodeOf.shift [(⟨layer, col, us⟩, 0)] (hC t (by simpa using ht))
            simpa using this

/-! ## The values of the class codes -/

/-- **the evaluation of a sum's class table writes the class of the sum's value** (M3a as the hypothesis `EvalSumProp`) -/
theorem classJob_contrib (C : Ctx) (hE : EvalSumProp C) (s : Lin) (cmap : List (ℤ × ℕ)) (col : ℕ) (us : List SUnit)
    (hus : evaluate C (s.shiftTo0 (s.lo.getD 0) (s.hi.getD 0))
      ((fillTable cmap (rangeZ (s.lo.getD 0) (s.hi.getD 0))).map Lin.ofConst) col CODE_EXP = .ok us)
    (hs : ∀ e ∈ s.terms, TermOK C e) (hwf : s.WF)
    (v : ℕ → ℤ) (hn : v C.nameCol = 1) (hc : v C.constCol = 1)
    (hlo : s.lo.getD 0 ≤ s.eval v) (hhi : s.eval v ≤ s.hi.getD 0)
    (cl : ℕ) (hcl : cmap.lookup (s.eval v) = some cl) :
    (us.map fun u => SUnit.contrib C.sig C.anchor u v col).sum = ((cl : ℤ) : ℚ) * pow2 CODE_EXP := by
  set lo := s.lo.getD 0 with hlo'
  set hi := s.hi.getD 0 with hhi'
  have hzev : (s.shiftTo0 lo hi).eval v = s.eval v - lo := eval_shiftTo0 _ _ _ _ hwf
  have hlen : (((fillTable cmap (rangeZ lo hi)).map Lin.ofConst).length : ℤ) = hi - lo + 1 := by
    rw [List.length_map, fillTable_length, rangeZ_length]
    omega
  have hk : (s.eval v - lo).toNat < (hi - lo + 1).toNat := by omega
  have hget : ((fillTable cmap (rangeZ lo hi)).map Lin.ofConst).getD (s.eval v - lo).toNat default =
      Lin.ofConst (cl : ℤ) := by
    have hr : (rangeZ lo hi)[(s.eval v - lo).toNat]? = some (s.eval v) := by
      rw [rangeZ_getElem? lo hi _ hk]
      congr 1
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, fillTable_at cmap _ _ _ cl hr hcl]
    rfl
  rw [hE (s.shiftTo0 lo hi) ((fillTable cmap (rangeZ lo hi)).map Lin.ofConst) col us hus v hn hc ?_ ?_ ?_, hzev, hget,
    Lin.eval_ofConst]
  · intro L hL e he
    rcases List.mem_cons.mp hL with hL | hL
    · rw [hL] at he
      have he' : e ∈ (s.plus (Lin.make (-lo) [] (some (-lo)) (some (-lo)) none)).terms := he
      obtain ⟨e', he'', h1', h2'⟩ := terms_plus_from _ _ e he'
      rcases List.mem_append.mp he'' with h5 | h5
      · obtain ⟨a1, a2, a3, a4⟩ := hs e' h5
        exact ⟨h2' ▸ a1, h1' ▸ a2, h1' ▸ a3, h1' ▸ a4⟩
      · rw [(make_const_terms _ _ _ _ _).2] at h5
        simp at h5
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hL
      rw [terms_ofConst] at he
      cases he
  · rw [hzev, hlen, shiftTo0_hi]
    refine ⟨by omega, by omega, ?_⟩
    simp only [Option.getD_some]
    omega
  · intro L hL
    rcases List.mem_cons.mp hL with hL | hL
    · rw [hL]
      exact wf_shiftTo0 _ _ _ hwf
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hL
      exact wf_ofConst _

/-- **a kept shifted sum is the class of the sum's value**: when the classes are the values in order, the class of a value of the
range is its distance from the least value -/
theorem classIdent_lookup (cmap : List (ℤ × ℕ)) (lo hi sv : ℤ)
    (hid : ∀ v ∈ rangeZ lo hi, (cmap.lookup v).map (fun c => (c : ℤ)) = some (v - lo)) (h1 : lo ≤ sv) (h2 : sv ≤ hi) :
    ∃ c, cmap.lookup sv = some c ∧ (c : ℤ) = sv - lo := by
  have h := hid sv ((mem_rangeZ lo hi sv).mpr ⟨h1, h2⟩)
  cases hc : cmap.lookup sv with
  | none =>
    rw [hc] at h
    cases h
  | some c =>
    rw [hc] at h
    exact ⟨c, rfl, Option.some.inj h⟩

end VC.TB
