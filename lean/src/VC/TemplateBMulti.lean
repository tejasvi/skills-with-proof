/-
VC.TemplateBMulti: Template B is right for the programs with several sums (m > 1), lemma group L10 of the general theorem.  The
stages that `sumsUnits` builds, run in whole numbers (VC.IntSem) from the reading's codes at a mark where the program is called,
give the writer a value in the range of its labels whose label is the lookup at the sums, none included (`sums_right_multi`, the
counterpart of `sums_right1` for one sum).  The jobs of the class codes (VC.TemplateBClass) and of the stages (VC.TemplateBStages)
form one list J with the values σ that they write; `runStages_jobs` gives the values after the layers (`agreeBefore_runStages`).
-/
import VC.TemplateBClass

namespace VC.TB

open VC

/-! ## Lists -/

theorem exists_getElem?_stg {α : Type} : ∀ (l : List α) (x : α), x ∈ l → ∃ k : ℕ, l[k]? = some x
  | [], x, h => by simp at h
  | y :: l, x, h => by
    rcases List.mem_cons.mp h with h | h
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨k, hk⟩ := exists_getElem?_stg l x h
      exact ⟨k + 1, by simpa using hk⟩

theorem getElem?_getD_stg {α : Type} (d : α) : ∀ (l : List α) (t : ℕ), t < l.length → l[t]? = some (l.getD t d)
  | [], t, h => by simp at h
  | x :: l, 0, _ => by simp
  | x :: l, t + 1, h => by
    simp only [List.getElem?_cons_succ, List.getD_cons_succ]
    exact getElem?_getD_stg d l t (by simpa using h)

theorem withIdx_getD_stg {α : Type} [Inhabited α] (l : List α) (t : ℕ) (ht : t < l.length) :
    (withIdx l).getD t default = (t, l.getD t default) := by
  unfold withIdx
  rw [List.getD_eq_getElem?_getD, zip_getElem?_stg _ _ t t _ (List.getElem?_range ht) (getElem?_getD_stg default l t ht)]
  rfl

theorem lookup_mem_nodup_stg : ∀ (l : List (ℕ × ℤ)) (c : ℕ) (w : ℤ), (l.map (·.1)).Nodup → (c, w) ∈ l →
    l.lookup c = some w
  | [], c, w, _, h => by simp at h
  | (a, b) :: l, c, w, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with h1 | h1
    · rw [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp [List.lookup]
    · have hca : c ≠ a := by
        intro hca
        apply hnd.1
        rw [← hca]
        exact List.mem_map.mpr ⟨(c, w), h1, rfl⟩
      have hb : (c == a) = false := beq_false_of_ne hca
      simp only [List.lookup, hb]
      exact lookup_mem_nodup_stg l c w hnd.2 h1

theorem lookup_not_mem_stg : ∀ (l : List (ℕ × ℤ)) (c : ℕ), c ∉ l.map (·.1) → l.lookup c = none
  | [], c, _ => rfl
  | (a, b) :: l, c, h => by
    have hca : c ≠ a := fun hca => h (by rw [hca]; simp)
    have hb : (c == a) = false := beq_false_of_ne hca
    simp only [List.lookup, hb]
    exact lookup_not_mem_stg l c (fun h' => h (by simp only [List.map_cons, List.mem_cons]; exact Or.inr h'))

/-! ## The plan's class maps -/

theorem pSumMaps_getD (P : ProgB) (reach : List (List ℤ)) (j : ℕ) (hj : j < P.m) :
    (pSumMaps P reach).getD j [] =
      (classMap ((reach.zip (pLabs P reach)).map fun e => (e.1.getD j 0, e.1.eraseIdx j, e.2))).1 := by
  unfold pSumMaps pSumRes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem pSizes_getD (P : ProgB) (reach : List (List ℤ)) (j : ℕ) (hj : j < P.m) :
    (pSizes P reach).getD j 0 =
      (classMap ((reach.zip (pLabs P reach)).map fun e => (e.1.getD j 0, e.1.eraseIdx j, e.2))).2 := by
  unfold pSizes pSumRes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range hj]
  rfl

/-- the class of sum t at the assignment val (the class map of sum t at the sum's value) -/
def clvOf (pl : PlanB) (sums : List Lin) (val : ℕ → ℤ) (t : ℕ) : ℕ :=
  ((pl.sumMaps.getD t []).lookup ((sums.getD t default).eval val)).getD 0

/-- the values that the jobs of the class codes and of the stages write, by column -/
def jobVals (pl : PlanB) (sums : List Lin) (val : ℕ → ℤ) (Jc : List (Job × ℕ)) (Js : List (Job × ℤ × Lin × List ℤ)) :
    List (ℕ × ℤ) :=
  Jc.map (fun x => (x.1.col, ((clvOf pl sums val x.2 : ℕ) : ℤ))) ++ Js.map (fun x => (x.1.col, x.2.1))

/-! ## Template B with several sums -/

/-- **(Template B, several sums) the stages that `sumsUnits` builds are right in whole numbers.**  For a program with m > 1 sums,
at a mark where place q holds the class c q (the reading's codes: column 1 for c q, 0 for every other class of the place): after
the stages, the value that the writer reads lies in the range of its labels, and its label is the lookup at the sums (none
included: then the writer writes nothing); the writer's form reads code columns only. -/
theorem sums_right_multi (C : Ctx) (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (P : ProgB) (codes : ℕ → Codes) (first : ℕ) (z : Lin) (labels : List (Option String)) (layer : ℕ) (s : BState)
    (hrun : (sumsUnits C P codes first).run BState.empty = .ok ((z, labels, layer), s))
    (hm : 1 < P.m)
    (hnd : ∀ q, 1 ≤ q → q ≤ P.W → (P.cls q).Nodup)
    (hlen : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, (P.val q nm).length = P.m)
    (hcodes : ∀ q, 1 ≤ q → q ≤ P.W → (codes q).exp = CODE_EXP ∧
      ∀ e ∈ (codes q).cols, e.2 ≠ C.anchor ∧ e.2 ≠ C.nameCol ∧ e.2 ≠ C.constCol ∧ e.2 ∉ C.pool)
    (hpoolOK : ∀ c ∈ C.pool, TermOK C (c, 1, CODE_EXP))
    (c : ℕ → String) (hc : ∀ q, 1 ≤ q → q ≤ P.W → c q ∈ P.cls q) (val : ℕ → ℤ)
    (hval : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, ∀ col, (codes q).cols.lookup nm = some col →
      val col = if nm = c q then 1 else 0)
    (hpool0 : ∀ c ∈ C.pool, val c = 0) (hname1 : val C.nameCol = 1) (hconst1 : val C.constCol = 1)
    (hnn : C.nameCol ∉ C.pool) (hcn : C.constCol ∉ C.pool) :
    0 ≤ z.eval (runStages C.sig C.anchor s first val (layer - first)) ∧
    z.eval (runStages C.sig C.anchor s first val (layer - first)) < labels.length ∧
    z.eval (runStages C.sig C.anchor s first val (layer - first)) ≤ z.hi.getD ((labels.length : ℤ) - 1) ∧
    labels.getD (z.eval (runStages C.sig C.anchor s first val (layer - first))).toNat none = P.lookup (P.sums c) ∧
    (∀ e ∈ z.terms, TermOK C e) := by
  have hE := evalSumProp_holds C hna hca hnexp
  -- the steps of sumsUnits
  unfold sumsUnits at hrun
  obtain ⟨sums, s1, h1, h2⟩ := bind_run_ok _ _ _ _ _ hrun
  obtain ⟨hsums, rfl⟩ := liftE_run_ok _ _ _ _ h1
  obtain ⟨pl, s2, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
  obtain ⟨hpl, rfl⟩ := liftE_run_ok _ _ _ _ h3
  rw [if_pos hm] at h4
  unfold planUnits at h4
  obtain ⟨cc, sc, h5, h6⟩ := bind_run_ok _ _ _ _ _ h4
  obtain ⟨hslen, hsget⟩ := sumForms_getD P codes sums hsums
  rw [hslen] at h6
  -- the plan
  obtain ⟨reach, st, hreach, hst, hsm, hsz, hstm, hstg, -, hkept⟩ := lookupPlan_multi P pl hpl hm
  -- the tuple of the sums of the classes, its index among the reachable tuples, its classes and its label
  have hr : P.sums c ∈ reach := sums_mem_reachable P reach hreach c hc hlen
  obtain ⟨k, hk⟩ := exists_getElem?_stg reach (P.sums c) hr
  obtain ⟨rr, hrr_def⟩ : ∃ rr : List ℕ,
      rr = (List.range P.m).map fun i => (((pSumMaps P reach).getD i []).lookup ((P.sums c).getD i 0)).getD 0 :=
    ⟨_, rfl⟩
  have hrr : (pRowRed P reach)[k]? = some rr := by
    unfold pRowRed
    rw [hrr_def, List.getElem?_map, hk]
    rfl
  have hlab : (pLabs P reach)[k]? = some (P.lookup (P.sums c)) := by
    unfold pLabs
    rw [List.getElem?_map, hk]
    rfl
  have hclass : ∀ j, j < P.m → ∃ cl, (pl.sumMaps.getD j []).lookup ((P.sums c).getD j 0) = some cl ∧
      cl < (pSizes P reach).getD j 0 ∧ rr.getD j 0 = cl := by
    intro j hj
    have hmem : (P.sums c).getD j 0 ∈
        ((reach.zip (pLabs P reach)).map fun e => (e.1.getD j 0, e.1.eraseIdx j, e.2)).map (·.1) := by
      have h1 := mem_of_getElem?_stg _ k _ (zip_getElem?_stg reach (pLabs P reach) k _ _ hk hlab)
      exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, h1, rfl⟩, rfl⟩
    obtain ⟨cl, hcl, hlt⟩ := stage_class _ _ hmem
    refine ⟨cl, ?_, ?_, ?_⟩
    · rw [hsm, pSumMaps_getD P reach j hj]
      exact hcl
    · rw [pSizes_getD P reach j hj]
      exact hlt
    · rw [hrr_def, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
      show (((pSumMaps P reach).getD j []).lookup ((P.sums c).getD j 0)).getD 0 = cl
      rw [pSumMaps_getD P reach j hj, hcl]
      rfl
  -- the sums at the mark
  have hsum : ∀ j, j < P.m → ∃ fs, sumPlacesI P codes j = .ok fs ∧ sums.getD j default = fs.foldl Lin.plus Lin.zero0 ∧
      (sums.getD j default).eval val = (P.sums c).getD j 0 ∧ Sound (sums.getD j default) val ∧
      (sums.getD j default).WF ∧ ∀ e ∈ (sums.getD j default).terms, TermOK C e ∧ e.1 ∉ C.pool := by
    intro j hj
    obtain ⟨fs, hfs, hsj⟩ := hsget j hj
    obtain ⟨hev, hS, hWF⟩ := sumI_facts P codes j fs hfs hnd c hc val hval
    refine ⟨fs, hfs, hsj, ?_, ?_, ?_, ?_⟩
    · rw [hsj, hev, sums_getD P c j hj]
    · rw [hsj]; exact hS
    · rw [hsj]; exact hWF
    · rw [hsj]; exact sumI_terms C P codes j fs hfs hcodes
  have hclv : ∀ j, j < P.m → clvOf pl sums val j = rr.getD j 0 := by
    intro j hj
    obtain ⟨cl, hcl, _, hrrj⟩ := hclass j hj
    obtain ⟨_, _, _, hev, -⟩ := hsum j hj
    unfold clvOf
    rw [hev, hcl, hrrj]
    rfl
  -- the class codes
  obtain ⟨Jc, hcclen, hcL, hcU, hcN, hcF, hcD, -, hcB, hcC⟩ := classCodes_spec C pl first (withIdx sums) BState.empty sc cc h5
  have hwl : (withIdx sums).length = P.m := by
    unfold withIdx
    rw [List.length_zip, List.length_range, hslen, Nat.min_self]
  have hcode : ∀ j, j < P.m → ClassCodeOf C pl first Jc j (j, sums.getD j default) (cc.getD j default) := by
    intro j hj
    have := hcC j (by rw [hwl]; exact hj)
    rwa [withIdx_getD_stg sums j (by rw [hslen]; exact hj)] at this
  have hsizes : ∀ j, j < P.m → (cc.getD j default).2.1 = (pSizes P reach).getD j 0 := by
    intro j hj
    rw [(hcode j hj).1, hsz]
  -- the stages
  have hst' : planStages (pLabs P reach) (pRowRed P reach) (pSizes P reach) P.m P.m 1
      ((pRowRed P reach).map fun rr => rr.getD 0 0) (cc.getD 0 default).2.1 = .ok st := by
    rw [hsizes 0 (by omega)]
    exact hst
  obtain ⟨Js, hsL, hsU, hsN, hsF, hsD, hsB, hsR, -, -, -, -, -, hsS⟩ :=
    stages_sem C hE pl cc P.m (pLabs P reach) (pRowRed P reach) (pSizes P reach) hsizes hpoolOK k rr hrr
      (P.lookup (P.sums c)) hlab P.m 1 (cc.getD 0 default).1 (cc.getD 0 default).2.1 (cc.getD 0 default).2.2
      ((pRowRed P reach).map fun rr => rr.getD 0 0) sc s z labels layer st h6 hst'
      (by rw [hstm]; rfl) (by rw [hstg]; rfl) hkept (le_refl 1) (by simp)
  -- the jobs of the program and their values
  obtain ⟨J, hJ⟩ : ∃ J : List Job, J = Jc.map (·.1) ++ Js.map (·.1) := ⟨_, rfl⟩
  obtain ⟨vals, hvals⟩ : ∃ vals : List (ℕ × ℤ), vals = jobVals pl sums val Jc Js := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℤ, ∀ c, σ c = (vals.lookup c).getD (val c) := ⟨_, fun _ => rfl⟩
  have hvalsJ : vals.map (·.1) = J.map (·.col) := by
    rw [hvals, hJ]
    simp [jobVals, List.map_append, List.map_map, Function.comp_def]
  have hJcols : (J.map (·.col)).Nodup := by
    rw [hJ, List.map_append, List.map_map, List.map_map, List.nodup_append]
    refine ⟨hcN, hsN, ?_⟩
    intro a ha b hb hab
    obtain ⟨x, hx, hxa⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, hyb⟩ := List.mem_map.mp hb
    have hxa' : x.1.col = a := hxa
    have hyb' : y.1.col = b := hyb
    apply (hsF y hy).2
    rw [hcU, hyb', ← hab, ← hxa']
    exact List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hJpool : ∀ j ∈ J, j.col ∈ C.pool := by
    intro j hj
    rw [hJ] at hj
    rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
      exact (hcF x hx).1
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
      exact (hsF x hx).1
  have hvnd : (vals.map (·.1)).Nodup := by rw [hvalsJ]; exact hJcols
  have hσc : ∀ x ∈ Jc, σ x.1.col = ((clvOf pl sums val x.2 : ℕ) : ℤ) := by
    intro x hx
    rw [hσ, lookup_mem_nodup_stg vals x.1.col _ hvnd (by
      rw [hvals]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))]
    rfl
  have hσs : ∀ x ∈ Js, σ x.1.col = x.2.1 := by
    intro x hx
    rw [hσ, lookup_mem_nodup_stg vals x.1.col _ hvnd (by
      rw [hvals]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))]
    rfl
  have hσout : ∀ c, (∀ j ∈ J, j.col ≠ c) → σ c = val c := by
    intro c hc'
    rw [hσ, lookup_not_mem_stg vals c (by
      rw [hvalsJ]
      intro hm'
      obtain ⟨j, hj, hjc⟩ := List.mem_map.mp hm'
      exact hc' j hj hjc)]
    rfl
  -- the reading's columns keep their values
  have hreadv : ∀ L (v : ℕ → ℤ), AgreeBefore J σ L v → ∀ c, c ∉ C.pool → v c = val c := by
    intro L v hv c hcp
    rw [hv c (fun j hj hjc => absurd (hjc ▸ hJpool j hj) hcp)]
    exact hσout c (fun j hj hjc => hcp (hjc ▸ hJpool j hj))
  have hJnc : ∀ j ∈ J, j.col ≠ C.nameCol ∧ j.col ≠ C.constCol :=
    fun j hj => ⟨fun h => hnn (h ▸ hJpool j hj), fun h => hcn (h ▸ hJpool j hj)⟩
  have hσn : σ C.nameCol = 1 := by rw [hσout _ (fun j hj => (hJnc j hj).1)]; exact hname1
  have hσk : σ C.constCol = 1 := by rw [hσout _ (fun j hj => (hJnc j hj).2)]; exact hconst1
  have hJc_mem : ∀ x ∈ Jc, x.1 ∈ J := fun x hx => by
    rw [hJ]; exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hJs_mem : ∀ x ∈ Js, x.1 ∈ J := fun x hx => by
    rw [hJ]; exact List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  -- the class codes have the classes of the tuple
  have hcodeAt : ∀ j, j < P.m → CodeAt C J σ (cc.getD j default).1 (cc.getD j default).2.2 ((rr.getD j 0 : ℕ) : ℤ) ∧
      rr.getD j 0 < (pSizes P reach).getD j 0 ∧ first ≤ (cc.getD j default).2.2 := by
    intro j hj
    obtain ⟨cl, hcl, hclt, hrrj⟩ := hclass j hj
    obtain ⟨fs, hfs, hsj, hev, hS, hWF, hterms⟩ := hsum j hj
    rcases (hcode j hj).2 with ⟨⟨hnI, hid⟩, hcode1, hcode2⟩ | ⟨x, hx, hx2, hcode1, hcode2, -, -⟩
    · -- the shifted sum itself
      refine ⟨?_, by rw [hrrj]; exact hclt, by rw [hcode2]⟩
      rw [hcode1, hcode2]
      refine ⟨?_, wf_shiftTo0 _ _ _ hWF, ?_⟩
      · intro e he
        have he' : e ∈ ((sums.getD j default).plus (Lin.make (-((sums.getD j default).lo.getD 0)) []
            (some (-((sums.getD j default).lo.getD 0))) (some (-((sums.getD j default).lo.getD 0))) none)).terms := he
        obtain ⟨e', he'', h1', h2'⟩ := terms_plus_from _ _ e he'
        rcases List.mem_append.mp he'' with h5' | h5'
        · obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := hterms e' h5'
          exact ⟨h2' ▸ a1, h1' ▸ a2, h1' ▸ a3, h1' ▸ a4⟩
        · rw [(make_const_terms _ _ _ _ _).2] at h5'
          simp at h5'
      · intro v hv
        have hvs : (sums.getD j default).eval v = (sums.getD j default).eval val :=
          eval_congr _ v val (fun e he => hreadv _ v hv e.1 (hterms e he).2)
        obtain ⟨lo, hlo⟩ := Option.isSome_iff_exists.mp hS.2.2.2.1
        obtain ⟨hi, hhi⟩ := Option.isSome_iff_exists.mp hS.2.2.2.2
        have h1' := hS.2.1 lo hlo
        have h2' := hS.2.2.1 hi hhi
        rw [eval_shiftTo0 _ _ _ _ hWF, hvs, hlo]
        rw [hlo, hhi] at hid
        simp only [Option.getD_some] at hid ⊢
        obtain ⟨c', hc', hc'v⟩ := classIdent_lookup _ lo hi _ hid h1' h2'
        rw [hev] at hc'
        rw [hcl] at hc'
        cases hc'
        rw [hrrj, hc'v]
    · -- a stored column written by the job x
      have hxJ : x.1 ∈ J := hJc_mem x hx
      refine ⟨?_, by rw [hrrj]; exact hclt, by rw [hcode2]; have := (hcB x hx).1; omega⟩
      rw [hcode1, hcode2]
      refine ⟨?_, Lin.wf_stored _ _ _ _, ?_⟩
      · intro e he
        rw [terms_stored, List.mem_singleton] at he
        subst he
        exact hpoolOK _ (hcF x hx).1
      · intro v hv
        rw [Lin.eval_stored]
        rw [hv x.1.col (fun j' hj' hjc => by
          rw [(List.inj_on_of_nodup_map hJcols) hj' hxJ hjc]
          exact Nat.lt_succ_self _)]
        rw [hσc x hx, hx2, hclv j hj]
  -- the values of every job
  have hjobs : ∀ j ∈ J, ∀ v : ℕ → ℤ, AgreeBefore J σ j.L v →
      (j.us.map fun u => SUnit.contrib C.sig C.anchor u v j.col).sum = (σ j.col : ℚ) * pow2 CODE_EXP := by
    intro j hj v hv
    have hvn : v C.nameCol = 1 := by
      rw [hv C.nameCol (fun j' hj' hjc => absurd hjc (hJnc j' hj').1)]
      exact hσn
    have hvc : v C.constCol = 1 := by
      rw [hv C.constCol (fun j' hj' hjc => absurd hjc (hJnc j' hj').2)]
      exact hσk
    rw [hJ] at hj
    rcases List.mem_append.mp hj with hj | hj
    · -- a class code job
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
      obtain ⟨-, hx2, hxjob, -, -⟩ := hcB x hx
      have hx2' : x.2 < P.m := by rw [← hwl]; exact hx2
      rw [withIdx_getD_stg sums x.2 (by rw [hslen]; exact hx2')] at hxjob
      obtain ⟨-, hev⟩ := hxjob
      obtain ⟨cl, hcl, _, hrrj⟩ := hclass x.2 hx2'
      obtain ⟨fs, hfs, hsj, hev', hS, hWF, hterms⟩ := hsum x.2 hx2'
      have hvs : (sums.getD x.2 default).eval v = (sums.getD x.2 default).eval val :=
        eval_congr _ v val (fun e he => hreadv _ v hv e.1 (hterms e he).2)
      obtain ⟨lo, hlo⟩ := Option.isSome_iff_exists.mp hS.2.2.2.1
      obtain ⟨hi, hhi⟩ := Option.isSome_iff_exists.mp hS.2.2.2.2
      have h1' := hS.2.1 lo hlo
      have h2' := hS.2.2.1 hi hhi
      have hcl' : (pl.sumMaps.getD x.2 []).lookup ((sums.getD x.2 default).eval v) = some cl := by
        rw [hvs, hev']
        exact hcl
      rw [classJob_contrib C hE (sums.getD x.2 default) (pl.sumMaps.getD x.2 []) x.1.col x.1.us hev
        (fun e he => (hterms e he).1) hWF v hvn hvc (by rw [hvs, hlo]; exact h1') (by rw [hvs, hhi]; exact h2') cl hcl',
        hσc x hx, hclv x.2 hx2', hrrj]
    · -- a stage job
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
      obtain ⟨hjobS, -⟩ := hsS J σ (fun y hy => ⟨hJs_mem y hy, hσs y hy⟩) hJcols hJnc hσn hσk (rr.getD 0 0)
        (by rw [List.getElem?_map, hrr]; rfl) (by rw [hsizes 0 (by omega)]; exact (hcodeAt 0 (by omega)).2.1)
        (hcodeAt 0 (by omega)).1 (fun j' _ hj2 => ⟨(hcodeAt j' hj2).1, (hcodeAt j' hj2).2.1⟩)
      exact hjobS x hx v hv
  -- the writer
  obtain ⟨-, -, -, -, -, -, hzt, hw⟩ := hsS J σ (fun y hy => ⟨hJs_mem y hy, hσs y hy⟩) hJcols hJnc hσn hσk (rr.getD 0 0)
    (by rw [List.getElem?_map, hrr]; rfl) (by rw [hsizes 0 (by omega)]; exact (hcodeAt 0 (by omega)).2.1)
    (hcodeAt 0 (by omega)).1 (fun j' _ hj2 => ⟨(hcodeAt j' hj2).1, (hcodeAt j' hj2).2.1⟩)
  have hfirst0 : first ≤ (cc.getD 0 default).2.2 := (hcodeAt 0 (by omega)).2.2
  have hfl : first ≤ layer := le_trans hfirst0 hsR
  have hempty : ∀ L, unitsAt BState.empty L = [] := fun _ => rfl
  have hagree := agreeBefore_runStages C.sig C.anchor first (layer - first) s val σ J
    (fun L _ _ => by
      rw [hsL L, hcL L, hempty, List.nil_append, hJ, List.filter_append, List.flatMap_append])
    (fun j hj => by
      rw [hJ] at hj
      rcases List.mem_append.mp hj with hj | hj
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
        exact (hcB x hx).1
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
        exact le_trans hfirst0 (hsB x hx).1)
    hJcols hσout (fun j hj => hpool0 _ (hJpool j hj))
    (fun j hj => by
      rw [hJ] at hj
      rcases List.mem_append.mp hj with hj | hj
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
        exact hcD x hx
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
        exact hsD x hx)
    hjobs (layer - first) le_rfl
  rw [show first + (layer - first) = layer by omega] at hagree
  exact ⟨(hw _ hagree).1, (hw _ hagree).2.1, (hw _ hagree).2.2.1, (hw _ hagree).2.2.2, hzt⟩

end VC.TB
