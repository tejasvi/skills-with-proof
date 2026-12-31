/-
VC.TemplateBPeriod: Template B's period path (one sum whose range has more than 256 values, the lookup periodic with period M): what
the port's `periodUnits` builds, step by step (`groupResidues_spec`, `reduceRound_spec`), and, toward `period_right`, the values that
its stages leave at a mark.
-/
import VC.TemplateB
import VC.TemplateBLin
import VC.TemplateBRun

namespace VC.TB

open VC

/-! ## Pairs of a list, as the rounds take them -/

/-- the pairs from the left -/
def pairsL {α : Type} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: pairsL rest
  | _ => []

/-- the element left over (for an odd length) -/
def leftL {α : Type} : List α → List α
  | [] => []
  | [a] => [a]
  | _ :: _ :: rest => leftL rest

/-- a round of reductions is the pairs reduced, then the element left over -/
theorem pairRed_eq (M : ℤ) : ∀ l : List ℤ, pairRed M l = (pairsL l).map (fun p => (p.1 + p.2) % M) ++ leftL l
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest => by
    simp only [pairRed, pairsL, leftL, List.map_cons, List.cons_append, pairRed_eq M rest]

theorem pairsL_map {α β : Type} (f : α → β) : ∀ l : List α, pairsL (l.map f) = (pairsL l).map (fun p => (f p.1, f p.2))
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest => by simp only [List.map_cons, pairsL, pairsL_map f rest]

theorem leftL_map {α β : Type} (f : α → β) : ∀ l : List α, leftL (l.map f) = (leftL l).map f
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest => by simp only [List.map_cons, leftL, leftL_map f rest]

/-! ## The jobs of the period path -/

/-- the partial sum of a group of place forms -/
def grpTot (g : List Lin) : Lin := g.foldl Lin.plus Lin.zero0

/-- the integer that a group's job evaluates: its partial sum shifted to start at 0 -/
def grpZ (g : List Lin) : Lin :=
  (grpTot g).plus (Lin.make (-((grpTot g).lo.getD 0)) [] (some (-((grpTot g).lo.getD 0))) (some (-((grpTot g).lo.getD 0))) none)

/-- the table of a group's job: x ↦ (x + least) mod M -/
def grpTable (M : ℤ) (g : List Lin) : List Lin :=
  (List.range ((grpTot g).hi.getD 0 - (grpTot g).lo.getD 0 + 1).toNat).map fun (x : ℕ) =>
    Lin.ofConst (((x : ℤ) + (grpTot g).lo.getD 0) % M)

/-- the table of a reduction's job: x ↦ x mod M on 0 .. 2M - 2 -/
def redTable (M : ℤ) : List Lin := (List.range (2 * M - 1).toNat).map fun (x : ℕ) => Lin.ofConst ((x : ℤ) % M)

/-- **what `groupResidues` builds**: one new column of the pool per group (distinct, not used before), the group's residue stored
there, and one job per group (the evaluation of its table at its shifted partial sum into its column); the layers do not change -/
theorem groupResidues_spec (C : Ctx) (M : ℤ) : ∀ (gs : List (List Lin)) (s s' : BState) (res : List Lin)
    (jobs : List (List SUnit)), (groupResidues C M gs).run s = .ok ((res, jobs), s') →
    ∃ cols : List ℕ, cols.length = gs.length ∧
      res = cols.map (fun c => Lin.stored c CODE_EXP 0 (M - 1)) ∧
      List.Forall₂ (fun (gc : List Lin × ℕ) (us : List SUnit) =>
        evaluate C (grpZ gc.1) (grpTable M gc.1) gc.2 CODE_EXP = .ok us) (gs.zip cols) jobs ∧
      s'.used = s.used ++ cols ∧ s'.layers = s.layers ∧ (∀ c ∈ cols, c ∈ C.pool ∧ c ∉ s.used) ∧ cols.Nodup
  | [], s, s', res, jobs, h => by
    have e : (groupResidues C M []).run s = .ok (([], []), s) := rfl
    rw [e] at h
    cases h
    exact ⟨[], rfl, rfl, List.Forall₂.nil, by simp, rfl, by simp, List.nodup_nil⟩
  | g :: gs, s, s', res, jobs, h => by
    unfold groupResidues at h
    dsimp only at h
    obtain ⟨cols1, s1, h1, h2⟩ := bind_run_ok _ _ _ _ _ h
    obtain ⟨col, hcols1, hpool, hfresh, hs1⟩ := take1_run_ok C s s1 cols1 h1
    subst hcols1
    obtain ⟨us, s2, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
    obtain ⟨hus, hs2⟩ := liftE_run_ok _ _ _ _ h3
    obtain ⟨st, s3, h5, h6⟩ := bind_run_ok _ _ _ _ _ h4
    obtain ⟨hst, hs3u, hs3l⟩ := storedB_run_ok _ _ _ _ _ _ h5
    obtain ⟨r, s4, h7, h8⟩ := bind_run_ok _ _ _ _ _ h6
    obtain ⟨cols, hlen, hres, hjobs, hused, hlay, hfr, hnd⟩ := groupResidues_spec C M gs s3 s4 r.1 r.2 h7
    cases h8
    have hs1u : s1.used = s.used ++ [col] := by rw [hs1]
    have hs1l : s1.layers = s.layers := by rw [hs1]
    refine ⟨col :: cols, by simp [hlen], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hst, hres]
      rfl
    · exact List.Forall₂.cons hus hjobs
    · rw [hused, hs3u, hs2, hs1u]
      simp
    · rw [hlay, hs3l, hs2, hs1l]
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨hpool, hfresh⟩
      · have := hfr c hc
        refine ⟨this.1, fun hcu => this.2 ?_⟩
        rw [hs3u, hs2, hs1u]
        exact List.mem_append_left _ hcu
    · refine List.nodup_cons.mpr ⟨fun hc => ?_, hnd⟩
      have := (hfr col hc).2
      apply this
      rw [hs3u, hs2, hs1u]
      simp

/-- **what `reduceRound` builds**: one new column of the pool per pair (distinct, not used before), the pair's reduced residue
stored there, the element left over kept, and one job per pair (the evaluation of x ↦ x mod M at the pair's sum into its column);
the layers do not change -/
theorem reduceRound_spec (C : Ctx) (M : ℤ) : ∀ (rs : List Lin) (s s' : BState) (nw : List Lin)
    (jobs : List (List SUnit)), (reduceRound C M rs).run s = .ok ((nw, jobs), s') →
    ∃ cols : List ℕ, cols.length = (pairsL rs).length ∧
      nw = (cols.map fun c => Lin.stored c CODE_EXP 0 (M - 1)) ++ leftL rs ∧
      List.Forall₂ (fun (pc : (Lin × Lin) × ℕ) (us : List SUnit) =>
        evaluate C (pc.1.1.plusR pc.1.2 0 (2 * M - 2)) (redTable M) pc.2 CODE_EXP = .ok us) ((pairsL rs).zip cols) jobs ∧
      s'.used = s.used ++ cols ∧ s'.layers = s.layers ∧ (∀ c ∈ cols, c ∈ C.pool ∧ c ∉ s.used) ∧ cols.Nodup
  | [], s, s', nw, jobs, h => by
    have e : (reduceRound C M []).run s = .ok (([], []), s) := rfl
    rw [e] at h
    cases h
    exact ⟨[], rfl, rfl, List.Forall₂.nil, by simp, rfl, by simp, List.nodup_nil⟩
  | [a], s, s', nw, jobs, h => by
    have e : (reduceRound C M [a]).run s = .ok (([a], []), s) := rfl
    rw [e] at h
    cases h
    exact ⟨[], rfl, rfl, List.Forall₂.nil, by simp, rfl, by simp, List.nodup_nil⟩
  | a :: b :: rest, s, s', nw, jobs, h => by
    unfold reduceRound at h
    dsimp only at h
    obtain ⟨cols1, s1, h1, h2⟩ := bind_run_ok _ _ _ _ _ h
    obtain ⟨col, hcols1, hpool, hfresh, hs1⟩ := take1_run_ok C s s1 cols1 h1
    subst hcols1
    obtain ⟨us, s2, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
    obtain ⟨hus, hs2⟩ := liftE_run_ok _ _ _ _ h3
    obtain ⟨st, s3, h5, h6⟩ := bind_run_ok _ _ _ _ _ h4
    obtain ⟨hst, hs3u, hs3l⟩ := storedB_run_ok _ _ _ _ _ _ h5
    obtain ⟨r, s4, h7, h8⟩ := bind_run_ok _ _ _ _ _ h6
    obtain ⟨cols, hlen, hnw, hjobs, hused, hlay, hfr, hnd⟩ := reduceRound_spec C M rest s3 s4 r.1 r.2 h7
    cases h8
    have hs1u : s1.used = s.used ++ [col] := by rw [hs1]
    have hs1l : s1.layers = s.layers := by rw [hs1]
    refine ⟨col :: cols, by simp [pairsL, hlen], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hst, hnw]
      rfl
    · exact List.Forall₂.cons hus hjobs
    · rw [hused, hs3u, hs2, hs1u]
      simp
    · rw [hlay, hs3l, hs2, hs1l]
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨hpool, hfresh⟩
      · have := hfr c hc
        refine ⟨this.1, fun hcu => this.2 ?_⟩
        rw [hs3u, hs2, hs1u]
        exact List.mem_append_left _ hcu
    · refine List.nodup_cons.mpr ⟨fun hc => ?_, hnd⟩
      have := (hfr col hc).2
      apply this
      rw [hs3u, hs2, hs1u]
      simp


/-! ## The terms the jobs read -/

/-- a term reads a code column at the codes' scale, not the anchor, the name column or the constant column -/
def TermOK (C : Ctx) (e : ℕ × ℤ × ℤ) : Prop := e.2.2 = CODE_EXP ∧ e.1 ≠ C.anchor ∧ e.1 ≠ C.nameCol ∧ e.1 ≠ C.constCol

/-- the columns and exponents of merged terms come from the two lists -/
theorem mergeTerms_from : ∀ (u t : List (ℕ × ℤ × ℤ)), ∀ e ∈ Lin.mergeTerms t u, ∃ e' ∈ t ++ u, e'.1 = e.1 ∧ e'.2.2 = e.2.2
  | [], t => by
    intro e he
    exact ⟨e, List.mem_append_left _ he, rfl, rfl⟩
  | e0 :: u, t => by
    intro e he
    have hstep : Lin.mergeTerms t (e0 :: u) = Lin.mergeTerms (if t.any (·.1 == e0.1) then
        t.map (fun f => if f.1 == e0.1 then (f.1, f.2.1 + e0.2.1, f.2.2) else f) else t ++ [e0]) u := rfl
    rw [hstep] at he
    obtain ⟨e', he', h1, h2⟩ := mergeTerms_from u _ e he
    rcases List.mem_append.mp he' with he'' | he''
    · split at he''
      · obtain ⟨f, hf, hfe⟩ := List.mem_map.mp he''
        have hc : f.1 = e'.1 ∧ f.2.2 = e'.2.2 := by
          rw [← hfe]
          by_cases hb : (f.1 == e0.1) = true
          · simp [hb]
          · simp [hb]
        exact ⟨f, List.mem_append_left _ hf, hc.1.trans h1, hc.2.trans h2⟩
      · rcases List.mem_append.mp he'' with h3 | h3
        · exact ⟨e', List.mem_append_left _ h3, h1, h2⟩
        · simp only [List.mem_singleton] at h3
          subst h3
          exact ⟨e', List.mem_append_right _ (by simp), h1, h2⟩
    · exact ⟨e', List.mem_append_right _ (List.mem_cons.mpr (Or.inr he'')), h1, h2⟩

theorem terms_plus_from (L M : Lin) : ∀ e ∈ (L.plus M).terms, ∃ e' ∈ L.terms ++ M.terms, e'.1 = e.1 ∧ e'.2.2 = e.2.2 := by
  intro e he
  rw [plus_eq, (make_const_terms _ _ _ _ _).2] at he
  exact mergeTerms_from M.terms L.terms e (List.mem_of_mem_filter (List.mem_of_mem_filter he))

theorem terms_plusR_from (L M : Lin) (lo hi : ℤ) :
    ∀ e ∈ (L.plusR M lo hi).terms, ∃ e' ∈ L.terms ++ M.terms, e'.1 = e.1 ∧ e'.2.2 = e.2.2 := by
  intro e he
  unfold Lin.plusR at he
  dsimp only at he
  split at he
  · rw [(make_const_terms _ _ _ _ _).2] at he
    simp at he
  · rw [(make_const_terms _ _ _ _ _).2] at he
    exact mergeTerms_from M.terms L.terms e (List.mem_of_mem_filter (List.mem_of_mem_filter he))

/-- TermOK of every term of a sum of forms over a list, from its parts -/
theorem termOK_foldl (C : Ctx) : ∀ (fs : List Lin) (L : Lin), (∀ e ∈ L.terms, TermOK C e) →
    (∀ f ∈ fs, ∀ e ∈ f.terms, TermOK C e) → ∀ e ∈ (fs.foldl Lin.plus L).terms, TermOK C e
  | [], L, hL, _ => hL
  | f :: fs, L, hL, hfs => by
    rw [List.foldl_cons]
    apply termOK_foldl C fs (L.plus f) _ (fun g hg => hfs g (List.mem_cons.mpr (Or.inr hg)))
    intro e he
    obtain ⟨e', he', h1, h2⟩ := terms_plus_from L f e he
    have hok : TermOK C e' := by
      rcases List.mem_append.mp he' with h | h
      · exact hL e' h
      · exact hfs f (by simp) e' h
    obtain ⟨a1, a2, a3, a4⟩ := hok
    exact ⟨h2 ▸ a1, h1 ▸ a2, h1 ▸ a3, h1 ▸ a4⟩

theorem terms_ofConst (c : ℤ) : (Lin.ofConst c).terms = [] := by
  unfold Lin.ofConst
  rw [(make_const_terms _ _ _ _ _).2]
  rfl

theorem terms_zero0 : Lin.zero0.terms = [] := by
  unfold Lin.zero0
  rw [(make_const_terms _ _ _ _ _).2]
  rfl

/-- the terms of a place form read the place's code columns at the codes' scale -/
theorem placeForms_terms (cp : Codes) (classes : List String) (tbl : String → ℤ) (L : Lin)
    (h : placeForms cp classes tbl = .ok L) : ∀ e ∈ L.terms, e.2.2 = cp.exp ∧ e.1 ∈ cp.cols.map (·.2) := by
  obtain ⟨_, hL⟩ := placeForms_ok cp classes tbl L h
  intro e he
  rw [hL, (make_const_terms _ _ _ _ _).2] at he
  have he2 := List.mem_of_mem_filter he
  obtain ⟨nm, _, hnm⟩ := List.mem_filterMap.mp he2
  cases hl : cp.cols.lookup nm with
  | none => rw [hl] at hnm; cases hnm
  | some col =>
    rw [hl] at hnm
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hnm
    obtain ⟨_, hce⟩ := hnm
    subst hce
    refine ⟨rfl, ?_⟩
    obtain ⟨l1, l2, hl12, _⟩ := List.lookup_eq_some_iff.mp hl
    exact List.mem_map.mpr ⟨(nm, col), by rw [hl12]; simp, rfl⟩

/-! ## M3a as a hypothesis -/

/-- M3a (VC.Lemmas `evaluate_sum`), as a proposition about the compiler's `evaluate` -/
def EvalSumProp (C : Ctx) : Prop :=
  ∀ (z : Lin) (table : List Lin) (outCol : ℕ) (us : List SUnit), evaluate C z table outCol CODE_EXP = .ok us →
    ∀ (val : ℕ → ℤ), val C.nameCol = 1 → val C.constCol = 1 →
    (∀ L ∈ z :: table, ∀ e ∈ L.terms, e.2.2 = CODE_EXP ∧ e.1 ≠ C.anchor ∧ e.1 ≠ C.nameCol ∧ e.1 ≠ C.constCol) →
    (0 ≤ z.eval val ∧ z.eval val < table.length ∧ z.eval val ≤ z.hi.getD ((table.length : ℤ) - 1)) →
    (∀ L ∈ z :: table, L.WF) →
    (us.map fun u => SUnit.contrib C.sig C.anchor u val outCol).sum =
      ((table.getD (z.eval val).toNat default).eval val : ℚ) * pow2 CODE_EXP

theorem wf_ofConst (c : ℤ) : (Lin.ofConst c).WF := by
  unfold Lin.ofConst
  exact Lin.wf_make _ _ _ _ _ (by simp)

/-! ## The value each job writes -/

theorem redTable_length (M : ℤ) (hM : 0 < M) : ((redTable M).length : ℤ) = 2 * M - 1 := by
  unfold redTable
  rw [List.length_map, List.length_range]
  omega

theorem redTable_eval (M : ℤ) (x : ℤ) (hx0 : 0 ≤ x) (hx : x < 2 * M - 1) (v : ℕ → ℤ) :
    ((redTable M).getD x.toNat default).eval v = x % M := by
  unfold redTable
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  show (Lin.ofConst (((x.toNat : ℕ) : ℤ) % M)).eval v = x % M
  rw [Lin.eval_ofConst, Int.toNat_of_nonneg hx0]

/-- **a reduction's job** writes (a + b) mod M for the residues a, b of its two columns -/
theorem redJob_contrib (C : Ctx) (hE : EvalSumProp C) (M : ℤ) (hM : 0 < M) (ca cb col : ℕ) (hab : ca ≠ cb)
    (hca : TermOK C (ca, 1, CODE_EXP)) (hcb : TermOK C (cb, 1, CODE_EXP)) (us : List SUnit)
    (hus : evaluate C ((Lin.stored ca CODE_EXP 0 (M - 1)).plusR (Lin.stored cb CODE_EXP 0 (M - 1)) 0 (2 * M - 2))
      (redTable M) col CODE_EXP = .ok us)
    (v : ℕ → ℤ) (hn : v C.nameCol = 1) (hc : v C.constCol = 1) (ha : 0 ≤ v ca ∧ v ca < M) (hb : 0 ≤ v cb ∧ v cb < M) :
    (us.map fun u => SUnit.contrib C.sig C.anchor u v col).sum = (((v ca + v cb) % M : ℤ) : ℚ) * pow2 CODE_EXP := by
  set z := (Lin.stored ca CODE_EXP 0 (M - 1)).plusR (Lin.stored cb CODE_EXP 0 (M - 1)) 0 (2 * M - 2) with hz
  have hev : z.eval v = v ca + v cb := by
    rw [hz, eval_plusR _ _ _ _ _ (Lin.wf_stored _ _ _ _), Lin.eval_stored, Lin.eval_stored]
  -- the two terms are on distinct columns, so the sum keeps its range 0 .. 2M - 2
  have hm : Lin.mergeTerms [(ca, 1, CODE_EXP)] [(cb, 1, CODE_EXP)] = [(ca, 1, CODE_EXP), (cb, 1, CODE_EXP)] := by
    have hb : ([(ca, (1 : ℤ), CODE_EXP)].any (·.1 == cb)) = false := by simp [hab, Ne.symm hab]
    unfold Lin.mergeTerms
    simp only [List.foldl_cons, List.foldl_nil, hb, Bool.false_eq_true, if_false]
    rfl
  have hterms : z.terms = [(ca, 1, CODE_EXP), (cb, 1, CODE_EXP)] := by
    rw [hz]
    unfold Lin.plusR
    rw [terms_stored, terms_stored, hm]
    rfl
  have hhi : z.hi = some (2 * M - 2) := by
    rw [hz]
    unfold Lin.plusR
    rw [terms_stored, terms_stored, hm]
    rfl
  have hlen := redTable_length M hM
  rw [hE z (redTable M) col us hus v hn hc ?_ ?_ ?_, hev, redTable_eval M _ (by omega) (by omega)]
  · intro L hL e he
    rcases List.mem_cons.mp hL with hL | hL
    · rw [hL, hterms] at he
      rcases List.mem_cons.mp he with he | he
      · rw [he]; exact hca
      · rw [List.mem_singleton] at he
        rw [he]; exact hcb
    · unfold redTable at hL
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hL
      rw [terms_ofConst] at he
      cases he
  · rw [hev, hhi, hlen]
    refine ⟨by omega, by omega, ?_⟩
    simp only [Option.getD_some]
    omega
  · intro L hL
    rcases List.mem_cons.mp hL with hL | hL
    · rw [hL, hz]
      exact wf_plusR _ _ _ _ (Lin.wf_stored _ _ _ _)
    · unfold redTable at hL
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hL
      exact wf_ofConst _


/-! ## The rounds -/

/-- the stored residue of a column -/
def resL (M : ℤ) (c : ℕ) : Lin := Lin.stored c CODE_EXP 0 (M - 1)

theorem unitsAt_of_layers (s s' : BState) (h : s'.layers = s.layers) (L : ℕ) : unitsAt s' L = unitsAt s L := by
  unfold unitsAt
  rw [h]

/-- no job placed from layer `layer` on lands below it -/
theorem filter_below_nil (Ls : List ℕ) (jobs : List (List SUnit)) (layer r L : ℕ) (hL : L < layer)
    (hrange : ∀ L'' ∈ Ls, layer ≤ L'' ∧ L'' ≤ r) :
    ((Ls.zip jobs).filter (fun e => decide (e.1 = L))).flatMap (·.2) = [] := by
  have hnone : (Ls.zip jobs).filter (fun e => decide (e.1 = L)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have := (hrange e.1 (List.of_mem_zip he).1).1
    simp only [decide_eq_true_eq]
    omega
  rw [hnone]
  rfl

/-- no job placed up to layer r lands above it -/
theorem filter_above_nil (Ls : List ℕ) (jobs : List (List SUnit)) (layer r L : ℕ) (hL : r < L)
    (hrange : ∀ L'' ∈ Ls, layer ≤ L'' ∧ L'' ≤ r) :
    ((Ls.zip jobs).filter (fun e => decide (e.1 = L))).flatMap (·.2) = [] := by
  have hnone : (Ls.zip jobs).filter (fun e => decide (e.1 = L)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have := (hrange e.1 (List.of_mem_zip he).1).2
    simp only [decide_eq_true_eq]
    omega
  rw [hnone]
  rfl

/-- **(bookkeeping) the rounds start at their layer and change no layer below it** -/
theorem reduceRounds_layers (C : Ctx) (M : ℤ) : ∀ (fuel : ℕ) (res : List Lin) (layer : ℕ) (s0 s1 : BState)
    (res' : List Lin) (layer' : ℕ), (reduceRounds C M res layer fuel).run s0 = .ok ((res', layer'), s1) →
    layer ≤ layer' ∧ (∀ L, L < layer → unitsAt s1 L = unitsAt s0 L)
  | 0, res, layer, s0, s1, res', layer', h => by
    have e : (reduceRounds C M res layer 0).run s0 = .ok ((res, layer), s0) := rfl
    rw [e] at h
    cases h
    exact ⟨le_refl _, fun _ _ => rfl⟩
  | fuel + 1, res, layer, s0, s1, res', layer', h => by
    simp only [reduceRounds] at h
    by_cases hlen : res.length ≤ 2
    · rw [if_pos hlen] at h
      cases h
      exact ⟨le_refl _, fun _ _ => rfl⟩
    · rw [if_neg hlen] at h
      obtain ⟨r, s0a, h1, h2⟩ := bind_run_ok _ _ _ _ _ h
      obtain ⟨last, s0b, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
      obtain ⟨cols, _, _, _, _, hlay, _, _⟩ := reduceRound_spec C M res s0 s0a r.1 r.2 h1
      rw [placeJobs_eq] at h3
      obtain ⟨Ls, _, hrange, hlast, hunits, _, _⟩ := placeJobsFrom_spec C r.2 layer layer s0a s0b last h3
      obtain ⟨hl', hkeep⟩ := reduceRounds_layers C M fuel r.1 (last + 1) s0b s1 res' layer' h4
      refine ⟨by omega, fun L hL => ?_⟩
      rw [hkeep L (by omega), hunits L, filter_below_nil Ls r.2 layer last L hL hrange, List.append_nil]
      exact unitsAt_of_layers s0 s0a hlay L

/-! ### pairs of columns -/

theorem pairsL_leftL_length {α : Type} : ∀ l : List α, (pairsL l).length + (leftL l).length = (l.length + 1) / 2
  | [] => by simp [pairsL, leftL]
  | [a] => by simp [pairsL, leftL]
  | a :: b :: rest => by
    have ih := pairsL_leftL_length rest
    simp only [pairsL, leftL, List.length_cons]
    omega

theorem mem_leftL {α : Type} : ∀ (l : List α) (x : α), x ∈ leftL l → x ∈ l
  | [], x, h => h
  | [a], x, h => h
  | a :: b :: rest, x, h => by
    simp only [leftL] at h
    exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (mem_leftL rest x h))))

theorem nodup_leftL {α : Type} : ∀ l : List α, l.Nodup → (leftL l).Nodup
  | [], _ => List.nodup_nil
  | [a], h => h
  | a :: b :: rest, h => by
    simp only [leftL]
    exact nodup_leftL rest ((List.nodup_cons.mp (List.nodup_cons.mp h).2).2)

theorem mem_pairsL {α : Type} : ∀ (l : List α) (p : α × α), l.Nodup → p ∈ pairsL l → p.1 ≠ p.2 ∧ p.1 ∈ l ∧ p.2 ∈ l
  | [], p, _, h => by simp [pairsL] at h
  | [a], p, _, h => by simp [pairsL] at h
  | a :: b :: rest, p, hnd, h => by
    simp only [pairsL, List.mem_cons] at h
    have h1 := List.nodup_cons.mp hnd
    have h2 := List.nodup_cons.mp h1.2
    rcases h with rfl | h
    · refine ⟨fun hab => h1.1 (List.mem_cons.mpr (Or.inl hab)), by simp, by simp⟩
    · obtain ⟨q1, q2, q3⟩ := mem_pairsL rest p h2.2 h
      exact ⟨q1, by simp [q2], by simp [q3]⟩

theorem lookup_zip_cons_ne {β : Type} (c c' : ℕ) (b : β) (l : List (ℕ × β)) (h : c' ≠ c) :
    ((c, b) :: l).lookup c' = l.lookup c' := by
  rw [List.lookup_cons]
  have hb : (c' == c) = false := by simp [h]
  rw [hb]

/-- the values of the columns of a round, read through the column ↦ pair map -/
theorem map_lookup_zip {β : Type} (g : β → ℤ) : ∀ (cols : List ℕ) (ps : List β), cols.Nodup → cols.length = ps.length →
    cols.map (fun c => ((cols.zip ps).lookup c).elim 0 g) = ps.map g
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | c :: cols, p :: ps, hnd, hlen => by
    have h1 := List.nodup_cons.mp hnd
    have ih := map_lookup_zip g cols ps h1.2 (by simpa using hlen)
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons_self, Option.elim_some, List.cons.injEq, true_and]
    rw [← ih]
    apply List.map_congr_left
    intro c' hc'
    have hne : c' ≠ c := fun h => h1.1 (h ▸ hc')
    rw [lookup_zip_cons_ne c c' p _ hne]

/-- **what `reduceRound` builds from residue columns** (the form the rounds use) -/
theorem colsRound_spec (C : Ctx) (M : ℤ) : ∀ (cols0 : List ℕ) (s s' : BState) (nw : List Lin)
    (jobs : List (List SUnit)), (reduceRound C M (cols0.map (resL M))).run s = .ok ((nw, jobs), s') →
    ∃ cols : List ℕ, cols.length = (pairsL cols0).length ∧ jobs.length = cols.length ∧
      nw = (cols ++ leftL cols0).map (resL M) ∧
      (∀ cu ∈ cols.zip jobs, ∃ ab ∈ pairsL cols0, (cols.zip (pairsL cols0)).lookup cu.1 = some ab ∧
        evaluate C ((resL M ab.1).plusR (resL M ab.2) 0 (2 * M - 2)) (redTable M) cu.1 CODE_EXP = .ok cu.2) ∧
      s'.used = s.used ++ cols ∧ s'.layers = s.layers ∧ (∀ c ∈ cols, c ∈ C.pool ∧ c ∉ s.used) ∧ cols.Nodup
  | [], s, s', nw, jobs, h => by
    have e : (reduceRound C M (([] : List ℕ).map (resL M))).run s = .ok (([], []), s) := rfl
    rw [e] at h
    cases h
    exact ⟨[], rfl, rfl, rfl, by simp, by simp, rfl, by simp, List.nodup_nil⟩
  | [a], s, s', nw, jobs, h => by
    have e : (reduceRound C M ([a].map (resL M))).run s = .ok (([resL M a], []), s) := rfl
    rw [e] at h
    cases h
    exact ⟨[], rfl, rfl, rfl, by simp, by simp, rfl, by simp, List.nodup_nil⟩
  | a :: b :: rest, s, s', nw, jobs, h => by
    simp only [List.map_cons] at h
    unfold reduceRound at h
    dsimp only at h
    obtain ⟨cols1, s1, h1, h2⟩ := bind_run_ok _ _ _ _ _ h
    obtain ⟨col, hcols1, hpool, hfresh, hs1⟩ := take1_run_ok C s s1 cols1 h1
    subst hcols1
    obtain ⟨us, s2, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
    obtain ⟨hus, hs2⟩ := liftE_run_ok _ _ _ _ h3
    obtain ⟨st, s3, h5, h6⟩ := bind_run_ok _ _ _ _ _ h4
    obtain ⟨hst, hs3u, hs3l⟩ := storedB_run_ok _ _ _ _ _ _ h5
    obtain ⟨r, s4, h7, h8⟩ := bind_run_ok _ _ _ _ _ h6
    obtain ⟨cols, hlen, hjlen, hnw, hjobs, hused, hlay, hfr, hnd⟩ := colsRound_spec C M rest s3 s4 r.1 r.2 h7
    cases h8
    have hs1u : s1.used = s.used ++ [col] := by rw [hs1]
    have hs1l : s1.layers = s.layers := by rw [hs1]
    have hcol_notin : col ∉ cols := by
      intro hc
      apply (hfr col hc).2
      rw [hs3u, hs2, hs1u]
      simp
    refine ⟨col :: cols, by simp [pairsL, hlen], by simp [hjlen], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hst, hnw]
      rfl
    · intro cu hcu
      simp only [List.zip_cons_cons, List.mem_cons] at hcu
      rcases hcu with rfl | hcu
      · refine ⟨(a, b), by simp [pairsL], ?_, hus⟩
        simp [pairsL]
      · obtain ⟨ab, hab, hlk, hev⟩ := hjobs cu hcu
        refine ⟨ab, by simp [pairsL, hab], ?_, hev⟩
        have hne : cu.1 ≠ col := by
          intro he
          apply hcol_notin
          rw [← he]
          exact (List.of_mem_zip hcu).1
        simp only [pairsL, List.zip_cons_cons]
        rw [lookup_zip_cons_ne col cu.1 (a, b) _ hne]
        exact hlk
    · rw [hused, hs3u, hs2, hs1u]
      simp
    · rw [hlay, hs3l, hs2, hs1l]
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨hpool, hfresh⟩
      · have := hfr c hc
        refine ⟨this.1, fun hcu => this.2 ?_⟩
        rw [hs3u, hs2, hs1u]
        exact List.mem_append_left _ hcu
    · exact List.nodup_cons.mpr ⟨hcol_notin, hnd⟩


/-- **the rounds of reductions, in whole numbers**: from residue columns cols0 holding values in 0 .. M - 1 after the layers before
`layer`, the rounds leave residue columns whose values after their last layer are the rounds `roundsZ` of those values -/
theorem rounds_sem (C : Ctx) (hE : EvalSumProp C) (M : ℤ) (hM : 0 < M) (first : ℕ) (val : ℕ → ℤ) (s : BState)
    (hpoolOK : ∀ c ∈ C.pool, TermOK C (c, 1, CODE_EXP)) (hpool0 : ∀ c ∈ C.pool, val c = 0)
    (hname1 : val C.nameCol = 1) (hconst1 : val C.constCol = 1) (hnn : C.nameCol ∉ C.pool) (hcn : C.constCol ∉ C.pool) :
    ∀ (fuel : ℕ) (cols0 : List ℕ) (layer : ℕ) (s0 s1 : BState) (res' : List Lin) (layer' : ℕ),
      (reduceRounds C M (cols0.map (resL M)) layer fuel).run s0 = .ok ((res', layer'), s1) →
      first ≤ layer → cols0.length ≤ fuel + 2 → (∀ L, unitsAt s L = unitsAt s1 L) →
      (∀ L, layer ≤ L → unitsAt s0 L = []) → cols0.Nodup → (∀ c ∈ cols0, c ∈ s0.used) → (∀ c ∈ s0.used, c ∈ C.pool) →
      (∀ c, c ∉ s0.used → runStages C.sig C.anchor s first val (layer - first) c = val c) →
      (∀ c ∈ cols0, 0 ≤ runStages C.sig C.anchor s first val (layer - first) c ∧
        runStages C.sig C.anchor s first val (layer - first) c < M) →
      ∃ colsF : List ℕ, res' = colsF.map (resL M) ∧ colsF.Nodup ∧ (∀ c ∈ colsF, c ∈ s1.used) ∧
        (∀ c ∈ s1.used, c ∈ C.pool) ∧
        colsF.map (runStages C.sig C.anchor s first val (layer' - first)) =
          roundsZ M (cols0.map (runStages C.sig C.anchor s first val (layer - first))) fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro cols0 layer s0 s1 res' layer' h _ _ _ _ hnd hsub hpu _ _
    have e : (reduceRounds C M (cols0.map (resL M)) layer 0).run s0 = .ok ((cols0.map (resL M), layer), s0) := rfl
    rw [e] at h
    cases h
    exact ⟨cols0, rfl, hnd, hsub, hpu, rfl⟩
  | succ fuel ih =>
    intro cols0 layer s0 s1 res' layer' h hfirst hlen hfin hempty hnd hsub hpu hI1 hrange
    simp only [reduceRounds] at h
    by_cases hl2 : (cols0.map (resL M)).length ≤ 2
    · rw [if_pos hl2] at h
      cases h
      refine ⟨cols0, rfl, hnd, hsub, hpu, ?_⟩
      have hl2' : cols0.length ≤ 2 := by simpa using hl2
      simp only [roundsZ, List.length_map]
      rw [if_pos hl2']
    · rw [if_neg hl2] at h
      have hl3 : 2 < cols0.length := by simpa using hl2
      obtain ⟨r, s0a, h1, h2⟩ := bind_run_ok _ _ _ _ _ h
      obtain ⟨last, s0b, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
      obtain ⟨cols, hclen, hjlen, hnw, hjobs, hused, hlay, hfresh, hcnd⟩ := colsRound_spec C M cols0 s0 s0a r.1 r.2 h1
      have h3' := h3
      rw [placeJobs_eq] at h3'
      obtain ⟨Ls, hLlen, hrange', hlast, hunits, hused', hcm'⟩ := placeJobsFrom_spec C r.2 layer layer s0a s0b last h3'
      rw [hnw] at h4
      obtain ⟨hl', hkeep⟩ := reduceRounds_layers C M fuel _ (last + 1) s0b s1 res' layer' h4
      have hcols_pool : ∀ c ∈ cols, c ∈ C.pool := fun c hc => (hfresh c hc).1
      have hcols_fresh : ∀ c ∈ cols, c ∉ s0.used := fun c hc => (hfresh c hc).2
      let v0 := runStages C.sig C.anchor s first val (layer - first)
      let τ : ℕ → ℤ := fun c => ((cols.zip (pairsL cols0)).lookup c).elim 0 (fun ab => (v0 ab.1 + v0 ab.2) % M)
      have hlev := level_sem C.sig C.anchor first C val layer hfirst r.2 cols hjlen.symm s0a s0b s last h3
        (fun L hL => by rw [unitsAt_of_layers s0 s0a hlay L]; exact hempty L hL)
        (fun L hL => by rw [hfin L, hkeep L (by omega)])
        hcnd
        (fun c hc => by rw [hI1 c (hcols_fresh c hc)]; exact hpool0 c (hcols_pool c hc))
        (fun cu hcu => by
          obtain ⟨ab, _, _, hev⟩ := hjobs cu hcu
          exact evaluate_down' C _ _ cu.1 CODE_EXP cu.2 hev)
        τ
        (fun cu hcu v hv => by
          obtain ⟨ab, hab, hlk, hev⟩ := hjobs cu hcu
          obtain ⟨hne, ha0, hb0⟩ := mem_pairsL cols0 ab hnd hab
          have hnotcol : ∀ c, c ∈ cols0 → c ∉ cols := fun c hc hc' => hcols_fresh c hc' (hsub c hc)
          have hva : v ab.1 = v0 ab.1 := hv ab.1 (hnotcol ab.1 ha0)
          have hvb : v ab.2 = v0 ab.2 := hv ab.2 (hnotcol ab.2 hb0)
          have hvn : v C.nameCol = 1 := by
            rw [hv C.nameCol (fun h => hnn (hcols_pool _ h)), hI1 C.nameCol (fun h => hnn (hpu _ h))]
            exact hname1
          have hvc : v C.constCol = 1 := by
            rw [hv C.constCol (fun h => hcn (hcols_pool _ h)), hI1 C.constCol (fun h => hcn (hpu _ h))]
            exact hconst1
          have hτ : τ cu.1 = (v0 ab.1 + v0 ab.2) % M := by
            show ((cols.zip (pairsL cols0)).lookup cu.1).elim 0 (fun ab => (v0 ab.1 + v0 ab.2) % M) = _
            rw [hlk]
            rfl
          rw [hτ, redJob_contrib C hE M hM ab.1 ab.2 cu.1 hne (hpoolOK _ (hpu _ (hsub _ ha0)))
            (hpoolOK _ (hpu _ (hsub _ hb0))) cu.2 hev v hvn hvc (by rw [hva]; exact hrange _ ha0)
            (by rw [hvb]; exact hrange _ hb0), hva, hvb])
      obtain ⟨_, hval⟩ := hlev
      have hcols1 : (cols ++ leftL cols0).Nodup := by
        rw [List.nodup_append]
        refine ⟨hcnd, nodup_leftL cols0 hnd, ?_⟩
        intro a ha b hb hab
        exact hcols_fresh a ha (hab ▸ hsub b (mem_leftL cols0 b hb))
      have hsub1 : ∀ c ∈ cols ++ leftL cols0, c ∈ s0b.used := by
        intro c hc
        rw [hused', hused]
        rcases List.mem_append.mp hc with hc | hc
        · exact List.mem_append_right _ hc
        · exact List.mem_append_left _ (hsub c (mem_leftL cols0 c hc))
      have hpu1 : ∀ c ∈ s0b.used, c ∈ C.pool := by
        intro c hc
        rw [hused', hused] at hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hpu c hc
        · exact hcols_pool c hc
      have hI1' : ∀ c, c ∉ s0b.used → runStages C.sig C.anchor s first val (last + 1 - first) c = val c := by
        intro c hc
        rw [hused', hused] at hc
        have hc1 : c ∉ s0.used := fun h => hc (List.mem_append_left _ h)
        have hc2 : c ∉ cols := fun h => hc (List.mem_append_right _ h)
        rw [hval c, if_neg hc2]
        exact hI1 c hc1
      have hrange1 : ∀ c ∈ cols ++ leftL cols0, 0 ≤ runStages C.sig C.anchor s first val (last + 1 - first) c ∧
          runStages C.sig C.anchor s first val (last + 1 - first) c < M := by
        intro c hc
        rw [hval c]
        by_cases hc2 : c ∈ cols
        · rw [if_pos hc2]
          show 0 ≤ ((cols.zip (pairsL cols0)).lookup c).elim 0 (fun ab => (v0 ab.1 + v0 ab.2) % M) ∧
            ((cols.zip (pairsL cols0)).lookup c).elim 0 (fun ab => (v0 ab.1 + v0 ab.2) % M) < M
          cases (cols.zip (pairsL cols0)).lookup c with
          | none => exact ⟨le_refl 0, hM⟩
          | some ab => exact ⟨Int.emod_nonneg _ (ne_of_gt hM), Int.emod_lt_of_pos _ hM⟩
        · rw [if_neg hc2]
          rcases List.mem_append.mp hc with hc' | hc'
          · exact absurd hc' hc2
          · exact hrange c (mem_leftL cols0 c hc')
      have hempty1 : ∀ L, last + 1 ≤ L → unitsAt s0b L = [] := by
        intro L hL
        rw [hunits L, filter_above_nil Ls r.2 layer last L (by omega) hrange', List.append_nil,
          unitsAt_of_layers s0 s0a hlay L]
        exact hempty L (by omega)
      have hlen1 : (cols ++ leftL cols0).length ≤ fuel + 2 := by
        have := pairsL_leftL_length cols0
        rw [List.length_append, hclen]
        omega
      obtain ⟨colsF, hres, hndF, hsubF, hpuF, hvals⟩ := ih (cols ++ leftL cols0) (last + 1) s0b s1 res' layer' h4
        (by omega) hlen1 hfin hempty1 hcols1 hsub1 hpu1 hI1' hrange1
      refine ⟨colsF, hres, hndF, hsubF, hpuF, ?_⟩
      have hround : (cols ++ leftL cols0).map (runStages C.sig C.anchor s first val (last + 1 - first)) =
          pairRed M (cols0.map v0) := by
        rw [List.map_append, pairRed_eq, pairsL_map, leftL_map, List.map_map]
        congr 1
        · rw [List.map_congr_left (fun c hc => by rw [hval c, if_pos hc])]
          have hm := map_lookup_zip (fun ab => (v0 ab.1 + v0 ab.2) % M) cols (pairsL cols0) hcnd hclen
          exact hm
        · apply List.map_congr_left
          intro c hc
          have hc2 : c ∉ cols := fun h => hcols_fresh c h (hsub c (mem_leftL cols0 c hc))
          rw [hval c, if_neg hc2]
      rw [hvals, hround]
      show roundsZ M (pairRed M (cols0.map v0)) fuel = roundsZ M (cols0.map v0) (fuel + 1)
      simp only [roundsZ, List.length_map]
      rw [if_neg (by omega)]


/-! ## The groups -/

/-- the value of a form depends only on the columns of its terms -/
theorem eval_congr (L : Lin) (v w : ℕ → ℤ) (h : ∀ e ∈ L.terms, v e.1 = w e.1) : L.eval v = L.eval w := by
  rw [eval_eq, eval_eq]
  congr 1
  unfold evalTerms
  congr 1
  apply List.map_congr_left
  intro e he
  rw [h e he]

theorem sound_congr (L : Lin) (v w : ℕ → ℤ) (h : ∀ e ∈ L.terms, v e.1 = w e.1) (hs : Sound L w) : Sound L v := by
  have he := eval_congr L v w h
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  exact ⟨fun vs hv => he ▸ h1 vs hv, fun a ha => he ▸ h2 a ha, fun b hb => he ▸ h3 b hb, h4, h5⟩

theorem groupPlacesFrom_flatten : ∀ (l cur : List Lin) (cr : ℤ), (groupPlacesFrom l cur cr).flatten = cur ++ l
  | [], cur, cr => by simp [groupPlacesFrom]
  | fp :: rest, cur, cr => by
    unfold groupPlacesFrom
    split
    · rw [List.flatten_cons, groupPlacesFrom_flatten rest [fp] _]
      simp
    · rw [groupPlacesFrom_flatten rest (cur ++ [fp]) _]
      simp

theorem groupPlaces_flatten (fps : List Lin) : (groupPlaces fps).flatten = fps := by
  unfold groupPlaces
  rw [groupPlacesFrom_flatten]
  simp

theorem groupPlacesFrom_ne_nil : ∀ (l cur : List Lin) (cr : ℤ), groupPlacesFrom l cur cr ≠ []
  | [], cur, cr => by simp [groupPlacesFrom]
  | fp :: rest, cur, cr => by
    unfold groupPlacesFrom
    split
    · simp
    · exact groupPlacesFrom_ne_nil rest _ _

theorem grpTable_length (M : ℤ) (g : List Lin) :
    (grpTable M g).length = ((grpTot g).hi.getD 0 - (grpTot g).lo.getD 0 + 1).toNat := by
  unfold grpTable
  rw [List.length_map, List.length_range]

theorem grpTable_eval (M : ℤ) (g : List Lin) (x : ℤ) (hx0 : 0 ≤ x)
    (hx : x < (grpTot g).hi.getD 0 - (grpTot g).lo.getD 0 + 1) (v : ℕ → ℤ) :
    ((grpTable M g).getD x.toNat default).eval v = (x + (grpTot g).lo.getD 0) % M := by
  unfold grpTable
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  show (Lin.ofConst ((((x.toNat : ℕ) : ℤ) + (grpTot g).lo.getD 0) % M)).eval v = _
  rw [Lin.eval_ofConst, Int.toNat_of_nonneg hx0]

/-- **a group's job** writes the sum of its forms' values modulo M -/
theorem grpJob_contrib (C : Ctx) (hE : EvalSumProp C) (M : ℤ) (g : List Lin) (col : ℕ) (us : List SUnit)
    (hus : evaluate C (grpZ g) (grpTable M g) col CODE_EXP = .ok us) (v : ℕ → ℤ)
    (hn : v C.nameCol = 1) (hc : v C.constCol = 1)
    (hterms : ∀ f ∈ g, ∀ e ∈ f.terms, TermOK C e) (hsound : ∀ f ∈ g, Sound f v) :
    (us.map fun u => SUnit.contrib C.sig C.anchor u v col).sum =
      ((((g.map fun f => f.eval v).sum) % M : ℤ) : ℚ) * pow2 CODE_EXP := by
  have hwf := foldl_plus_eval v g Lin.zero0 wf_zero0
  have htot : (grpTot g).eval v = (g.map fun f => f.eval v).sum := by
    show (g.foldl Lin.plus Lin.zero0).eval v = _
    rw [hwf.1, eval_zero0, zero_add]
  have hS : Sound (grpTot g) v := foldl_plus_sound v g Lin.zero0 wf_zero0 (zero0_sound v) hsound
  obtain ⟨glo, hglo⟩ := Option.isSome_iff_exists.mp hS.2.2.2.1
  obtain ⟨ghi, hghi⟩ := Option.isSome_iff_exists.mp hS.2.2.2.2
  have h1 : glo ≤ (grpTot g).eval v := hS.2.1 glo hglo
  have h2 : (grpTot g).eval v ≤ ghi := hS.2.2.1 ghi hghi
  have hcst : Sound (Lin.make (-glo) [] (some (-glo)) (some (-glo)) none) v := by
    apply make_sound
    · intro l hl; cases hl
    · intro _ _; exact ⟨-glo, rfl, by simp [evalTerms]⟩
    · intro _ _; exact ⟨-glo, rfl, by simp [evalTerms]⟩
  have hz : grpZ g = (grpTot g).plus (Lin.make (-glo) [] (some (-glo)) (some (-glo)) none) := by
    unfold grpZ
    rw [hglo]
    rfl
  have hzeval : (grpZ g).eval v = (grpTot g).eval v - glo := by
    rw [hz, Lin.eval_plus (grpTot g) _ hwf.2, Lin.eval_make, evalTerms_nil]
    ring
  have hzS : Sound (grpZ g) v := by
    rw [hz]
    exact plus_sound (grpTot g) _ v hwf.2 hS hcst
  obtain ⟨zh, hzh⟩ := Option.isSome_iff_exists.mp hzS.2.2.2.2
  have hzle : (grpZ g).eval v ≤ zh := hzS.2.2.1 zh hzh
  have hlen : ((grpTable M g).length : ℤ) = ghi - glo + 1 := by
    rw [grpTable_length, hglo, hghi]
    simp only [Option.getD_some]
    omega
  have hterms' : ∀ L ∈ grpZ g :: grpTable M g, ∀ e ∈ L.terms,
      e.2.2 = CODE_EXP ∧ e.1 ≠ C.anchor ∧ e.1 ≠ C.nameCol ∧ e.1 ≠ C.constCol := by
    intro L hL e he
    rcases List.mem_cons.mp hL with hL | hL
    · rw [hL, hz] at he
      obtain ⟨e', he', h1', h2'⟩ := terms_plus_from _ _ e he
      rcases List.mem_append.mp he' with he'' | he''
      · have hok : TermOK C e' := termOK_foldl C g Lin.zero0 (by rw [terms_zero0]; simp) hterms e' he''
        obtain ⟨a1, a2, a3, a4⟩ := hok
        exact ⟨h2' ▸ a1, h1' ▸ a2, h1' ▸ a3, h1' ▸ a4⟩
      · rw [(make_const_terms _ _ _ _ _).2] at he''
        simp at he''
    · unfold grpTable at hL
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hL
      rw [terms_ofConst] at he
      cases he
  have hz3 : 0 ≤ (grpZ g).eval v ∧ (grpZ g).eval v < (grpTable M g).length ∧
      (grpZ g).eval v ≤ (grpZ g).hi.getD (((grpTable M g).length : ℤ) - 1) := by
    rw [hzeval, hzh, Option.getD_some, hlen]
    refine ⟨by omega, by omega, ?_⟩
    rw [← hzeval]
    exact hzle
  have hwf' : ∀ L ∈ grpZ g :: grpTable M g, L.WF := by
    intro L hL
    rcases List.mem_cons.mp hL with hL | hL
    · rw [hL, hz]
      exact Lin.wf_plus _ _ hwf.2
    · unfold grpTable at hL
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hL
      exact wf_ofConst _
  rw [hE (grpZ g) (grpTable M g) col us hus v hn hc hterms' hz3 hwf']
  have hx0 : 0 ≤ (grpZ g).eval v := hz3.1
  have hx1 : (grpZ g).eval v < (grpTot g).hi.getD 0 - (grpTot g).lo.getD 0 + 1 := by
    rw [hzeval, hglo, hghi]
    simp only [Option.getD_some]
    omega
  rw [grpTable_eval M g _ hx0 hx1 v, hzeval, hglo]
  simp only [Option.getD_some, sub_add_cancel]
  rw [htot]

/-- **what `groupResidues` builds**, in the form the period path uses -/
theorem grpRes_spec (C : Ctx) (M : ℤ) : ∀ (gs : List (List Lin)) (s s' : BState) (res : List Lin)
    (jobs : List (List SUnit)), (groupResidues C M gs).run s = .ok ((res, jobs), s') →
    ∃ cols : List ℕ, cols.length = gs.length ∧ jobs.length = cols.length ∧ res = cols.map (resL M) ∧
      (∀ cu ∈ cols.zip jobs, ∃ g ∈ gs, (cols.zip gs).lookup cu.1 = some g ∧
        evaluate C (grpZ g) (grpTable M g) cu.1 CODE_EXP = .ok cu.2) ∧
      s'.used = s.used ++ cols ∧ s'.layers = s.layers ∧ (∀ c ∈ cols, c ∈ C.pool ∧ c ∉ s.used) ∧ cols.Nodup
  | [], s, s', res, jobs, h => by
    have e : (groupResidues C M []).run s = .ok (([], []), s) := rfl
    rw [e] at h
    cases h
    exact ⟨[], rfl, rfl, rfl, by simp, by simp, rfl, by simp, List.nodup_nil⟩
  | g :: gs, s, s', res, jobs, h => by
    unfold groupResidues at h
    dsimp only at h
    obtain ⟨cols1, s1, h1, h2⟩ := bind_run_ok _ _ _ _ _ h
    obtain ⟨col, hcols1, hpool, hfresh, hs1⟩ := take1_run_ok C s s1 cols1 h1
    subst hcols1
    obtain ⟨us, s2, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
    obtain ⟨hus, hs2⟩ := liftE_run_ok _ _ _ _ h3
    obtain ⟨st, s3, h5, h6⟩ := bind_run_ok _ _ _ _ _ h4
    obtain ⟨hst, hs3u, hs3l⟩ := storedB_run_ok _ _ _ _ _ _ h5
    obtain ⟨r, s4, h7, h8⟩ := bind_run_ok _ _ _ _ _ h6
    obtain ⟨cols, hlen, hjlen, hres, hjobs, hused, hlay, hfr, hnd⟩ := grpRes_spec C M gs s3 s4 r.1 r.2 h7
    cases h8
    have hs1u : s1.used = s.used ++ [col] := by rw [hs1]
    have hs1l : s1.layers = s.layers := by rw [hs1]
    have hcol_notin : col ∉ cols := by
      intro hc
      apply (hfr col hc).2
      rw [hs3u, hs2, hs1u]
      simp
    refine ⟨col :: cols, by simp [hlen], by simp [hjlen], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hst, hres]
      rfl
    · intro cu hcu
      simp only [List.zip_cons_cons, List.mem_cons] at hcu
      rcases hcu with rfl | hcu
      · exact ⟨g, by simp, by simp, hus⟩
      · obtain ⟨g', hg', hlk, hev⟩ := hjobs cu hcu
        refine ⟨g', by simp [hg'], ?_, hev⟩
        have hne : cu.1 ≠ col := by
          intro he
          apply hcol_notin
          rw [← he]
          exact (List.of_mem_zip hcu).1
        simp only [List.zip_cons_cons]
        rw [lookup_zip_cons_ne col cu.1 g _ hne]
        exact hlk
    · rw [hused, hs3u, hs2, hs1u]
      simp
    · rw [hlay, hs3l, hs2, hs1l]
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨hpool, hfresh⟩
      · have := hfr c hc
        refine ⟨this.1, fun hcu => this.2 ?_⟩
        rw [hs3u, hs2, hs1u]
        exact List.mem_append_left _ hcu
    · exact List.nodup_cons.mpr ⟨hcol_notin, hnd⟩

/-! ## Sums modulo M -/

theorem sum_emod_emod (M : ℤ) : ∀ l : List ℤ, (l.map (· % M)).sum % M = l.sum % M
  | [] => rfl
  | a :: l => by
    have ih : (l.map (· % M)).sum ≡ l.sum [ZMOD M] := sum_emod_emod M l
    simp only [List.map_cons, List.sum_cons]
    exact Int.ModEq.add (Int.mod_modEq a M) ih

theorem groups_sum_emod' (M : ℤ) : ∀ gs : List (List ℤ), (gs.map fun g => g.sum % M).sum % M = gs.flatten.sum % M
  | [] => rfl
  | g :: gs => by
    have ih : (gs.map fun g => g.sum % M).sum ≡ gs.flatten.sum [ZMOD M] := groups_sum_emod' M gs
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.sum_append]
    exact Int.ModEq.add (Int.mod_modEq _ M) ih

/-- the images of a successful `mapM` in `Except` -/
theorem mapM_ok_map {ε α β γ : Type} (f : α → Except ε β) (g : α → γ) (g' : β → γ) :
    ∀ (l : List α) (l' : List β), l.mapM f = .ok l' → (∀ x ∈ l, ∀ y, f x = .ok y → g' y = g x) → l'.map g' = l.map g
  | [], l', h, _ => by
    rw [List.mapM_nil] at h
    cases h
    rfl
  | x :: xs, l', h, hg => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h2⟩ := except_bind_ok _ _ _ h
    obtain ⟨bs, hbs, h3⟩ := except_bind_ok _ _ _ h2
    cases h3
    simp only [List.map_cons]
    rw [hg x (by simp) b hb, mapM_ok_map f g g' xs bs hbs (fun y hy => hg y (List.mem_cons.mpr (Or.inr hy)))]


/-! ## The value the writer reads -/

theorem getD_map_range {β : Type} (n : ℕ) (f : ℕ → Option β) (x : ℕ) (hx : x < n) :
    ((List.range n).map f).getD x none = f x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx]
  rfl

theorem period_labels_getD (P : ProgB) (lo hi M : ℤ) (n : ℕ) (x : ℤ) (hx0 : 0 ≤ x) (hx : x < n) :
    ((List.range n).map fun (y : ℕ) => (repOf lo hi M ((y : ℤ) % M)).bind fun s => P.lookup [s]).getD x.toNat none =
      (repOf lo hi M (x % M)).bind fun s => P.lookup [s] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  show (repOf lo hi M (((x.toNat : ℕ) : ℤ) % M)).bind (fun s => P.lookup [s]) = _
  rw [Int.toNat_of_nonneg hx0]

theorem plusR_resL2 (M : ℤ) (c1 c2 : ℕ) (h : c1 ≠ c2) (lo hi : ℤ) :
    ((resL M c1).plusR (resL M c2) lo hi).terms = [(c1, 1, CODE_EXP), (c2, 1, CODE_EXP)] ∧
    ((resL M c1).plusR (resL M c2) lo hi).hi = some hi := by
  have hm : Lin.mergeTerms [(c1, 1, CODE_EXP)] [(c2, 1, CODE_EXP)] = [(c1, 1, CODE_EXP), (c2, 1, CODE_EXP)] := by
    have hb : ([(c1, (1 : ℤ), CODE_EXP)].any (·.1 == c2)) = false := by simp [h]
    unfold Lin.mergeTerms
    simp only [List.foldl_cons, List.foldl_nil, hb, Bool.false_eq_true, if_false]
    rfl
  unfold resL Lin.plusR
  rw [terms_stored, terms_stored, hm]
  exact ⟨rfl, rfl⟩

theorem resL_hi (M : ℤ) (c : ℕ) : (resL M c).hi = some (M - 1) := rfl

/-- **(Template B, the period path) the stages that `periodUnits` builds are right in whole numbers.**  For a program whose lookup
has the period M on lo .. hi, at a mark where place q holds the class c q (the reading's codes: column 1 for c q, 0 for every
other class of the place) and the sum s of the classes' values lies in lo .. hi: after the stages, the value that the writer reads
lies in the range of its labels, and its label is the lookup at s (none included: then the writer writes nothing).  M3a, the
evaluation of one table (VC.Lemmas `evaluate_sum`), is a hypothesis. -/
theorem period_right (C : Ctx) (hE : EvalSumProp C) (P : ProgB) (codes : ℕ → Codes) (first : ℕ) (lo hi : ℤ) (M : ℕ)
    (z : Lin) (labels : List (Option String)) (layer : ℕ) (s : BState)
    (hrun : (periodUnits C P codes first lo hi M).run BState.empty = .ok ((z, labels, layer), s))
    (hM : 1 ≤ M) (hper : ∀ x, lo + (M : ℤ) ≤ x → x ≤ hi → P.lookup [x] = P.lookup [x - M])
    (c : ℕ → String) (hc : ∀ q, 1 ≤ q → q ≤ P.W → c q ∈ P.cls q)
    (hnd : ∀ q, 1 ≤ q → q ≤ P.W → (P.cls q).Nodup) (val : ℕ → ℤ)
    (hval : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, ∀ col, (codes q).cols.lookup nm = some col →
      val col = if nm = c q then 1 else 0)
    (hcodes : ∀ q, 1 ≤ q → q ≤ P.W → (codes q).exp = CODE_EXP ∧
      ∀ e ∈ (codes q).cols, e.2 ≠ C.anchor ∧ e.2 ≠ C.nameCol ∧ e.2 ≠ C.constCol ∧ e.2 ∉ C.pool)
    (hpoolOK : ∀ c ∈ C.pool, TermOK C (c, 1, CODE_EXP)) (hpool0 : ∀ c ∈ C.pool, val c = 0)
    (hname1 : val C.nameCol = 1) (hconst1 : val C.constCol = 1) (hnn : C.nameCol ∉ C.pool) (hcn : C.constCol ∉ C.pool)
    (hs : lo ≤ ((List.range P.W).map fun q => (P.val (q + 1) (c (q + 1))).getD 0 0).sum ∧
      ((List.range P.W).map fun q => (P.val (q + 1) (c (q + 1))).getD 0 0).sum ≤ hi) :
    0 ≤ z.eval (runStages C.sig C.anchor s first val (layer - first)) ∧
    z.eval (runStages C.sig C.anchor s first val (layer - first)) < labels.length ∧
    z.eval (runStages C.sig C.anchor s first val (layer - first)) ≤ z.hi.getD ((labels.length : ℤ) - 1) ∧
    labels.getD (z.eval (runStages C.sig C.anchor s first val (layer - first))).toNat none =
      P.lookup [((List.range P.W).map fun q => (P.val (q + 1) (c (q + 1))).getD 0 0).sum] ∧
    (∀ e ∈ z.terms, TermOK C e) := by
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  -- the steps of periodUnits
  unfold periodUnits at hrun
  dsimp only at hrun
  obtain ⟨fps, sA0, h1, h2⟩ := bind_run_ok _ _ _ _ _ hrun
  obtain ⟨hfps, hsA0⟩ := liftE_run_ok _ _ _ _ h1
  obtain ⟨gr, sA, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
  obtain ⟨cols0, hlen0, hjlen0, hres0, hjobs0, hused0, hlay0, hfresh0, hnd0⟩ :=
    grpRes_spec C M (groupPlaces fps) sA0 sA gr.1 gr.2 h3
  obtain ⟨last, sB, h5, h6⟩ := bind_run_ok _ _ _ _ _ h4
  obtain ⟨rr, s', h7, h8⟩ := bind_run_ok _ _ _ _ _ h6
  obtain ⟨resF, layerF⟩ := rr
  cases h8
  -- the place forms
  have hpf : ∀ f ∈ fps, ∃ q, 1 ≤ q ∧ q ≤ P.W ∧
      placeForms (codes q) (P.cls q) (fun nm => (P.val q nm).getD 0 0 % M) = .ok f := by
    intro f hf
    obtain ⟨q, hq, hpq⟩ := mapM_ok_mem _ _ _ hfps f hf
    rw [List.mem_range] at hq
    exact ⟨q + 1, by omega, by omega, hpq⟩
  have hf_terms : ∀ f ∈ fps, ∀ e ∈ f.terms, TermOK C e ∧ e.1 ∉ C.pool := by
    intro f hf e he
    obtain ⟨q, hq1, hq2, hpq⟩ := hpf f hf
    obtain ⟨hexp, hcol⟩ := placeForms_terms _ _ _ f hpq e he
    obtain ⟨hcx, hcc⟩ := hcodes q hq1 hq2
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hcol
    obtain ⟨a1, a2, a3, a4⟩ := hcc p hp
    rw [hpe] at a1 a2 a3 a4
    exact ⟨⟨hexp.trans hcx, a1, a2, a3⟩, a4⟩
  have hf_sound : ∀ f ∈ fps, Sound f val := by
    intro f hf
    obtain ⟨q, hq1, hq2, hpq⟩ := hpf f hf
    exact placeForms_sound' _ _ _ f hpq (hnd q hq1 hq2) (c q) (hc q hq1 hq2) val (hval q hq1 hq2)
  have hfps_eval : fps.map (fun f => f.eval val) =
      (List.range P.W).map (fun q => (P.val (q + 1) (c (q + 1))).getD 0 0 % M) := by
    apply mapM_ok_map _ _ _ _ _ hfps
    intro q hq f hqf
    rw [List.mem_range] at hq
    exact placeForms_eval _ _ _ f hqf (hnd (q + 1) (by omega) (by omega)) (c (q + 1)) (hc (q + 1) (by omega) (by omega))
      val (hval (q + 1) (by omega) (by omega))
  -- the group level
  have hsA_layers : ∀ L, unitsAt sA L = [] := by
    intro L
    rw [unitsAt_of_layers sA0 sA hlay0 L, hsA0]
    rfl
  obtain ⟨hfl, hkeepF⟩ := reduceRounds_layers C M _ _ (last + 1) sB s resF layerF h7
  let gs := groupPlaces fps
  let τ0 : ℕ → ℤ := fun col => ((cols0.zip gs).lookup col).elim 0 (fun g => ((g.map fun f => f.eval val).sum) % (M : ℤ))
  have hlev := level_sem C.sig C.anchor first C val first (le_refl _) gr.2 cols0 hjlen0.symm sA sB s last h5
    (fun L _ => hsA_layers L)
    (fun L hL => hkeepF L (by omega))
    hnd0
    (fun col hcol => by
      rw [Nat.sub_self]
      exact hpool0 col (hfresh0 col hcol).1)
    (fun cu hcu => by
      obtain ⟨g, _, _, hev⟩ := hjobs0 cu hcu
      exact evaluate_down' C _ _ cu.1 CODE_EXP cu.2 hev)
    τ0
    (fun cu hcu v hv => by
      obtain ⟨g, hg, hlk, hev⟩ := hjobs0 cu hcu
      have hgf : ∀ f ∈ g, f ∈ fps := fun f hf => by
        rw [← groupPlaces_flatten fps]
        exact List.mem_flatten.mpr ⟨g, hg, hf⟩
      have hvv : ∀ col, col ∉ cols0 → v col = val col := by
        intro col hcol
        rw [hv col hcol, Nat.sub_self]
        rfl
      have hvf : ∀ f ∈ g, ∀ e ∈ f.terms, v e.1 = val e.1 := fun f hf e he =>
        hvv e.1 (fun h0 => (hf_terms f (hgf f hf) e he).2 (hfresh0 _ h0).1)
      have hvn : v C.nameCol = 1 := by rw [hvv _ (fun h0 => hnn (hfresh0 _ h0).1)]; exact hname1
      have hvc : v C.constCol = 1 := by rw [hvv _ (fun h0 => hcn (hfresh0 _ h0).1)]; exact hconst1
      rw [grpJob_contrib C hE M g cu.1 cu.2 hev v hvn hvc (fun f hf e he => (hf_terms f (hgf f hf) e he).1)
        (fun f hf => sound_congr f v val (hvf f hf) (hf_sound f (hgf f hf)))]
      have hτ : τ0 cu.1 = ((g.map fun f => f.eval val).sum) % (M : ℤ) := by
        show ((cols0.zip gs).lookup cu.1).elim 0 (fun g => ((g.map fun f => f.eval val).sum) % (M : ℤ)) = _
        rw [hlk]
        rfl
      have hmap : (g.map fun f => f.eval v) = (g.map fun f => f.eval val) :=
        List.map_congr_left (fun f hf => eval_congr f v val (hvf f hf))
      rw [hτ, hmap])
  obtain ⟨hfirst_last, hv1⟩ := hlev
  -- the rounds
  have hres0' : gr.1 = cols0.map (resL M) := hres0
  rw [hres0'] at h7
  have h5' := h5
  rw [placeJobs_eq] at h5'
  obtain ⟨Ls, _, hrange, _, hunits, husedB, _⟩ := placeJobsFrom_spec C gr.2 first first sA sB last h5'
  have hsBused : sB.used = cols0 := by rw [husedB, hused0, hsA0]; rfl
  obtain ⟨colsF, hresF, hndF, hsubF, hpuF, hvalsF⟩ := rounds_sem C hE M hMz first val s hpoolOK hpool0 hname1 hconst1 hnn hcn
    ((cols0.map (resL M)).length + 1) cols0 (last + 1) sB s resF layerF h7 (by omega) (by rw [List.length_map]; omega)
    (fun _ => rfl)
    (fun L hL => by
      rw [hunits L, hsA_layers L, filter_above_nil Ls gr.2 first last L (by omega) hrange]
      rfl)
    hnd0
    (fun col hcol => by rw [hsBused]; exact hcol)
    (fun col hcol => by rw [hsBused] at hcol; exact (hfresh0 col hcol).1)
    (fun col hcol => by
      rw [hsBused] at hcol
      rw [hv1 col, if_neg hcol, Nat.sub_self]
      rfl)
    (fun col hcol => by
      rw [hv1 col, if_pos hcol]
      show 0 ≤ ((cols0.zip gs).lookup col).elim 0 (fun g => ((g.map fun f => f.eval val).sum) % (M : ℤ)) ∧
        ((cols0.zip gs).lookup col).elim 0 (fun g => ((g.map fun f => f.eval val).sum) % (M : ℤ)) < (M : ℤ)
      cases (cols0.zip gs).lookup col with
      | none => exact ⟨le_refl 0, hMz⟩
      | some g => exact ⟨Int.emod_nonneg _ (ne_of_gt hMz), Int.emod_lt_of_pos _ hMz⟩)
  -- the residues of the groups, and their sum modulo M
  set vF := runStages C.sig C.anchor s first val (layerF - first) with hvF
  set v1 := runStages C.sig C.anchor s first val (last + 1 - first) with hv1def
  have hρ : cols0.map v1 = gs.map (fun g => ((g.map fun f => f.eval val).sum) % (M : ℤ)) := by
    rw [List.map_congr_left (fun col hcol => by rw [hv1 col, if_pos hcol])]
    exact map_lookup_zip (fun g => ((g.map fun f => f.eval val).sum) % (M : ℤ)) cols0 gs hnd0 hlen0
  set sum0 := ((List.range P.W).map fun q => (P.val (q + 1) (c (q + 1))).getD 0 0).sum with hsum0
  have hρsum : (cols0.map v1).sum % (M : ℤ) = sum0 % M := by
    rw [hρ]
    have e1 : (gs.map fun g => ((g.map fun f => f.eval val).sum) % (M : ℤ)) =
        ((gs.map fun g => g.map fun f => f.eval val).map fun g => g.sum % (M : ℤ)) := by
      rw [List.map_map]
      rfl
    rw [e1, groups_sum_emod', ← List.map_flatten, groupPlaces_flatten, hfps_eval]
    have h' := sum_emod_emod (M : ℤ) ((List.range P.W).map fun q => (P.val (q + 1) (c (q + 1))).getD 0 0)
    rw [List.map_map] at h'
    exact h'
  have hρne : cols0.map v1 ≠ [] := by
    rw [hρ]
    intro h0
    exact groupPlacesFrom_ne_nil fps [] 0 (List.map_eq_nil_iff.mp h0)
  have hρrange : ∀ x ∈ cols0.map v1, 0 ≤ x ∧ x < M := by
    rw [hρ]
    intro x hx
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨Int.emod_nonneg _ (ne_of_gt hMz), Int.emod_lt_of_pos _ hMz⟩
  set R := roundsZ M (cols0.map v1) ((cols0.map (resL M)).length + 1) with hR
  have hRsum : R.sum % (M : ℤ) = sum0 % M := by rw [hR, roundsZ_sum_emod, hρsum]
  have hRrange : ∀ x ∈ R, 0 ≤ x ∧ x < (M : ℤ) := roundsZ_range M hMz ((cols0.map (resL M)).length + 1) _ hρrange
  have hRlen : R.length ≤ 2 := roundsZ_length M ((cols0.map (resL M)).length + 1) (cols0.map v1)
    (by simp only [List.length_map]; omega)
  have hRne : R ≠ [] := roundsZ_ne_nil M _ _ hρne
  have hFR : colsF.map vF = R := hvalsF
  have hlenF : colsF.length = R.length := by rw [← hFR, List.length_map]
  rw [hresF]
  -- one or two residues
  have hlen12 : colsF.length = 1 ∨ colsF.length = 2 := by
    have h0 : R.length ≠ 0 := fun h => hRne (List.length_eq_zero_iff.mp h)
    omega
  rcases hlen12 with hl1 | hl2
  · -- one residue: the writer reads it directly
    obtain ⟨c1, rfl⟩ : ∃ c1, colsF = [c1] := by
      cases colsF with
      | nil => simp at hl1
      | cons c1 t =>
        cases t with
        | nil => exact ⟨c1, rfl⟩
        | cons _ _ => simp at hl1
    have hpick : (if ([c1].map (resL (M : ℤ))).length = 2 then
        ((([c1].map (resL (M : ℤ))).getD 0 default).plusR (([c1].map (resL (M : ℤ))).getD 1 default) 0 (2 * (M : ℤ) - 2),
          2 * M - 1)
        else (([c1].map (resL (M : ℤ))).getD 0 default, M)) = (resL M c1, M) := rfl
    rw [hpick]
    dsimp only
    have hR1 : R = [vF c1] := by rw [← hFR]; rfl
    have hx : (resL (M : ℤ) c1).eval vF = R.sum := by
      rw [hR1]
      unfold resL
      rw [Lin.eval_stored]
      simp
    have hxr := hRrange (vF c1) (by rw [hR1]; simp)
    rw [List.length_map, List.length_range]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hx, hR1]; simpa using hxr.1
    · rw [hx, hR1]; simpa using hxr.2
    · rw [hx, resL_hi, Option.getD_some, hR1]; simpa using hxr.2
    · have hx0 : 0 ≤ (resL (M : ℤ) c1).eval vF := by rw [hx, hR1]; simpa using hxr.1
      have hxM : (resL (M : ℤ) c1).eval vF < ((M : ℕ) : ℤ) := by rw [hx, hR1]; simpa using hxr.2
      rw [period_labels_getD P lo hi M M _ hx0 hxM]
      exact period_label (fun s => P.lookup [s]) lo hi M hMz hper sum0 hs _ (by rw [hx]; exact hRsum)
    · intro e he
      unfold resL at he
      rw [terms_stored] at he
      simp only [List.mem_singleton] at he
      subst he
      exact hpoolOK c1 (hpuF c1 (hsubF c1 (by simp)))
  · -- two residues: the writer reads their sum
    obtain ⟨c1, c2, rfl⟩ : ∃ c1 c2, colsF = [c1, c2] := by
      cases colsF with
      | nil => simp at hl2
      | cons c1 t =>
        cases t with
        | nil => simp at hl2
        | cons c2 t' =>
          cases t' with
          | nil => exact ⟨c1, c2, rfl⟩
          | cons _ _ => simp at hl2
    have hpick : (if ([c1, c2].map (resL (M : ℤ))).length = 2 then
        ((([c1, c2].map (resL (M : ℤ))).getD 0 default).plusR (([c1, c2].map (resL (M : ℤ))).getD 1 default) 0
          (2 * (M : ℤ) - 2), 2 * M - 1)
        else (([c1, c2].map (resL (M : ℤ))).getD 0 default, M)) =
        ((resL M c1).plusR (resL M c2) 0 (2 * (M : ℤ) - 2), 2 * M - 1) := rfl
    rw [hpick]
    dsimp only
    have hne : c1 ≠ c2 := by
      intro h12
      rw [h12] at hndF
      simp at hndF
    obtain ⟨hzt, hzh⟩ := plusR_resL2 M c1 c2 hne 0 (2 * (M : ℤ) - 2)
    have hR2 : R = [vF c1, vF c2] := by rw [← hFR]; rfl
    have hx : ((resL (M : ℤ) c1).plusR (resL M c2) 0 (2 * (M : ℤ) - 2)).eval vF = R.sum := by
      rw [hR2, eval_plusR (resL (M : ℤ) c1) _ _ _ _ (Lin.wf_stored _ _ _ _)]
      unfold resL
      rw [Lin.eval_stored, Lin.eval_stored]
      simp
    have hx1 := hRrange (vF c1) (by rw [hR2]; simp)
    have hx2 := hRrange (vF c2) (by rw [hR2]; simp)
    have hsum2 : R.sum = vF c1 + vF c2 := by rw [hR2]; simp
    have hlab : ((2 * M - 1 : ℕ) : ℤ) = 2 * (M : ℤ) - 1 := by omega
    rw [List.length_map, List.length_range]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hx, hsum2]; omega
    · rw [hx, hsum2, hlab]; omega
    · rw [hx, hzh, Option.getD_some, hsum2]; omega
    · have hx0 : 0 ≤ ((resL (M : ℤ) c1).plusR (resL M c2) 0 (2 * (M : ℤ) - 2)).eval vF := by rw [hx, hsum2]; omega
      have hxM : ((resL (M : ℤ) c1).plusR (resL M c2) 0 (2 * (M : ℤ) - 2)).eval vF < ((2 * M - 1 : ℕ) : ℤ) := by
        rw [hx, hsum2, hlab]; omega
      rw [period_labels_getD P lo hi M (2 * M - 1) _ hx0 hxM]
      exact period_label (fun s => P.lookup [s]) lo hi M hMz hper sum0 hs _ (by rw [hx]; exact hRsum)
    · intro e he
      rw [hzt] at he
      have hpu' : ∀ c ∈ [c1, c2], TermOK C (c, 1, CODE_EXP) := fun c hc => hpoolOK c (hpuF c (hsubF c hc))
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · exact hpu' c1 (by simp)
      · exact hpu' c2 (by simp)

end VC.TB
