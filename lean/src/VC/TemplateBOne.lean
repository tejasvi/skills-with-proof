/-
VC.TemplateBOne: Template B with one sum (m = 1) in the form of the interface VC.TemplateBJobs: the jobs of the build at a mark
with the values they write (`TBJobs`), for the narrow path (no jobs) and the period path (the group jobs and the round jobs of
`periodUnits`), and `TBProducer` for every program with one sum (`tbProducer_one`).
-/
import VC.TemplateBJobs

namespace VC.TB

open VC

/-! ## The record of the largest values -/

/-- `setMax` on the list of records -/
def setMaxL (cm : List (ℕ × ℕ)) (col v : ℕ) : List (ℕ × ℕ) :=
  if cm.any (fun e => e.1 == col) then cm.map (fun e => if e.1 == col then (col, v) else e) else cm ++ [(col, v)]

theorem setMaxL_self (cm : List (ℕ × ℕ)) (col v : ℕ) : (col, v) ∈ setMaxL cm col v := by
  unfold setMaxL
  split
  · rename_i h
    obtain ⟨e, he, hec⟩ := List.any_eq_true.mp h
    exact List.mem_map.mpr ⟨e, he, by rw [if_pos hec]⟩
  · exact List.mem_append_right _ (List.mem_singleton_self _)

theorem setMaxL_other (cm : List (ℕ × ℕ)) (col v : ℕ) (e : ℕ × ℕ) (he : e ∈ cm) (hne : e.1 ≠ col) :
    e ∈ setMaxL cm col v := by
  unfold setMaxL
  split
  · have hb : (e.1 == col) = false := by simpa using hne
    exact List.mem_map.mpr ⟨e, he, by rw [hb]; rfl⟩
  · exact List.mem_append_left _ he

theorem storedB_cm (col : ℕ) (lo hi : ℤ) (s s' : BState) (L : Lin) (h : (storedB col lo hi).run s = .ok (L, s')) :
    s'.codeMax = setMaxL s.codeMax col (max lo.natAbs hi.natAbs) := by
  unfold storedB setMax at h
  cases h
  rfl

/-- the record that `storedB col 0 (M - 1)` makes -/
def cmv (M : ℤ) : ℕ := max (0 : ℤ).natAbs (M - 1).natAbs

theorem cmv_ge (M : ℤ) (hM : 0 < M) : M - 1 ≤ (cmv M : ℤ) := by
  unfold cmv
  have h1 : ((M - 1).natAbs : ℤ) = M - 1 := Int.natAbs_of_nonneg (by omega)
  have h2 : (M - 1).natAbs ≤ max (0 : ℤ).natAbs (M - 1).natAbs := le_max_right _ _
  have h3 : (((M - 1).natAbs : ℕ) : ℤ) ≤ ((max (0 : ℤ).natAbs (M - 1).natAbs : ℕ) : ℤ) := by exact_mod_cast h2
  omega

/-- **the records after `groupResidues`**: the records of used columns stay, every new column has the record of 0 .. M - 1 -/
theorem grpRes_cm (C : Ctx) (M : ℤ) : ∀ (gs : List (List Lin)) (s s' : BState) (res : List Lin)
    (jobs : List (List SUnit)), (groupResidues C M gs).run s = .ok ((res, jobs), s') →
    (∀ e ∈ s.codeMax, e.1 ∈ s.used → e ∈ s'.codeMax) ∧ (∀ c ∈ s'.used, c ∉ s.used → (c, cmv M) ∈ s'.codeMax)
  | [], s, s', res, jobs, h => by
    have e : (groupResidues C M []).run s = .ok (([], []), s) := rfl
    rw [e] at h
    cases h
    exact ⟨fun e he _ => he, fun c hc hc' => absurd hc hc'⟩
  | g :: gs, s, s', res, jobs, h => by
    unfold groupResidues at h
    dsimp only at h
    obtain ⟨cols1, s1, h1, h2⟩ := bind_run_ok _ _ _ _ _ h
    obtain ⟨col, hcols1, _, hfresh, hs1⟩ := take1_run_ok C s s1 cols1 h1
    subst hcols1
    obtain ⟨us, s2, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
    obtain ⟨_, hs2⟩ := liftE_run_ok _ _ _ _ h3
    obtain ⟨st, s3, h5, h6⟩ := bind_run_ok _ _ _ _ _ h4
    obtain ⟨_, hs3u, _⟩ := storedB_run_ok _ _ _ _ _ _ h5
    have hs3c := storedB_cm _ _ _ _ _ _ h5
    obtain ⟨r, s4, h7, h8⟩ := bind_run_ok _ _ _ _ _ h6
    obtain ⟨ih1, ih2⟩ := grpRes_cm C M gs s3 s4 r.1 r.2 h7
    cases h8
    have hs1u : s1.used = s.used ++ [col] := by rw [hs1]
    have hs1c : s1.codeMax = s.codeMax := by rw [hs1]
    have hs3u' : s3.used = s.used ++ [col] := by rw [hs3u, hs2, hs1u]
    have hs3c' : s3.codeMax = setMaxL s.codeMax col (cmv M) := by rw [hs3c, hs2, hs1c]; rfl
    refine ⟨fun e he heu => ?_, fun c hc hcu => ?_⟩
    · apply ih1 e _ (by rw [hs3u']; exact List.mem_append_left _ heu)
      rw [hs3c']
      exact setMaxL_other _ _ _ e he (fun h0 => hfresh (h0 ▸ heu))
    · by_cases hc3 : c ∈ s3.used
      · have hcc : c = col := by
          rw [hs3u'] at hc3
          rcases List.mem_append.mp hc3 with h0 | h0
          · exact absurd h0 hcu
          · simpa using h0
        subst hcc
        apply ih1 _ _ hc3
        rw [hs3c']
        exact setMaxL_self _ _ _
      · exact ih2 c hc hc3

/-- **the records after one round `reduceRound`** -/
theorem colsRound_cm (C : Ctx) (M : ℤ) : ∀ (cols0 : List ℕ) (s s' : BState) (nw : List Lin)
    (jobs : List (List SUnit)), (reduceRound C M (cols0.map (resL M))).run s = .ok ((nw, jobs), s') →
    (∀ e ∈ s.codeMax, e.1 ∈ s.used → e ∈ s'.codeMax) ∧ (∀ c ∈ s'.used, c ∉ s.used → (c, cmv M) ∈ s'.codeMax)
  | [], s, s', nw, jobs, h => by
    have e : (reduceRound C M (([] : List ℕ).map (resL M))).run s = .ok (([], []), s) := rfl
    rw [e] at h
    cases h
    exact ⟨fun e he _ => he, fun c hc hc' => absurd hc hc'⟩
  | [a], s, s', nw, jobs, h => by
    have e : (reduceRound C M ([a].map (resL M))).run s = .ok (([resL M a], []), s) := rfl
    rw [e] at h
    cases h
    exact ⟨fun e he _ => he, fun c hc hc' => absurd hc hc'⟩
  | a :: b :: rest, s, s', nw, jobs, h => by
    simp only [List.map_cons] at h
    unfold reduceRound at h
    dsimp only at h
    obtain ⟨cols1, s1, h1, h2⟩ := bind_run_ok _ _ _ _ _ h
    obtain ⟨col, hcols1, _, hfresh, hs1⟩ := take1_run_ok C s s1 cols1 h1
    subst hcols1
    obtain ⟨us, s2, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
    obtain ⟨_, hs2⟩ := liftE_run_ok _ _ _ _ h3
    obtain ⟨st, s3, h5, h6⟩ := bind_run_ok _ _ _ _ _ h4
    obtain ⟨_, hs3u, _⟩ := storedB_run_ok _ _ _ _ _ _ h5
    have hs3c := storedB_cm _ _ _ _ _ _ h5
    obtain ⟨r, s4, h7, h8⟩ := bind_run_ok _ _ _ _ _ h6
    obtain ⟨ih1, ih2⟩ := colsRound_cm C M rest s3 s4 r.1 r.2 h7
    cases h8
    have hs1u : s1.used = s.used ++ [col] := by rw [hs1]
    have hs1c : s1.codeMax = s.codeMax := by rw [hs1]
    have hs3u' : s3.used = s.used ++ [col] := by rw [hs3u, hs2, hs1u]
    have hs3c' : s3.codeMax = setMaxL s.codeMax col (cmv M) := by rw [hs3c, hs2, hs1c]; rfl
    refine ⟨fun e he heu => ?_, fun c hc hcu => ?_⟩
    · apply ih1 e _ (by rw [hs3u']; exact List.mem_append_left _ heu)
      rw [hs3c']
      exact setMaxL_other _ _ _ e he (fun h0 => hfresh (h0 ▸ heu))
    · by_cases hc3 : c ∈ s3.used
      · have hcc : c = col := by
          rw [hs3u'] at hc3
          rcases List.mem_append.mp hc3 with h0 | h0
          · exact absurd h0 hcu
          · simpa using h0
        subst hcc
        apply ih1 _ _ hc3
        rw [hs3c']
        exact setMaxL_self _ _ _
      · exact ih2 c hc hc3

/-! ## The tables of the period path as whole numbers -/

/-- the table of a group's job, as whole numbers -/
def grpTab (M : ℤ) (g : List Lin) : List ℤ :=
  (List.range ((grpTot g).hi.getD 0 - (grpTot g).lo.getD 0 + 1).toNat).map fun (x : ℕ) => ((x : ℤ) + (grpTot g).lo.getD 0) % M

theorem grpTab_map (M : ℤ) (g : List Lin) : (grpTab M g).map Lin.ofConst = grpTable M g := by
  unfold grpTab grpTable
  rw [List.map_map]
  rfl

/-- the table of a reduction's job, as whole numbers -/
def redTab (M : ℤ) : List ℤ := (List.range (2 * M - 1).toNat).map fun (x : ℕ) => (x : ℤ) % M

theorem redTab_map (M : ℤ) : (redTab M).map Lin.ofConst = redTable M := by
  unfold redTab redTable
  rw [List.map_map]
  rfl

/-- the form of a reduction's job -/
def redZ (M : ℤ) (a b : ℕ) : Lin := (resL M a).plusR (resL M b) 0 (2 * M - 2)

theorem jobsOf_map_fst {β : Type} (Ls cols : List ℕ) (jobs : List (List SUnit)) (f : Job → β) :
    ((jobsOf Ls cols jobs).map fun j => (j, f j)).map (·.1) = jobsOf Ls cols jobs := by
  rw [List.map_map]
  exact List.map_id' _

/-! ## The jobs of the rounds -/

/-- **the jobs that the rounds `reduceRounds` place** (each with its two input columns): the layers after the rounds hold the layers
before and the jobs, each job between `layer` and `layer' - 1`; the jobs' columns are new columns of the pool, distinct, recorded as
used and with the record of 0 .. M - 1; every job evaluates the table x ↦ x mod M at the sum of its two (distinct) input columns,
each of them a residue column from before or the column of a job in an earlier layer; and for every assignment τ of the columns
before there are values σ, equal to τ off the jobs' columns, with every job's column holding the sum of its inputs modulo M -/
theorem rounds_jobs (C : Ctx) (M : ℤ) :
    ∀ (fuel : ℕ) (cols0 : List ℕ) (layer : ℕ) (s0 s1 : BState) (res' : List Lin) (layer' : ℕ),
      (reduceRounds C M (cols0.map (resL M)) layer fuel).run s0 = .ok ((res', layer'), s1) →
      cols0.Nodup → (∀ c ∈ cols0, c ∈ s0.used) →
      ∃ (JR : List (Job × ℕ × ℕ)) (colsF : List ℕ),
        res' = colsF.map (resL M) ∧ (∀ c ∈ colsF, c ∈ cols0 ∨ ∃ x ∈ JR, x.1.col = c) ∧ layer ≤ layer' ∧
        (∀ L, unitsAt s1 L = unitsAt s0 L ++ ((JR.map (·.1)).filter (fun j => decide (j.L = L))).flatMap (·.us)) ∧
        (∀ x ∈ JR, layer ≤ x.1.L ∧ x.1.L < layer') ∧
        (JR.map (·.1.col)).Nodup ∧
        (∀ x ∈ JR, x.1.col ∈ C.pool ∧ x.1.col ∉ s0.used) ∧
        s1.used = s0.used ++ JR.map (·.1.col) ∧
        (∀ e ∈ s0.codeMax, e.1 ∈ s0.used → e ∈ s1.codeMax) ∧
        (∀ x ∈ JR, (x.1.col, cmv M) ∈ s1.codeMax) ∧
        (∀ x ∈ JR, evaluate C (redZ M x.2.1 x.2.2) (redTable M) x.1.col CODE_EXP = .ok x.1.us) ∧
        (∀ x ∈ JR, x.2.1 ≠ x.2.2 ∧
          (x.2.1 ∈ cols0 ∨ ∃ y ∈ JR, y.1.col = x.2.1 ∧ y.1.L < x.1.L) ∧
          (x.2.2 ∈ cols0 ∨ ∃ y ∈ JR, y.1.col = x.2.2 ∧ y.1.L < x.1.L)) ∧
        (∀ τ : ℕ → ℤ, ∃ σ : ℕ → ℤ, (∀ c, (∀ x ∈ JR, x.1.col ≠ c) → σ c = τ c) ∧
          ∀ x ∈ JR, σ x.1.col = (σ x.2.1 + σ x.2.2) % M) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cols0 layer s0 s1 res' layer' h _ _
    have e : (reduceRounds C M (cols0.map (resL M)) layer 0).run s0 = .ok ((cols0.map (resL M), layer), s0) := rfl
    rw [e] at h
    cases h
    refine ⟨[], cols0, rfl, fun c hc => Or.inl hc, le_refl _, fun L => by simp, by simp, by simp, by simp, by simp, fun e he _ => he, by simp,
      by simp, by simp, fun τ => ⟨τ, fun _ _ => rfl, by simp⟩⟩
  | succ fuel ih =>
    intro cols0 layer s0 s1 res' layer' h hnd hsub
    simp only [reduceRounds] at h
    by_cases hl2 : (cols0.map (resL M)).length ≤ 2
    · rw [if_pos hl2] at h
      cases h
      refine ⟨[], cols0, rfl, fun c hc => Or.inl hc, le_refl _, fun L => by simp, by simp, by simp, by simp, by simp, fun e he _ => he, by simp,
        by simp, by simp, fun τ => ⟨τ, fun _ _ => rfl, by simp⟩⟩
    · rw [if_neg hl2] at h
      obtain ⟨r, s0a, h1, h2⟩ := bind_run_ok _ _ _ _ _ h
      obtain ⟨last, s0b, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
      obtain ⟨cols, hclen, hjlen, hnw, hjobs, hused, hlay, hfresh, hcnd⟩ := colsRound_spec C M cols0 s0 s0a r.1 r.2 h1
      obtain ⟨hcm1, hcm2⟩ := colsRound_cm C M cols0 s0 s0a r.1 r.2 h1
      have h3' := h3
      rw [placeJobs_eq] at h3'
      obtain ⟨Ls, hLlen, hrange', hlast, hunits, hused', hcm'⟩ := placeJobsFrom_spec C r.2 layer layer s0a s0b last h3'
      rw [hnw] at h4
      have hcols_fresh : ∀ c ∈ cols, c ∉ s0.used := fun c hc => (hfresh c hc).2
      have hnotcol : ∀ c ∈ cols0, c ∉ cols := fun c hc hc' => hcols_fresh c hc' (hsub c hc)
      have hcols1 : (cols ++ leftL cols0).Nodup := by
        rw [List.nodup_append]
        refine ⟨hcnd, nodup_leftL cols0 hnd, ?_⟩
        intro a ha b hb hab
        exact hcols_fresh a ha (hab ▸ hsub b (mem_leftL cols0 b hb))
      have hs0b_used : s0b.used = s0.used ++ cols := by rw [hused', hused]
      have hsub1 : ∀ c ∈ cols ++ leftL cols0, c ∈ s0b.used := by
        intro c hc
        rw [hs0b_used]
        rcases List.mem_append.mp hc with hc | hc
        · exact List.mem_append_right _ hc
        · exact List.mem_append_left _ (hsub c (mem_leftL cols0 c hc))
      obtain ⟨JR', colsF, hres, hcF, hll, hlayR, hLR, hndR, hfrR, husedR, hcmR1, hcmR2, hevR, hinR, hσR⟩ :=
        ih (cols ++ leftL cols0) (last + 1) s0b s1 res' layer' h4 hcols1 hsub1
      -- the jobs of this round
      let pairOf : ℕ → ℕ × ℕ := fun c => ((cols.zip (pairsL cols0)).lookup c).getD (0, 0)
      obtain ⟨R1, hR1⟩ : ∃ l : List (Job × ℕ × ℕ), l = (jobsOf Ls cols r.2).map fun j => (j, pairOf j.col) := ⟨_, rfl⟩
      have hR1map : R1.map (·.1) = jobsOf Ls cols r.2 := by
        rw [hR1]
        exact jobsOf_map_fst Ls cols r.2 (fun j => pairOf j.col)
      have hR1cols : R1.map (·.1.col) = cols := by
        have e : R1.map (·.1.col) = (R1.map (·.1)).map (·.col) := by rw [List.map_map]; rfl
        rw [e, hR1map, jobsOf_cols Ls cols r.2 hLlen hjlen.symm]
      have hR1mem : ∀ x ∈ R1, x.1.L ∈ Ls ∧ (x.1.col, x.1.us) ∈ cols.zip r.2 ∧ x.2 = pairOf x.1.col := by
        intro x hx
        rw [hR1] at hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        exact ⟨(mem_jobsOf Ls cols r.2 j hj).1, (mem_jobsOf Ls cols r.2 j hj).2, rfl⟩
      have hR1job : ∀ x ∈ R1, x.2 ∈ pairsL cols0 ∧
          evaluate C (redZ M x.2.1 x.2.2) (redTable M) x.1.col CODE_EXP = .ok x.1.us := by
        intro x hx
        obtain ⟨_, hcu, hx2⟩ := hR1mem x hx
        obtain ⟨ab, hab, hlk, hev⟩ := hjobs (x.1.col, x.1.us) hcu
        have hp : pairOf x.1.col = ab := by
          show ((cols.zip (pairsL cols0)).lookup x.1.col).getD (0, 0) = ab
          rw [hlk]
          rfl
        rw [hx2, hp]
        exact ⟨hab, hev⟩
      have hR1col_mem : ∀ x ∈ R1, x.1.col ∈ cols := by
        intro x hx
        rw [← hR1cols]
        exact List.mem_map.mpr ⟨x, hx, rfl⟩
      have hR1L : ∀ x ∈ R1, layer ≤ x.1.L ∧ x.1.L ≤ last := fun x hx => hrange' x.1.L (hR1mem x hx).1
      have hJR'fresh : ∀ x ∈ JR', x.1.col ∉ s0.used ∧ x.1.col ∉ cols := by
        intro x hx
        have h0 := (hfrR x hx).2
        rw [hs0b_used] at h0
        exact ⟨fun h' => h0 (List.mem_append_left _ h'), fun h' => h0 (List.mem_append_right _ h')⟩
      refine ⟨R1 ++ JR', colsF, hres, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- the residues left
        intro c hc
        rcases hcF c hc with h0 | ⟨x, hx, hxc⟩
        · rcases List.mem_append.mp h0 with h0 | h0
          · right
            have h0' : c ∈ R1.map (·.1.col) := by rw [hR1cols]; exact h0
            obtain ⟨y, hy, hyc⟩ := List.mem_map.mp h0'
            exact ⟨y, List.mem_append_left _ hy, hyc⟩
          · exact Or.inl (mem_leftL cols0 c h0)
        · exact Or.inr ⟨x, List.mem_append_right _ hx, hxc⟩
      · -- the layers
        intro L
        rw [hlayR L, hunits L, unitsAt_of_layers s0 s0a hlay L, List.map_append, List.filter_append, List.flatMap_append,
          hR1map, jobsOf_filter_flatMap Ls cols r.2 L hLlen hjlen.symm, List.append_assoc]
      · -- the layers of the jobs
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · have := hR1L x hx
          exact ⟨this.1, by omega⟩
        · have := hLR x hx
          exact ⟨by omega, this.2⟩
      · -- distinct columns
        rw [List.map_append, List.nodup_append, hR1cols]
        refine ⟨hcnd, hndR, ?_⟩
        intro a ha b hb hab
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
        exact (hJR'fresh x hx).2 (hab ▸ ha)
      · -- new columns of the pool
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hfresh x.1.col (hR1col_mem x hx)
        · exact ⟨(hfrR x hx).1, (hJR'fresh x hx).1⟩
      · -- used
        rw [husedR, hs0b_used, List.map_append, hR1cols, List.append_assoc]
      · -- records kept
        intro e he heu
        apply hcmR1 e _ (by rw [hs0b_used]; exact List.mem_append_left _ heu)
        rw [hcm']
        exact hcm1 e he heu
      · -- records of the new columns
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · have hc := hR1col_mem x hx
          apply hcmR1 _ _ (by rw [hs0b_used]; exact List.mem_append_right _ hc)
          rw [hcm']
          exact hcm2 x.1.col (by rw [hused]; exact List.mem_append_right _ hc) (hcols_fresh _ hc)
        · exact hcmR2 x hx
      · -- the evaluations
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact (hR1job x hx).2
        · exact hevR x hx
      · -- the inputs
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨hab, _⟩ := hR1job x hx
          obtain ⟨hne, ha0, hb0⟩ := mem_pairsL cols0 x.2 hnd hab
          exact ⟨hne, Or.inl ha0, Or.inl hb0⟩
        · obtain ⟨hne, ha, hb⟩ := hinR x hx
          have hxL := hLR x hx
          have conv : ∀ c, (c ∈ cols ++ leftL cols0 ∨ ∃ y ∈ JR', y.1.col = c ∧ y.1.L < x.1.L) →
              (c ∈ cols0 ∨ ∃ y ∈ R1 ++ JR', y.1.col = c ∧ y.1.L < x.1.L) := by
            intro c hc
            rcases hc with hc | ⟨y, hy, hyc, hyL⟩
            · rcases List.mem_append.mp hc with hc | hc
              · right
                have hc' : c ∈ R1.map (·.1.col) := by rw [hR1cols]; exact hc
                obtain ⟨y, hy, hyc⟩ := List.mem_map.mp hc'
                have := hR1L y hy
                exact ⟨y, List.mem_append_left _ hy, hyc, by omega⟩
              · exact Or.inl (mem_leftL cols0 c hc)
            · exact Or.inr ⟨y, List.mem_append_right _ hy, hyc, hyL⟩
          exact ⟨hne, conv _ ha, conv _ hb⟩
      · -- the values
        intro τ
        let τ1 : ℕ → ℤ := fun c => if c ∈ cols then (τ (pairOf c).1 + τ (pairOf c).2) % M else τ c
        obtain ⟨σ, hσ1, hσ2⟩ := hσR τ1
        refine ⟨σ, ?_, ?_⟩
        · intro c hc
          have hc1 : ∀ x ∈ JR', x.1.col ≠ c := fun x hx => hc x (List.mem_append_right _ hx)
          have hc2 : c ∉ cols := by
            intro h0
            have h0' : c ∈ R1.map (·.1.col) := by rw [hR1cols]; exact h0
            obtain ⟨y, hy, hyc⟩ := List.mem_map.mp h0'
            exact hc y (List.mem_append_left _ hy) hyc
          rw [hσ1 c hc1]
          show (if c ∈ cols then (τ (pairOf c).1 + τ (pairOf c).2) % M else τ c) = τ c
          rw [if_neg hc2]
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨hab, _⟩ := hR1job x hx
            obtain ⟨_, ha0, hb0⟩ := mem_pairsL cols0 x.2 hnd hab
            have hxc := hR1col_mem x hx
            have hx2 := (hR1mem x hx).2.2
            have hoff : ∀ c ∈ cols0, σ c = τ c := by
              intro c hc
              have hc1 : ∀ y ∈ JR', y.1.col ≠ c := by
                intro y hy hyc
                apply (hfrR y hy).2
                rw [hyc, hs0b_used]
                exact List.mem_append_left _ (hsub c hc)
              rw [hσ1 c hc1]
              show (if c ∈ cols then (τ (pairOf c).1 + τ (pairOf c).2) % M else τ c) = τ c
              rw [if_neg (hnotcol c hc)]
            have hxcol : σ x.1.col = (τ x.2.1 + τ x.2.2) % M := by
              have hc1 : ∀ y ∈ JR', y.1.col ≠ x.1.col := fun y hy hyc => (hJR'fresh y hy).2 (by rw [hyc]; exact hxc)
              rw [hσ1 _ hc1]
              show (if x.1.col ∈ cols then (τ (pairOf x.1.col).1 + τ (pairOf x.1.col).2) % M else τ x.1.col) = _
              rw [if_pos hxc, ← hx2]
            rw [hxcol, hoff _ ha0, hoff _ hb0]
          · exact hσ2 x hx
/-! ## Forms of the period path -/

theorem formOK_resL_getD (C : Ctx) (M : ℤ) (cs : List ℕ) (hp : ∀ c ∈ cs, TermOK C (c, 1, CODE_EXP)) (k : ℕ) :
    FormOK C ((cs.map (resL M)).getD k default) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : cs[k]? with
  | none =>
    show FormOK C default
    refine ⟨fun e he => ?_, List.nodup_nil⟩
    have h0 : e ∈ ([] : List (ℕ × ℤ × ℤ)) := he
    simp at h0
  | some c =>
    have hc : c ∈ cs := mem_of_getElem?_stg cs k c h
    show FormOK C (resL M c)
    refine ⟨fun e he => ?_, Lin.wf_stored _ _ _ _⟩
    have he' : e ∈ [(c, (1 : ℤ), CODE_EXP)] := by
      unfold resL at he
      rwa [terms_stored] at he
    rw [List.mem_singleton] at he'
    subst he'
    exact ⟨rfl, (hp c hc).2.1⟩

theorem formOK_plusR (C : Ctx) (L N : Lin) (lo hi : ℤ) (hL : FormOK C L) (hN : FormOK C N) :
    FormOK C (L.plusR N lo hi) := by
  refine ⟨fun e he => ?_, wf_plusR L N lo hi hL.2⟩
  obtain ⟨e', he', h1, h2⟩ := terms_plusR_from L N lo hi e he
  rcases List.mem_append.mp he' with h | h
  · obtain ⟨a1, a2⟩ := hL.1 e' h
    exact ⟨h2 ▸ a1, h1 ▸ a2⟩
  · obtain ⟨a1, a2⟩ := hN.1 e' h
    exact ⟨h2 ▸ a1, h1 ▸ a2⟩

theorem formOK_resL (C : Ctx) (M : ℤ) (c : ℕ) (hc : TermOK C (c, 1, CODE_EXP)) : FormOK C (resL M c) := by
  have := formOK_resL_getD C M [c] (fun c' hc' => by rw [List.mem_singleton] at hc'; rw [hc']; exact hc) 0
  exact this

/-- the form of a group's job reads code columns and is well formed -/
theorem grpZ_form (C : Ctx) (g : List Lin) (hterms : ∀ f ∈ g, ∀ e ∈ f.terms, TermOK C e) : FormOK C (grpZ g) := by
  have hwf := (foldl_plus_eval (fun _ => 0) g Lin.zero0 wf_zero0).2
  refine ⟨fun e he => ?_, Lin.wf_plus _ _ hwf⟩
  obtain ⟨e', he', h1', h2'⟩ := terms_plus_from _ _ e he
  rcases List.mem_append.mp he' with he'' | he''
  · have hok : TermOK C e' := termOK_foldl C g Lin.zero0 (by rw [terms_zero0]; simp) hterms e' he''
    obtain ⟨a1, a2, _, _⟩ := hok
    exact ⟨h2' ▸ a1, h1' ▸ a2⟩
  · rw [(make_const_terms _ _ _ _ _).2] at he''
    simp at he''

/-- the value of a group's job's form lies in 0 .. its largest value, when its forms are sound -/
theorem grpZ_range (g : List Lin) (v : ℕ → ℤ) (hsound : ∀ f ∈ g, Sound f v) :
    0 ≤ (grpZ g).eval v ∧ ∀ d, (grpZ g).eval v ≤ (grpZ g).hi.getD d := by
  have hwf := foldl_plus_eval v g Lin.zero0 wf_zero0
  have hS : Sound (grpTot g) v := foldl_plus_sound v g Lin.zero0 wf_zero0 (zero0_sound v) hsound
  obtain ⟨glo, hglo⟩ := Option.isSome_iff_exists.mp hS.2.2.2.1
  have h1 : glo ≤ (grpTot g).eval v := hS.2.1 glo hglo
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
  refine ⟨by rw [hzeval]; omega, fun d => ?_⟩
  rw [hzh, Option.getD_some]
  exact hzle

theorem redZ_eval (M : ℤ) (a b : ℕ) (v : ℕ → ℤ) : (redZ M a b).eval v = v a + v b := by
  unfold redZ resL
  rw [eval_plusR _ _ _ _ _ (Lin.wf_stored _ _ _ _), Lin.eval_stored, Lin.eval_stored]

theorem redTab_mem (M : ℤ) (hM : 0 < M) (x : ℤ) (hx : x ∈ redTab M) : 0 ≤ x ∧ x < M := by
  unfold redTab at hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact ⟨Int.emod_nonneg _ (ne_of_gt hM), Int.emod_lt_of_pos _ hM⟩

theorem grpTab_mem (M : ℤ) (hM : 0 < M) (g : List Lin) (x : ℤ) (hx : x ∈ grpTab M g) : 0 ≤ x ∧ x < M := by
  unfold grpTab at hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact ⟨Int.emod_nonneg _ (ne_of_gt hM), Int.emod_lt_of_pos _ hM⟩

theorem redTab_length (M : ℤ) (hM : 0 < M) : (((redTab M).length : ℤ) - 1) = 2 * M - 2 := by
  unfold redTab
  rw [List.length_map, List.length_range]
  omega

/-! ## The jobs of the period path -/

/-- **the period path as jobs**: what `periodUnits` builds is described by the group jobs and the round jobs with the values they
write (`TBJobs`); its writer's form reads code columns, it has at most 256 labels, and its layers start at `first` -/
theorem period_jobs (C : Ctx) (hE : EvalSumProp C) (P : ProgB) (codes : ℕ → Codes) (first : ℕ) (lo hi : ℤ) (M : ℕ)
    (z : Lin) (labels : List (Option String)) (layer : ℕ) (s : BState)
    (hrun : (periodUnits C P codes first lo hi M).run BState.empty = .ok ((z, labels, layer), s))
    (hM : 1 ≤ M) (hMb : ¬ (2 * ((M : ℤ) - 1) + 1 > 256))
    (hcodes : ∀ q, 1 ≤ q → q ≤ P.W → (codes q).exp = CODE_EXP ∧
      ∀ e ∈ (codes q).cols, e.2 ≠ C.anchor ∧ e.2 ≠ C.nameCol ∧ e.2 ≠ C.constCol ∧ e.2 ∉ C.pool)
    (hpoolOK : ∀ c ∈ C.pool, TermOK C (c, 1, CODE_EXP)) (hnn : C.nameCol ∉ C.pool) (hcn : C.constCol ∉ C.pool) :
    FormOK C z ∧ labels.length ≤ 256 ∧ first ≤ layer ∧
    ∀ (c : ℕ → String) (val : ℕ → ℤ), (∀ q, 1 ≤ q → q ≤ P.W → c q ∈ P.cls q) →
      (∀ q, 1 ≤ q → q ≤ P.W → (P.cls q).Nodup) →
      (∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, ∀ col, (codes q).cols.lookup nm = some col →
        val col = if nm = c q then 1 else 0) →
      (∀ c ∈ C.pool, val c = 0) → val C.nameCol = 1 → val C.constCol = 1 →
      ∃ (J : List (Job × Lin × List ℤ)) (σ : ℕ → ℤ), TBJobs C s first layer val J σ := by
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  have hM128 : (M : ℤ) ≤ 128 := by omega
  -- the steps of periodUnits
  unfold periodUnits at hrun
  dsimp only at hrun
  obtain ⟨fps, sA0, h1, h2⟩ := bind_run_ok _ _ _ _ _ hrun
  obtain ⟨hfps, hsA0⟩ := liftE_run_ok _ _ _ _ h1
  obtain ⟨gr, sA, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
  obtain ⟨cols0, hlen0, hjlen0, hres0, hjobs0, hused0, hlay0, hfresh0, hnd0⟩ :=
    grpRes_spec C M (groupPlaces fps) sA0 sA gr.1 gr.2 h3
  obtain ⟨_, hcm0b⟩ := grpRes_cm C M (groupPlaces fps) sA0 sA gr.1 gr.2 h3
  obtain ⟨last, sB, h5, h6⟩ := bind_run_ok _ _ _ _ _ h4
  obtain ⟨rr, s', h7, h8⟩ := bind_run_ok _ _ _ _ _ h6
  obtain ⟨resF, layerF⟩ := rr
  cases h8
  have h5' := h5
  rw [placeJobs_eq] at h5'
  obtain ⟨Ls, hLlen, hrange, hfl, hunits, husedB, hcmB⟩ := placeJobsFrom_spec C gr.2 first first sA sB last h5'
  have hres0' : gr.1 = cols0.map (resL M) := hres0
  rw [hres0'] at h7
  have hsAused : sA.used = cols0 := by rw [hused0, hsA0]; rfl
  have hsBused : sB.used = cols0 := by rw [husedB, hsAused]
  have hsA_layers : ∀ L, unitsAt sA L = [] := by
    intro L
    rw [unitsAt_of_layers sA0 sA hlay0 L, hsA0]
    rfl
  obtain ⟨JR, colsF, hresF, hcF, hll', hlayR, hLR, hndR, hfrR, husedR, hcmR1, hcmR2, hevR, hinR, hσR⟩ :=
    rounds_jobs C M ((cols0.map (resL M)).length + 1) cols0 (last + 1) sB s resF layerF h7 hnd0
      (fun c hc => by rw [hsBused]; exact hc)
  have hcols0_pool : ∀ c ∈ cols0, c ∈ C.pool := fun c hc => (hfresh0 c hc).1
  have hJRfresh : ∀ x ∈ JR, x.1.col ∉ cols0 := by
    intro x hx h0
    exact (hfrR x hx).2 (by rw [hsBused]; exact h0)
  have hJRpool : ∀ x ∈ JR, x.1.col ∈ C.pool := fun x hx => (hfrR x hx).1
  have hcolsF_pool : ∀ c ∈ colsF, TermOK C (c, 1, CODE_EXP) := by
    intro c hc
    apply hpoolOK
    rcases hcF c hc with h0 | ⟨x, hx, hxc⟩
    · exact hcols0_pool c h0
    · rw [← hxc]
      exact hJRpool x hx
  -- the static facts
  refine ⟨?_, ?_, by omega, ?_⟩
  · rw [hresF]
    split
    · exact formOK_plusR C _ _ _ _ (formOK_resL_getD C M colsF hcolsF_pool 0) (formOK_resL_getD C M colsF hcolsF_pool 1)
    · exact formOK_resL_getD C M colsF hcolsF_pool 0
  · simp only [List.length_map, List.length_range]
    split
    · show 2 * M - 1 ≤ 256
      omega
    · show M ≤ 256
      omega
  -- the jobs at a mark
  intro c val hc hnd hval _ hname1 hconst1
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
  have hgs_fps : ∀ g ∈ groupPlaces fps, ∀ f ∈ g, f ∈ fps := by
    intro g hg f hf
    rw [← groupPlaces_flatten fps]
    exact List.mem_flatten.mpr ⟨g, hg, hf⟩
  -- the group jobs
  obtain ⟨gOf, hgOfdef⟩ : ∃ f : ℕ → List Lin, f = fun col => ((cols0.zip (groupPlaces fps)).lookup col).getD [] :=
    ⟨_, rfl⟩
  obtain ⟨JG0, hJG0⟩ : ∃ l : List Job, l = jobsOf Ls cols0 gr.2 := ⟨_, rfl⟩
  have hgOf : ∀ j ∈ JG0, gOf j.col ∈ groupPlaces fps ∧
      evaluate C (grpZ (gOf j.col)) (grpTable M (gOf j.col)) j.col CODE_EXP = .ok j.us := by
    intro j hj
    rw [hJG0] at hj
    obtain ⟨_, hcu⟩ := mem_jobsOf Ls cols0 gr.2 j hj
    obtain ⟨g, hg, hlk, hev⟩ := hjobs0 (j.col, j.us) hcu
    have e : gOf j.col = g := by
      rw [hgOfdef]
      show ((cols0.zip (groupPlaces fps)).lookup j.col).getD [] = g
      rw [hlk]
      rfl
    rw [e]
    exact ⟨hg, hev⟩
  have hJG0L : ∀ j ∈ JG0, first ≤ j.L ∧ j.L ≤ last := by
    intro j hj
    rw [hJG0] at hj
    exact hrange j.L (mem_jobsOf Ls cols0 gr.2 j hj).1
  have hJG0cols : JG0.map (·.col) = cols0 := by rw [hJG0]; exact jobsOf_cols Ls cols0 gr.2 hLlen hjlen0.symm
  obtain ⟨JG, hJG⟩ : ∃ l : List (Job × Lin × List ℤ), l = JG0.map fun j => (j, grpZ (gOf j.col), grpTab M (gOf j.col)) :=
    ⟨_, rfl⟩
  obtain ⟨JR2, hJR2⟩ : ∃ l : List (Job × Lin × List ℤ), l = JR.map fun x => (x.1, redZ M x.2.1 x.2.2, redTab M) :=
    ⟨_, rfl⟩
  have hmemJ : ∀ x ∈ JG ++ JR2, (∃ j ∈ JG0, x = (j, grpZ (gOf j.col), grpTab M (gOf j.col))) ∨
      (∃ y ∈ JR, x = (y.1, redZ M y.2.1 y.2.2, redTab M)) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [hJG] at hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact Or.inl ⟨j, hj, rfl⟩
    · rw [hJR2] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact Or.inr ⟨y, hy, rfl⟩
  have hJjobs : (JG ++ JR2).map (·.1) = JG0 ++ JR.map (·.1) := by
    rw [List.map_append, hJG, hJR2, List.map_map, List.map_map]
    congr 1
    exact List.map_id' JG0
  have hJcols : (JG ++ JR2).map (·.1.col) = cols0 ++ JR.map (·.1.col) := by
    have e : (JG ++ JR2).map (·.1.col) = ((JG ++ JR2).map (·.1)).map (·.col) := by rw [List.map_map]; rfl
    rw [e, hJjobs, List.map_append, hJG0cols, List.map_map]
    rfl
  -- the values
  obtain ⟨σ, hσ1, hσ2⟩ := hσR (fun col => if col ∈ cols0 then ((gOf col).map fun f => f.eval val).sum % M else val col)
  have hσG : ∀ col ∈ cols0, σ col = ((gOf col).map fun f => f.eval val).sum % M := by
    intro col hcol
    rw [hσ1 col (fun x hx hxc => hJRfresh x hx (by rw [hxc]; exact hcol))]
    show (if col ∈ cols0 then ((gOf col).map fun f => f.eval val).sum % M else val col) = _
    rw [if_pos hcol]
  have hσout : ∀ col, col ∉ cols0 → (∀ x ∈ JR, x.1.col ≠ col) → σ col = val col := by
    intro col h1 h2
    rw [hσ1 col h2]
    show (if col ∈ cols0 then ((gOf col).map fun f => f.eval val).sum % M else val col) = _
    rw [if_neg h1]
  have hσrange : ∀ col ∈ cols0 ++ JR.map (·.1.col), 0 ≤ σ col ∧ σ col < M := by
    intro col hcol
    rcases List.mem_append.mp hcol with h0 | h0
    · rw [hσG col h0]
      exact ⟨Int.emod_nonneg _ (ne_of_gt hMz), Int.emod_lt_of_pos _ hMz⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h0
      rw [hσ2 x hx]
      exact ⟨Int.emod_nonneg _ (ne_of_gt hMz), Int.emod_lt_of_pos _ hMz⟩
  -- assignments that agree with σ below a layer
  have hagree_out : ∀ L v, AgreeBefore ((JG ++ JR2).map (·.1)) σ L v → ∀ col, col ∉ cols0 →
      (∀ x ∈ JR, x.1.col ≠ col) → v col = val col := by
    intro L v hv col h1 h2
    have hcz : ∀ j ∈ (JG ++ JR2).map (·.1), j.col = col → j.L < L := by
      intro j hj hjc
      exfalso
      rw [hJjobs] at hj
      rcases List.mem_append.mp hj with hj | hj
      · apply h1
        rw [← hJG0cols, ← hjc]
        exact List.mem_map.mpr ⟨j, hj, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
        exact h2 x hx hjc
    rw [hv col hcz, hσout col h1 h2]
  have hagree_in : ∀ x ∈ JR, ∀ a, (a ∈ cols0 ∨ ∃ y ∈ JR, y.1.col = a ∧ y.1.L < x.1.L) →
      ∀ v, AgreeBefore ((JG ++ JR2).map (·.1)) σ x.1.L v → v a = σ a := by
    intro x hx a ha v hv
    apply hv a
    intro j hj hjc
    rw [hJjobs] at hj
    have hxL := (hLR x hx).1
    rcases List.mem_append.mp hj with hj | hj
    · have := (hJG0L j hj).2
      omega
    · obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hj
      rcases ha with ha | ⟨y, hy, hyc, hyL⟩
      · exact absurd (by rw [← hjc] at ha; exact ha) (hJRfresh y' hy')
      · have hyy : y' = y := List.inj_on_of_nodup_map hndR hy' hy (by show y'.1.col = y.1.col; rw [hjc, hyc])
        rw [hyy]
        exact hyL
  have hin_cols : ∀ x ∈ JR, x.2.1 ∈ cols0 ++ JR.map (·.1.col) ∧ x.2.2 ∈ cols0 ++ JR.map (·.1.col) := by
    intro x hx
    obtain ⟨_, ha, hb⟩ := hinR x hx
    have conv : ∀ a, (a ∈ cols0 ∨ ∃ y ∈ JR, y.1.col = a ∧ y.1.L < x.1.L) → a ∈ cols0 ++ JR.map (·.1.col) := by
      intro a h
      rcases h with h | ⟨y, hy, hyc, _⟩
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, hyc⟩)
    exact ⟨conv _ ha, conv _ hb⟩
  have hpool_of : ∀ a ∈ cols0 ++ JR.map (·.1.col), a ∈ C.pool := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hcols0_pool a ha
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      exact hJRpool y hy
  have hvf_of : ∀ L v, AgreeBefore ((JG ++ JR2).map (·.1)) σ L v → ∀ f ∈ fps, ∀ e ∈ f.terms, v e.1 = val e.1 := by
    intro L v hv f hf e he
    have hp := (hf_terms f hf e he).2
    exact hagree_out L v hv e.1 (fun h0 => hp (hcols0_pool _ h0)) (fun x hx hxc => hp (by rw [← hxc]; exact hJRpool x hx))
  -- the jobs
  refine ⟨JG ++ JR2, σ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- layers
    intro L
    rw [hlayR L, hunits L, hsA_layers L, List.nil_append, hJjobs, List.filter_append, List.flatMap_append, hJG0,
      jobsOf_filter_flatMap Ls cols0 gr.2 L hLlen hjlen0.symm]
  · -- from first on
    intro x hx
    rcases hmemJ x hx with ⟨j, hj, rfl⟩ | ⟨y, hy, rfl⟩
    · exact (hJG0L j hj).1
    · have := (hLR y hy).1
      show first ≤ y.1.L
      omega
  · -- below the last layer
    intro x hx
    rcases hmemJ x hx with ⟨j, hj, rfl⟩ | ⟨y, hy, rfl⟩
    · have := (hJG0L j hj).2
      show j.L < layerF
      omega
    · exact (hLR y hy).2
  · -- distinct columns
    rw [hJcols, List.nodup_append]
    refine ⟨hnd0, hndR, ?_⟩
    intro a ha b hb hab
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact hJRfresh y hy (by rw [← hab]; exact ha)
  · -- in the pool
    intro x hx
    exact hpool_of _ (by rw [← hJcols]; exact List.mem_map.mpr ⟨x, hx, rfl⟩)
  · -- used
    intro x hx
    rw [husedR, hsBused, ← hJcols]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  · -- the evaluations
    intro x hx
    rcases hmemJ x hx with ⟨j, hj, rfl⟩ | ⟨y, hy, rfl⟩
    · show evaluate C (grpZ (gOf j.col)) ((grpTab M (gOf j.col)).map Lin.ofConst) j.col CODE_EXP = .ok j.us
      rw [grpTab_map]
      exact (hgOf j hj).2
    · show evaluate C (redZ M y.2.1 y.2.2) ((redTab M).map Lin.ofConst) y.1.col CODE_EXP = .ok y.1.us
      rw [redTab_map]
      exact hevR y hy
  · -- the forms
    intro x hx
    rcases hmemJ x hx with ⟨j, hj, rfl⟩ | ⟨y, hy, rfl⟩
    · exact grpZ_form C (gOf j.col) (fun f hf e he => (hf_terms f (hgs_fps _ (hgOf j hj).1 f hf) e he).1)
    · obtain ⟨hca, hcb⟩ := hin_cols y hy
      exact formOK_plusR C _ _ _ _ (formOK_resL C M _ (hpoolOK _ (hpool_of _ hca)))
        (formOK_resL C M _ (hpoolOK _ (hpool_of _ hcb)))
  · -- the tables
    intro x hx v hv
    rcases hmemJ x hx with ⟨j, hj, rfl⟩ | ⟨y, hy, rfl⟩
    · have := grpTab_mem M hMz _ v hv
      exact ⟨this.1, by omega⟩
    · have := redTab_mem M hMz v hv
      exact ⟨this.1, by omega⟩
  · -- σ off the jobs
    intro col hcol
    apply hσout col
    · intro h0
      have h0' : col ∈ (JG ++ JR2).map (·.1.col) := by rw [hJcols]; exact List.mem_append_left _ h0
      obtain ⟨x, hx, hxc⟩ := List.mem_map.mp h0'
      exact hcol x hx hxc
    · intro y hy hyc
      have h0' : col ∈ (JG ++ JR2).map (·.1.col) := by
        rw [hJcols]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, hyc⟩)
      obtain ⟨x, hx, hxc⟩ := List.mem_map.mp h0'
      exact hcol x hx hxc
  · -- the range of the values
    intro x hx
    have := hσrange _ (by rw [← hJcols]; exact List.mem_map.mpr ⟨x, hx, rfl⟩)
    exact ⟨this.1, by omega⟩
  · -- the value of the form at an assignment that agrees below the job's layer
    intro x hx v hv
    rcases hmemJ x hx with ⟨j, hj, rfl⟩ | ⟨y, hy, rfl⟩
    · have hsound : ∀ f ∈ gOf j.col, Sound f v := by
        intro f hf
        have hfF := hgs_fps _ (hgOf j hj).1 f hf
        exact sound_congr f v val (hvf_of _ v hv f hfF) (hf_sound f hfF)
      have hr := grpZ_range (gOf j.col) v hsound
      exact ⟨hr.1, hr.2 _⟩
    · obtain ⟨hne, ha, hb⟩ := hinR y hy
      have hva := hagree_in y hy _ ha v hv
      have hvb := hagree_in y hy _ hb v hv
      obtain ⟨hca, hcb⟩ := hin_cols y hy
      have hra := hσrange _ hca
      have hrb := hσrange _ hcb
      have hhi : (redZ M y.2.1 y.2.2).hi = some (2 * (M : ℤ) - 2) := (plusR_resL2 M y.2.1 y.2.2 hne 0 (2 * M - 2)).2
      show 0 ≤ (redZ M y.2.1 y.2.2).eval v ∧
        (redZ M y.2.1 y.2.2).eval v ≤ (redZ M y.2.1 y.2.2).hi.getD (((redTab M).length : ℤ) - 1)
      rw [redZ_eval, hva, hvb, hhi, Option.getD_some]
      exact ⟨by omega, by omega⟩
  · -- the hjob of runStages_jobs
    intro x hx v hv
    have hvn : v C.nameCol = 1 := by
      rw [hagree_out _ v hv C.nameCol (fun h0 => hnn (hcols0_pool _ h0)) (fun y hy hyc => hnn (by rw [← hyc]; exact hJRpool y hy))]
      exact hname1
    have hvc : v C.constCol = 1 := by
      rw [hagree_out _ v hv C.constCol (fun h0 => hcn (hcols0_pool _ h0)) (fun y hy hyc => hcn (by rw [← hyc]; exact hJRpool y hy))]
      exact hconst1
    rcases hmemJ x hx with ⟨j, hj, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨hg, hev⟩ := hgOf j hj
      have hvf : ∀ f ∈ gOf j.col, ∀ e ∈ f.terms, v e.1 = val e.1 := fun f hf => hvf_of _ v hv f (hgs_fps _ hg f hf)
      have hsound : ∀ f ∈ gOf j.col, Sound f v := fun f hf =>
        sound_congr f v val (hvf f hf) (hf_sound f (hgs_fps _ hg f hf))
      show (j.us.map fun u => SUnit.contrib C.sig C.anchor u v j.col).sum = (σ j.col : ℚ) * pow2 CODE_EXP
      rw [grpJob_contrib C hE M (gOf j.col) j.col j.us hev v hvn hvc
        (fun f hf e he => (hf_terms f (hgs_fps _ hg f hf) e he).1) hsound]
      have hjc : j.col ∈ cols0 := by rw [← hJG0cols]; exact List.mem_map.mpr ⟨j, hj, rfl⟩
      have hmap : ((gOf j.col).map fun f => f.eval v) = ((gOf j.col).map fun f => f.eval val) :=
        List.map_congr_left (fun f hf => eval_congr f v val (hvf f hf))
      rw [hσG j.col hjc, hmap]
    · obtain ⟨hne, ha, hb⟩ := hinR y hy
      have hva := hagree_in y hy _ ha v hv
      have hvb := hagree_in y hy _ hb v hv
      obtain ⟨hca, hcb⟩ := hin_cols y hy
      show (y.1.us.map fun u => SUnit.contrib C.sig C.anchor u v y.1.col).sum = (σ y.1.col : ℚ) * pow2 CODE_EXP
      rw [redJob_contrib C hE M hMz y.2.1 y.2.2 y.1.col hne (hpoolOK _ (hpool_of _ hca)) (hpoolOK _ (hpool_of _ hcb))
        y.1.us (hevR y hy) v hvn hvc (by rw [hva]; exact hσrange _ hca) (by rw [hvb]; exact hσrange _ hcb), hva, hvb,
        ← hσ2 y hy]
  · -- the records
    intro x hx
    have hc : x.1.col ∈ cols0 ++ JR.map (·.1.col) := by rw [← hJcols]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
    have hσx := hσrange _ hc
    refine ⟨(x.1.col, cmv M), ?_, rfl, ?_⟩
    · rcases List.mem_append.mp hc with h0 | h0
      · have h1 : (x.1.col, cmv M) ∈ sB.codeMax := by
          rw [hcmB]
          exact hcm0b _ (by rw [hsAused]; exact h0) (by rw [hsA0]; simp [BState.empty])
        exact hcmR1 _ h1 (by rw [hsBused]; exact h0)
      · obtain ⟨y, hy, hyc⟩ := List.mem_map.mp h0
        rw [← hyc]
        exact hcmR2 y hy
    · have := cmv_ge M hMz
      show σ x.1.col ≤ ((cmv M : ℕ) : ℤ)
      omega

/-! ## Template B with one sum: the producer -/

/-- **(templateB_ok, part 6) every program with one sum provides its jobs and its writer's value** (`TBProducer`): the narrow path
has no jobs; the period path has its group jobs and its round jobs (`period_jobs`); the writer's value is that of `sums_right1` -/
theorem tbProducer_one (C : Ctx) (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (P : ProgB) (codes : ℕ → Codes) (first : ℕ) (hm : P.m = 1)
    (hnd : ∀ q, 1 ≤ q → q ≤ P.W → (P.cls q).Nodup)
    (hlen : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, (P.val q nm).length = P.m)
    (hcodes : ∀ q, 1 ≤ q → q ≤ P.W → (codes q).exp = CODE_EXP ∧ ((codes q).cols.map (·.2)).Nodup ∧
      ∀ e ∈ (codes q).cols, e.2 ≠ C.anchor ∧ e.2 ≠ C.nameCol ∧ e.2 ≠ C.constCol ∧ e.2 ∉ C.pool)
    (hdisj : ∀ q q', 1 ≤ q → q ≤ P.W → 1 ≤ q' → q' ≤ P.W → q ≠ q' →
      ∀ e ∈ (codes q).cols, ∀ e' ∈ (codes q').cols, e.2 ≠ e'.2)
    (hpoolOK : ∀ c ∈ C.pool, TermOK C (c, 1, CODE_EXP)) (hnn : C.nameCol ∉ C.pool) (hcn : C.constCol ∉ C.pool) :
    TBProducer C P codes first := by
  intro z labels layer s hrun c val hc hval hpool0 hname1 hconst1
  -- the writer's value (sums_right1)
  obtain ⟨f1, f2, f3, f4, hzT⟩ := sums_right1 C hna hca hnexp P codes first z labels layer s hrun hm hnd hlen hcodes hdisj
    hpoolOK c hc val hval hpool0 hname1 hconst1 hnn hcn
  -- the path
  unfold sumsUnits at hrun
  obtain ⟨sums, s1, h1, h2⟩ := bind_run_ok _ _ _ _ _ hrun
  obtain ⟨hsums, rfl⟩ := liftE_run_ok _ _ _ _ h1
  obtain ⟨pl, s2, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
  obtain ⟨hpl, rfl⟩ := liftE_run_ok _ _ _ _ h3
  obtain ⟨s0, fs, rfl, hfs, hs0⟩ := sumForms_one P codes sums hsums hm
  subst hs0
  have hm1 : ¬ (P.m > 1) := by omega
  rw [if_neg hm1] at h4
  dsimp only at h4
  split at h4
  · -- the narrow path: no jobs
    next hnar =>
    cases h4
    refine ⟨⟨fun e he => ⟨(hzT e he).1, (hzT e he).2.1⟩, ?_⟩, ?_, le_refl _, [], val, ?_, f1, f2, f3, f4⟩
    · exact wf_shiftTo0 _ _ _ (foldl_plus_eval val fs Lin.zero0 wf_zero0).2
    · rw [fillR_length, List.length_map, rangeZ_length]
      omega
    · exact ⟨fun L => rfl, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, fun _ _ => rfl, by simp,
        by simp, by simp, by simp⟩
  · -- the period path
    split at h4
    · next M hM =>
      split at h4
      · cases h4
      · next hMb =>
        obtain ⟨hM1, _⟩ := periodOf_spec _ _ _ M hM
        obtain ⟨hF, hL, hfl, hJ⟩ := period_jobs C (evalSumProp_holds C hna hca hnexp) P codes first _ _ M z labels layer s h4
          hM1 hMb (fun q h1 h2 => ⟨(hcodes q h1 h2).1, (hcodes q h1 h2).2.2⟩) hpoolOK hnn hcn
        obtain ⟨J, σ, hJσ⟩ := hJ c val hc hnd hval hpool0 hname1 hconst1
        exact ⟨hF, hL, hfl, J, σ, hJσ, f1, f2, f3, f4⟩
    · cases h4

/-- **(templateB_ok, part 6) the producer for the programs with one sum**, from the hypotheses of the producers (`TBHyps`) -/
theorem tb_producer_one {C : Ctx} {P : ProgB} {codes : ℕ → Codes} (h : TBHyps C P codes) (hm : P.m = 1) (first : ℕ) :
    TBProducer C P codes first :=
  tbProducer_one C h.na h.ca h.nexp P codes first hm h.nd h.len h.code h.disj h.poolOK h.nn h.cn

end VC.TB
