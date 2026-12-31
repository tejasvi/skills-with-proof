/-
VC.TemplateBRun: the layer bookkeeping of the gate templates, in general: what `placeJobs` puts into the layers of a builder state
(`placeJobsFrom_spec`), and what `runStages` computes over layers made of evaluation jobs (`runStages_jobs`): every job writes its
own column, which held 0; a job reads only columns that are not written by a job of its layer or of a later one; then from the layer
after a job's on, its column holds the job's value.  Used by Template B's period path (`period_right`); usable by Template A (M5).
-/
import VC.IntSem

namespace VC.TB

open VC

/-! ## Sums over the units of a layer -/

theorem sum_map_flatMap {α γ : Type} (l : List α) (f : α → List γ) (g : γ → ℚ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- a unit whose down column has no entry on channel c adds nothing there -/
theorem contrib_none (sig anchor : ℕ) (u : SUnit) (v : ℕ → ℤ) (c : ℕ) (h : u.down.lookup c = none) :
    SUnit.contrib sig anchor u v c = 0 := by
  unfold SUnit.contrib
  rw [h]
  simp

/-- a sum over a list without repetitions in which every element but one adds 0 -/
theorem sum_map_single {α : Type} (l : List α) (f : α → ℚ) (a : α) (hnd : l.Nodup) (ha : a ∈ l)
    (h : ∀ b ∈ l, b ≠ a → f b = 0) : (l.map f).sum = f a := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hx : x = a
    · subst hx
      have h0 : (xs.map f).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        rw [List.mem_map] at hy
        obtain ⟨b, hb, rfl⟩ := hy
        exact h b (List.mem_cons.mpr (Or.inr hb)) (fun hba => hnd.1 (hba ▸ hb))
      rw [h0, add_zero]
    · have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with h' | h'
        · exact absurd h'.symm hx
        · exact h'
      rw [h x (by simp) hx, zero_add]
      exact ih hnd.2 ha' (fun b hb hba => h b (List.mem_cons.mpr (Or.inr hb)) hba)

/-! ## Evaluation jobs and runStages -/

/-- an evaluation job: the units `us` that write the value of a table at an integer into column col, placed in layer L -/
structure Job where
  L : ℕ
  col : ℕ
  us : List SUnit

/-- **runStages over layers of jobs.**  The layers of the builder state s from `first` on hold exactly the units of the jobs J, each
layer the jobs placed in it; the jobs' columns are distinct and held 0 before; every unit of a job writes only its own column; and
every job adds σ(its column) 2^-14 to its column at every assignment v that agrees with σ on all columns not written in its layer or
a later one (the job reads only such columns: its inputs are reading columns or columns of jobs in earlier layers).  Then after n
layers every column written by a job of the layers first .. first + n - 1 holds σ, and every other column its value before. -/
theorem runStages_jobs (sig anchor first K : ℕ) (s : BState) (val σ : ℕ → ℤ) (J : List Job)
    (hlayers : ∀ L, first ≤ L → L < first + K → unitsAt s L = (J.filter (fun j => decide (j.L = L))).flatMap (·.us))
    (hfirst : ∀ j ∈ J, first ≤ j.L)
    (hcols : (J.map (·.col)).Nodup)
    (hout : ∀ c, (∀ j ∈ J, j.col ≠ c) → σ c = val c)
    (hfresh : ∀ j ∈ J, val j.col = 0)
    (hdown : ∀ j ∈ J, ∀ u ∈ j.us, ∀ ch, ch ≠ j.col → u.down.lookup ch = none)
    (hjob : ∀ j ∈ J, ∀ v : ℕ → ℤ, (∀ c, (∀ j' ∈ J, j'.col = c → j'.L < j.L) → v c = σ c) →
      (j.us.map fun u => SUnit.contrib sig anchor u v j.col).sum = (σ j.col : ℚ) * pow2 CODE_EXP) :
    ∀ n, n ≤ K → ∀ c, runStages sig anchor s first val n c = if (∃ j ∈ J, j.col = c ∧ j.L < first + n) then σ c else val c := by
  -- the job of a column is unique
  have huniq : ∀ j ∈ J, ∀ j' ∈ J, j.col = j'.col → j = j' := by
    intro j hj j' hj' hc
    exact (List.inj_on_of_nodup_map hcols) hj hj' hc
  intro n
  induction n with
  | zero =>
    intro _ c
    have hno : ¬ ∃ j ∈ J, j.col = c ∧ j.L < first + 0 := by
      rintro ⟨j, hj, _, hlt⟩
      have := hfirst j hj
      omega
    rw [if_neg hno]
    rfl
  | succ n ih' =>
    intro hnK c
    have ih := ih' (by omega)
    -- the values before layer first + n agree with σ on every column not written in that layer or a later one
    have hagree : ∀ c', (∀ j' ∈ J, j'.col = c' → j'.L < first + n) → runStages sig anchor s first val n c' = σ c' := by
      intro c' hc'
      rw [ih c']
      by_cases hw : ∃ j ∈ J, j.col = c' ∧ j.L < first + n
      · rw [if_pos hw]
      · rw [if_neg hw]
        symm
        apply hout
        intro j hj hjc
        exact hw ⟨j, hj, hjc, hc' j hj hjc⟩
    have hstep : runStages sig anchor s first val (n + 1) c =
        (stageVal sig anchor (unitsAt s (first + n)) (runStages sig anchor s first val n) c).floor := rfl
    rw [hstep]
    unfold stageVal
    by_cases hc : ∃ j ∈ J, j.col = c ∧ j.L = first + n
    · -- c is the column of the job j0 of this layer
      obtain ⟨j0, hj0, hj0c, hj0L⟩ := hc
      have hsum : ((unitsAt s (first + n)).map fun u => SUnit.contrib sig anchor u (runStages sig anchor s first val n) c).sum =
          (σ c : ℚ) * pow2 CODE_EXP := by
        have hrest : ∀ j ∈ J.filter (fun j => decide (j.L = first + n)), j ≠ j0 →
            (j.us.map fun u => SUnit.contrib sig anchor u (runStages sig anchor s first val n) c).sum = 0 := by
          intro j hj hne
          have hjJ : j ∈ J := (List.mem_filter.mp hj).1
          apply List.sum_eq_zero
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨u, hu, rfl⟩ := hx
          apply contrib_none
          apply hdown j hjJ u hu
          intro hcj
          apply hne
          exact huniq j hjJ j0 hj0 (by rw [← hcj, hj0c])
        have hj0f : j0 ∈ J.filter (fun j => decide (j.L = first + n)) := List.mem_filter.mpr ⟨hj0, by simp [hj0L]⟩
        have hnd : (J.filter (fun j => decide (j.L = first + n))).Nodup :=
          List.Nodup.filter _ (List.Nodup.of_map _ hcols)
        have hj0sum : (j0.us.map fun u => SUnit.contrib sig anchor u (runStages sig anchor s first val n) c).sum =
            (σ c : ℚ) * pow2 CODE_EXP := by
          rw [← hj0c]
          apply hjob j0 hj0
          intro c' hc'
          apply hagree c'
          intro j' hj' hj'c
          have := hc' j' hj' hj'c
          omega
        rw [hlayers (first + n) (by omega) (by omega), sum_map_flatMap, sum_map_single _ _ j0 hnd hj0f hrest]
        exact hj0sum
      rw [hsum]
      -- the column held 0 before its layer
      have hv0 : runStages sig anchor s first val n c = 0 := by
        rw [ih c]
        have hno : ¬ ∃ j ∈ J, j.col = c ∧ j.L < first + n := by
          rintro ⟨j, hj, hjc, hlt⟩
          have := huniq j hj j0 hj0 (by rw [hjc, hj0c])
          subst this
          omega
        rw [if_neg hno, ← hj0c]
        exact hfresh j0 hj0
      have hyes : ∃ j ∈ J, j.col = c ∧ j.L < first + (n + 1) := ⟨j0, hj0, hj0c, by omega⟩
      rw [if_pos hyes, hv0]
      have h14 : pow2 CODE_EXP * 16384 = 1 := by norm_num [pow2, CODE_EXP]
      have e : ((0 : ℤ) : ℚ) + (σ c : ℚ) * pow2 CODE_EXP * 16384 = ((σ c : ℤ) : ℚ) := by
        rw [mul_assoc, h14]
        push_cast
        ring
      rw [e]
      exact Rat.floor_intCast (σ c)
    · -- no job of this layer writes c
      have hsum : ((unitsAt s (first + n)).map fun u => SUnit.contrib sig anchor u (runStages sig anchor s first val n) c).sum =
          0 := by
        rw [hlayers (first + n) (by omega) (by omega), sum_map_flatMap]
        apply List.sum_eq_zero
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        obtain ⟨hjJ, hjL⟩ := List.mem_filter.mp hj
        apply List.sum_eq_zero
        intro y hy
        rw [List.mem_map] at hy
        obtain ⟨u, hu, rfl⟩ := hy
        apply contrib_none
        apply hdown j hjJ u hu
        intro hcj
        exact hc ⟨j, hjJ, hcj.symm, by simpa using hjL⟩
      rw [hsum, zero_mul, add_zero, Rat.floor_intCast, ih c]
      have hiff : (∃ j ∈ J, j.col = c ∧ j.L < first + n) ↔ (∃ j ∈ J, j.col = c ∧ j.L < first + (n + 1)) := by
        constructor
        · rintro ⟨j, hj, hjc, hlt⟩; exact ⟨j, hj, hjc, by omega⟩
        · rintro ⟨j, hj, hjc, hlt⟩
          refine ⟨j, hj, hjc, ?_⟩
          by_contra hge
          exact hc ⟨j, hj, hjc, by omega⟩
      by_cases hw : ∃ j ∈ J, j.col = c ∧ j.L < first + n
      · rw [if_pos hw, if_pos (hiff.mp hw)]
      · rw [if_neg hw, if_neg (fun h => hw (hiff.mpr h))]

/-! ## What placeJobs puts into the layers -/

/-- `placeJobs` as a recursion over the jobs (the same steps in the same order) -/
def placeJobsFrom (C : Ctx) : ℕ → ℕ → List (List SUnit) → BM ℕ
  | _, last, [] => pure last
  | L, last, units :: rest => do
    if units.length > C.upl then throw "one evaluation needs more units than a layer has"
    let s ← get
    let L' := if C.upl - (unitsAt s L).length < units.length then L + 1 else L
    addUnits L' units
    placeJobsFrom C L' (max last L') rest

/-- the recursion of VC.Compile (`placeJobsRec`) and this one take the same steps -/
theorem placeJobsRec_eq (C : Ctx) : ∀ (jobs : List (List SUnit)) (L last : ℕ),
    placeJobsRec C L last jobs = placeJobsFrom C L last jobs
  | [], _, _ => rfl
  | units :: rest, L, last => by
    have ih := placeJobsRec_eq C rest
    first
      | (simp only [placeJobsRec, placeJobsFrom, ih]; done)
      | (unfold placeJobsRec placeJobsFrom; simp only [ih]; done)
      | (rw [placeJobsRec, placeJobsFrom]; simp only [ih])

theorem placeJobs_eq (C : Ctx) (start : ℕ) (jobs : List (List SUnit)) :
    placeJobs C start jobs = placeJobsFrom C start start jobs :=
  placeJobsRec_eq C jobs start start

theorem lookup_map_upd {β : Type} (L : ℕ) (f : β → β) : ∀ (ls : List (ℕ × β)) (L' : ℕ),
    (ls.map fun e => if e.1 == L then (L, f e.2) else e).lookup L' =
      if L' = L then (ls.lookup L').map f else ls.lookup L'
  | [], L' => by split <;> rfl
  | (k, v) :: rest, L' => by
    have ih := lookup_map_upd L f rest L'
    simp only [List.map_cons]
    split
    · rename_i hkL
      have hk : k = L := by simpa using hkL
      rw [List.lookup_cons, List.lookup_cons]
      by_cases hL : L' = L
      · have hb1 : (L' == L) = true := by simp [hL]
        have hb2 : (L' == k) = true := by simp [hL, hk]
        rw [hb1, hb2, if_pos hL]
        all_goals rfl
      · have hb1 : (L' == L) = false := by simp [hL]
        have hb2 : (L' == k) = false := by simp [hk, hL]
        rw [hb1, hb2, if_neg hL]
        exact ih.trans (if_neg hL)
    · rename_i hkL
      have hk : ¬ k = L := by simpa using hkL
      rw [List.lookup_cons, List.lookup_cons]
      by_cases hL : L' = k
      · have hb : (L' == k) = true := by simp [hL]
        have hLL : ¬ L' = L := by rw [hL]; exact hk
        rw [hb, if_neg hLL]
      · have hb : (L' == k) = false := by simp [hL]
        rw [hb]
        exact ih

/-- the builder state after `addUnits L us`: us appended to the entry of layer L, a new entry at the end if there is none -/
def addLayer (s : BState) (L : ℕ) (us : List SUnit) : BState :=
  let ls := if s.layers.any (fun e => e.1 == L) then s.layers.map (fun e => if e.1 == L then (L, e.2 ++ us) else e)
    else s.layers ++ [(L, us)]
  { s with layers := ls }

theorem addUnits_run (L : ℕ) (us : List SUnit) (s : BState) : (addUnits L us).run s = .ok ((), addLayer s L us) := rfl

theorem addLayer_used (s : BState) (L : ℕ) (us : List SUnit) : (addLayer s L us).used = s.used := rfl
theorem addLayer_codeMax (s : BState) (L : ℕ) (us : List SUnit) : (addLayer s L us).codeMax = s.codeMax := rfl

/-- the layer contents after `addUnits L us`: us appended to layer L, every other layer unchanged -/
theorem unitsAt_addLayer (s : BState) (L : ℕ) (us : List SUnit) (L' : ℕ) :
    unitsAt (addLayer s L us) L' = if L' = L then unitsAt s L' ++ us else unitsAt s L' := by
  unfold unitsAt addLayer
  dsimp only
  by_cases hany : (s.layers.any fun e => e.1 == L) = true
  · rw [if_pos hany, lookup_map_upd L (· ++ us) s.layers L']
    by_cases hL : L' = L
    · subst hL
      rw [if_pos rfl, if_pos rfl]
      have hs : (s.layers.lookup L').isSome := by
        rw [List.lookup_isSome_iff]
        obtain ⟨e, he, heq⟩ := List.any_eq_true.mp hany
        exact ⟨e, he, beq_iff_eq.mpr (beq_iff_eq.mp heq).symm⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      rw [hv]
      rfl
    · rw [if_neg hL, if_neg hL]
  · rw [if_neg hany, List.lookup_append]
    by_cases hL : L' = L
    · subst hL
      have hn : s.layers.lookup L' = none := by
        rw [List.lookup_eq_none_iff]
        intro p hp
        have h1 : ¬ p.1 = L' := fun h => hany (List.any_eq_true.mpr ⟨p, hp, by simp [h]⟩)
        rw [bne_iff_ne]
        exact fun h => h1 h.symm
      rw [hn, if_pos rfl]
      simp
    · rw [if_neg hL]
      have hn : [(L, us)].lookup L' = none := by simp [hL]
      rw [hn, Option.or_none]

/-- a step of a computation in the builder monad that succeeds: its first part succeeds, and the rest runs from its state -/
theorem bind_run_ok {α β : Type} (x : BM α) (f : α → BM β) (s : BState) (b : β) (s' : BState)
    (h : (x >>= f).run s = .ok (b, s')) : ∃ a s1, x.run s = .ok (a, s1) ∧ (f a).run s1 = .ok (b, s') := by
  have e : (x >>= f).run s = (do let p ← x.run s; (f p.1).run p.2) := rfl
  rw [e] at h
  cases hx : x.run s with
  | error err => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

/-- **(placeJobs) every job goes to one layer between the start and the returned last layer, in order; nothing else changes** -/
theorem placeJobsFrom_spec (C : Ctx) : ∀ (jobs : List (List SUnit)) (L last : ℕ) (s s' : BState) (r : ℕ),
    (placeJobsFrom C L last jobs).run s = .ok (r, s') →
    ∃ Ls : List ℕ, Ls.length = jobs.length ∧ (∀ L'' ∈ Ls, L ≤ L'' ∧ L'' ≤ r) ∧ last ≤ r ∧
      (∀ L', unitsAt s' L' = unitsAt s L' ++ ((Ls.zip jobs).filter (fun e => decide (e.1 = L'))).flatMap (·.2)) ∧
      s'.used = s.used ∧ s'.codeMax = s.codeMax
  | [], L, last, s, s', r, h => by
    have e : (placeJobsFrom C L last []).run s = .ok (last, s) := rfl
    rw [e] at h
    cases h
    exact ⟨[], rfl, by simp, le_refl _, by simp, rfl, rfl⟩
  | units :: rest, L, last, s, s', r, h => by
    by_cases hu : units.length > C.upl
    · have e : (placeJobsFrom C L last (units :: rest)).run s =
          .error "one evaluation needs more units than a layer has" := by
        simp only [placeJobsFrom, hu, if_true]
        rfl
      rw [e] at h
      cases h
    · have e : (placeJobsFrom C L last (units :: rest)).run s =
          (placeJobsFrom C (if C.upl - (unitsAt s L).length < units.length then L + 1 else L)
            (max last (if C.upl - (unitsAt s L).length < units.length then L + 1 else L)) rest).run
            (addLayer s (if C.upl - (unitsAt s L).length < units.length then L + 1 else L) units) := by
        simp only [placeJobsFrom, hu, if_false]
        rfl
      rw [e] at h
      obtain ⟨Ls, hlen, hrange, hlast, hunits, hused, hcm⟩ := placeJobsFrom_spec C rest _ _ _ s' r h
      have hLL' : L ≤ (if C.upl - (unitsAt s L).length < units.length then L + 1 else L) := by
        split <;> omega
      refine ⟨(if C.upl - (unitsAt s L).length < units.length then L + 1 else L) :: Ls, by simp [hlen], ?_, ?_, ?_, ?_, ?_⟩
      · intro L'' hL''
        simp only [List.mem_cons] at hL''
        rcases hL'' with h0 | hL''
        · rw [h0]
          exact ⟨hLL', le_trans (le_max_right _ _) hlast⟩
        · have := hrange L'' hL''
          exact ⟨le_trans hLL' this.1, this.2⟩
      · exact le_trans (le_max_left _ _) hlast
      · intro L0
        rw [hunits L0, unitsAt_addLayer]
        simp only [List.zip_cons_cons, List.filter_cons]
        by_cases h0 : L0 = (if C.upl - (unitsAt s L).length < units.length then L + 1 else L)
        · rw [if_pos h0, if_pos (by simp [h0])]
          simp
        · rw [if_neg h0, if_neg (by simp [Ne.symm h0])]
      · rw [hused]; rfl
      · rw [hcm]; rfl

/-! ## The primitives of the builder monad -/

theorem get_run (s : BState) : (get : BM BState).run s = .ok (s, s) := rfl

theorem liftE_run_ok {α : Type} (e : Except String α) (s s' : BState) (a : α) (h : (liftE e).run s = .ok (a, s')) :
    e = .ok a ∧ s' = s := by
  have e1 : (liftE e).run s = (do let x ← e; pure (x, s)) := rfl
  rw [e1] at h
  cases he : e with
  | error err => rw [he] at h; cases h
  | ok x =>
    rw [he] at h
    change Except.ok (x, s) = Except.ok (a, s') at h
    cases h
    exact ⟨rfl, rfl⟩

/-- `take`: the first n free columns of the pool, recorded as used; nothing else changes -/
theorem take_run_ok (C : Ctx) (n : ℕ) (s s' : BState) (got : List ℕ) (h : (take C n).run s = .ok (got, s')) :
    got = (C.pool.filter fun c => !(s.used.contains c)).take n ∧ s' = { s with used := s.used ++ got } ∧
      n ≤ (C.pool.filter fun c => !(s.used.contains c)).length := by
  unfold take at h
  obtain ⟨a, s1, h1, h2⟩ := bind_run_ok _ _ _ _ _ h
  rw [get_run] at h1
  cases h1
  dsimp only at h2
  split at h2
  · cases h2
  · rename_i hlt
    cases h2
    exact ⟨rfl, rfl, Nat.le_of_not_lt hlt⟩

/-- `take C 1`: one column of the pool that is not used yet -/
theorem take1_run_ok (C : Ctx) (s s' : BState) (got : List ℕ) (h : (take C 1).run s = .ok (got, s')) :
    ∃ col, got = [col] ∧ col ∈ C.pool ∧ col ∉ s.used ∧ s' = { s with used := s.used ++ [col] } := by
  obtain ⟨hg, hs, hn⟩ := take_run_ok C 1 s s' got h
  cases hf : C.pool.filter (fun c => !(s.used.contains c)) with
  | nil => rw [hf] at hn; simp at hn
  | cons col rest =>
    have hmem : col ∈ C.pool.filter (fun c => !(s.used.contains c)) := by rw [hf]; simp
    rw [List.mem_filter] at hmem
    have hgot : got = [col] := by rw [hg, hf]; rfl
    refine ⟨col, hgot, hmem.1, ?_, by rw [hs, hgot]⟩
    intro hu
    have := hmem.2
    simp [hu] at this

/-- `storedB`: the stored form of the column; the used columns and the layers do not change -/
theorem storedB_run_ok (col : ℕ) (lo hi : ℤ) (s s' : BState) (L : Lin) (h : (storedB col lo hi).run s = .ok (L, s')) :
    L = Lin.stored col CODE_EXP lo hi ∧ s'.used = s.used ∧ s'.layers = s.layers := by
  unfold storedB setMax at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-! ## runStages from a later layer on -/

/-- running n + k layers is running k layers from the values after n -/
theorem runStages_shift (sig anchor : ℕ) (s : BState) (first : ℕ) (val : ℕ → ℤ) (n : ℕ) : ∀ k,
    runStages sig anchor s first val (n + k) = runStages sig anchor s (first + n) (runStages sig anchor s first val n) k
  | 0 => rfl
  | k + 1 => by
    funext c
    have e1 : runStages sig anchor s first val (n + (k + 1)) c =
        (stageVal sig anchor (unitsAt s (first + (n + k))) (runStages sig anchor s first val (n + k)) c).floor := rfl
    have e2 : runStages sig anchor s (first + n) (runStages sig anchor s first val n) (k + 1) c =
        (stageVal sig anchor (unitsAt s (first + n + k))
          (runStages sig anchor s (first + n) (runStages sig anchor s first val n) k) c).floor := rfl
    rw [e1, e2, runStages_shift sig anchor s first val n k, Nat.add_assoc]

/-- **one level of jobs**: the jobs J stand in the layers first + n .. first + n' - 1 (and only they), their columns are distinct and
hold 0 after n layers, every unit writes only its job's column, and each job adds τ(its column) 2^-14 at every assignment that
agrees with the values after n layers outside the columns of J.  Then after n' layers the columns of J hold τ and every other
column its value after n layers. -/
theorem runStages_level (sig anchor first : ℕ) (s : BState) (val : ℕ → ℤ) (n k : ℕ) (J : List Job) (τ : ℕ → ℤ)
    (hlayers : ∀ L, first + n ≤ L → L < first + n + k → unitsAt s L = (J.filter (fun j => decide (j.L = L))).flatMap (·.us))
    (hJL : ∀ j ∈ J, first + n ≤ j.L ∧ j.L < first + n + k)
    (hcols : (J.map (·.col)).Nodup)
    (hv0 : ∀ j ∈ J, runStages sig anchor s first val n j.col = 0)
    (hdown : ∀ j ∈ J, ∀ u ∈ j.us, ∀ ch, ch ≠ j.col → u.down.lookup ch = none)
    (hjob : ∀ j ∈ J, ∀ v : ℕ → ℤ, (∀ c, (∀ j' ∈ J, j'.col ≠ c) → v c = runStages sig anchor s first val n c) →
      (j.us.map fun u => SUnit.contrib sig anchor u v j.col).sum = (τ j.col : ℚ) * pow2 CODE_EXP) :
    ∀ c, runStages sig anchor s first val (n + k) c =
      if ∃ j ∈ J, j.col = c then τ c else runStages sig anchor s first val n c := by
  intro c
  rw [runStages_shift]
  let v0 := runStages sig anchor s first val n
  let σ : ℕ → ℤ := fun c => if ∃ j ∈ J, j.col = c then τ c else v0 c
  -- the layers of the level as seen from layer first + n
  have key := runStages_jobs sig anchor (first + n) k s v0 σ J hlayers
    (fun j hj => (hJL j hj).1) hcols
    (fun c hc => by
      show (if ∃ j ∈ J, j.col = c then τ c else v0 c) = v0 c
      rw [if_neg]
      rintro ⟨j, hj, hjc⟩
      exact hc j hj hjc)
    hv0 hdown
    (fun j hj v hv => by
      have h1 : σ j.col = τ j.col := by
        show (if ∃ j' ∈ J, j'.col = j.col then τ j.col else v0 j.col) = τ j.col
        rw [if_pos ⟨j, hj, rfl⟩]
      rw [h1]
      apply hjob j hj v
      intro c hc
      have h2 := hv c (fun j' hj' hjc => absurd hjc (hc j' hj'))
      rw [h2]
      show (if ∃ j ∈ J, j.col = c then τ c else v0 c) = v0 c
      rw [if_neg]
      rintro ⟨j', hj', hjc⟩
      exact hc j' hj' hjc)
  rw [key k (le_refl k) c]
  by_cases hw : ∃ j ∈ J, j.col = c
  · obtain ⟨j, hj, hjc⟩ := hw
    rw [if_pos ⟨j, hj, hjc, (hJL j hj).2⟩, if_pos ⟨j, hj, hjc⟩]
    show (if ∃ j ∈ J, j.col = c then τ c else v0 c) = τ c
    rw [if_pos ⟨j, hj, hjc⟩]
  · rw [if_neg (fun ⟨j, hj, hjc, _⟩ => hw ⟨j, hj, hjc⟩), if_neg hw]

/-! ## Every unit of an evaluation writes only its output column -/

theorem except_bind_ok {ε α β : Type} (x : Except ε α) (f : α → Except ε β) (b : β) (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

theorem except_map_ok {ε α β : Type} (f : α → β) (x : Except ε α) (b : β) (h : (f <$> x) = .ok b) :
    ∃ a, x = .ok a ∧ b = f a := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a =>
    rw [hx] at h
    change Except.ok (f a) = Except.ok b at h
    cases h
    exact ⟨a, rfl, rfl⟩

/-- every element of a successful `mapM` in `Except` is the image of an element of the list -/
theorem mapM_ok_mem {ε α β : Type} (f : α → Except ε β) : ∀ (l : List α) (l' : List β), l.mapM f = .ok l' →
    ∀ y ∈ l', ∃ x ∈ l, f x = .ok y
  | [], l', h => by
    rw [List.mapM_nil] at h
    cases h
    intro y hy
    simp at hy
  | x :: xs, l', h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h2⟩ := except_bind_ok _ _ _ h
    obtain ⟨bs, hbs, h3⟩ := except_bind_ok _ _ _ h2
    cases h3
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨x, by simp, hb⟩
    · obtain ⟨x', hx', hf⟩ := mapM_ok_mem f xs bs hbs y hy
      exact ⟨x', List.mem_cons.mpr (Or.inr hx'), hf⟩

/-- `mkUnit` keeps the down column it is given -/
theorem mkUnit_down (C : Ctx) (g u : Lin) (down : List (ℕ × ℚ)) (unit : SUnit) (h : mkUnit C g u down = .ok unit) :
    unit.down = down := by
  unfold mkUnit at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

theorem evalConst_down (C : Ctx) (z : Lin) (g : List ℤ) (outCol : ℕ) (downW : ℚ) (xs : List ℕ) (us : List SUnit)
    (h : evalConst C z g outCol downW xs = .ok us) : ∀ u ∈ us, ∃ w, u.down = [(outCol, w)] := by
  unfold evalConst at h
  obtain ⟨c0, hc0, h2⟩ := except_bind_ok _ _ _ h
  obtain ⟨rs, hrs, h3⟩ := except_bind_ok _ _ _ h2
  cases h3
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨part, _, hpart⟩ := mapM_ok_mem _ _ _ hc0 u hu
    exact ⟨_, mkUnit_down _ _ _ _ _ hpart⟩
  · obtain ⟨l, hl, hul⟩ := List.mem_flatten.mp hu
    obtain ⟨x, _, hx⟩ := mapM_ok_mem _ _ _ hrs l hl
    obtain ⟨part, _, hpart⟩ := mapM_ok_mem _ _ _ hx u hul
    exact ⟨_, mkUnit_down _ _ _ _ _ hpart⟩

theorem evalForms_down (C : Ctx) (z : Lin) (table : List Lin) (outCol : ℕ) (downW : ℚ) (xs : List ℕ) (zh : ℤ)
    (us : List SUnit) (h : evalForms C z table outCol downW xs zh = .ok us) : ∀ u ∈ us, ∃ w, u.down = [(outCol, w)] := by
  unfold evalForms at h
  dsimp only at h
  split at h
  · obtain ⟨c0, hc0, h2⟩ := except_bind_ok _ _ _ h
    cases hc0
    obtain ⟨rs, hrs, h3⟩ := except_bind_ok _ _ _ h2
    cases h3
    intro u hu
    rw [List.nil_append] at hu
    obtain ⟨l, hl, hul⟩ := List.mem_flatten.mp hu
    obtain ⟨x, _, hx⟩ := mapM_ok_mem _ _ _ hrs l hl
    obtain ⟨parts, _, hp⟩ := except_bind_ok _ _ _ hx
    obtain ⟨p, _, hpu⟩ := mapM_ok_mem _ _ _ hp u hul
    exact ⟨_, mkUnit_down _ _ _ _ _ hpu⟩
  · obtain ⟨c0, hc0, h2⟩ := except_bind_ok _ _ _ h
    obtain ⟨a, ha, hc⟩ := except_map_ok _ _ _ hc0
    obtain ⟨rs, hrs, h3⟩ := except_bind_ok _ _ _ h2
    cases h3
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · rw [hc] at hu
      simp only [List.mem_singleton] at hu
      rw [hu]
      exact ⟨_, mkUnit_down _ _ _ _ _ ha⟩
    · obtain ⟨l, hl, hul⟩ := List.mem_flatten.mp hu
      obtain ⟨x, _, hx⟩ := mapM_ok_mem _ _ _ hrs l hl
      obtain ⟨parts, _, hp⟩ := except_bind_ok _ _ _ hx
      obtain ⟨p, _, hpu⟩ := mapM_ok_mem _ _ _ hp u hul
      exact ⟨_, mkUnit_down _ _ _ _ _ hpu⟩

/-- **every unit that `evaluate` makes writes only its output column** -/
theorem evaluate_down' (C : Ctx) (z : Lin) (table : List Lin) (outCol : ℕ) (e : ℤ) (us : List SUnit)
    (h : evaluate C z table outCol e = .ok us) : ∀ u ∈ us, ∀ ch, ch ≠ outCol → u.down.lookup ch = none := by
  have hw : ∀ u ∈ us, ∃ w, u.down = [(outCol, w)] := by
    unfold evaluate at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · exact evalConst_down _ _ _ _ _ _ _ h
        · exact evalForms_down _ _ _ _ _ _ _ _ h
  intro u hu ch hch
  obtain ⟨w, hwd⟩ := hw u hu
  rw [hwd]
  have hb : (ch == outCol) = false := by simp [hch]
  simp [List.lookup, hb]

/-! ## One level of jobs placed by placeJobs -/

/-- the jobs of a level: placed in the layers Ls, writing the columns cols, with the units of jobs -/
def jobsOf (Ls cols : List ℕ) (jobs : List (List SUnit)) : List Job :=
  (Ls.zip (cols.zip jobs)).map fun t => ⟨t.1, t.2.1, t.2.2⟩

theorem jobsOf_filter_flatMap : ∀ (Ls cols : List ℕ) (jobs : List (List SUnit)) (L : ℕ),
    Ls.length = jobs.length → cols.length = jobs.length →
    ((jobsOf Ls cols jobs).filter (fun j => decide (j.L = L))).flatMap (·.us) =
      ((Ls.zip jobs).filter (fun e => decide (e.1 = L))).flatMap (·.2)
  | [], _, [], _, _, _ => rfl
  | [], _, _ :: _, _, h1, _ => by simp at h1
  | _ :: _, _, [], _, h1, _ => by simp at h1
  | _ :: _, [], _ :: _, _, _, h2 => by simp at h2
  | L0 :: Ls, c :: cols, us :: jobs, L, h1, h2 => by
    have ih := jobsOf_filter_flatMap Ls cols jobs L (by simpa using h1) (by simpa using h2)
    unfold jobsOf at ih ⊢
    simp only [List.zip_cons_cons, List.map_cons, List.filter_cons]
    by_cases hL : L0 = L
    · rw [if_pos (by simp [hL]), if_pos (by simp [hL]), List.flatMap_cons, List.flatMap_cons, ih]
    · rw [if_neg (by simp [hL]), if_neg (by simp [hL]), ih]

theorem jobsOf_cols (Ls cols : List ℕ) (jobs : List (List SUnit)) (h1 : Ls.length = jobs.length)
    (h2 : cols.length = jobs.length) : (jobsOf Ls cols jobs).map (·.col) = cols := by
  unfold jobsOf
  rw [List.map_map]
  have e : ((fun j : Job => j.col) ∘ fun t : ℕ × ℕ × List SUnit => (⟨t.1, t.2.1, t.2.2⟩ : Job)) =
      Prod.fst ∘ Prod.snd := rfl
  rw [e, ← List.map_map, List.map_snd_zip (by rw [List.length_zip]; omega), List.map_fst_zip (by omega)]

theorem mem_jobsOf (Ls cols : List ℕ) (jobs : List (List SUnit)) (j : Job) (hj : j ∈ jobsOf Ls cols jobs) :
    j.L ∈ Ls ∧ (j.col, j.us) ∈ cols.zip jobs := by
  unfold jobsOf at hj
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hj
  exact ⟨(List.of_mem_zip ht).1, (List.of_mem_zip ht).2⟩

/-- **a level of jobs placed by `placeJobs` from layer `start` on**: if the layers from `start` on were empty before, nothing later
changes the layers up to the returned last layer, the columns are distinct and hold 0 after the layers before `start`, every unit of
a job writes only its column, and every job adds τ(its column) 2^-14 at every assignment that agrees with the values before `start`
outside the level's columns: then after the layers up to `last` the level's columns hold τ and every other column its value before
`start` -/
theorem level_sem (sig anchor first : ℕ) (C : Ctx) (val : ℕ → ℤ) (start : ℕ) (hstart : first ≤ start)
    (jobs : List (List SUnit)) (cols : List ℕ) (hlen : cols.length = jobs.length) (s1 s2 s : BState) (last : ℕ)
    (hp : (placeJobs C start jobs).run s1 = .ok (last, s2))
    (hempty : ∀ L, start ≤ L → unitsAt s1 L = [])
    (hkeep : ∀ L, L ≤ last → unitsAt s L = unitsAt s2 L)
    (hnd : cols.Nodup)
    (hfresh : ∀ c ∈ cols, runStages sig anchor s first val (start - first) c = 0)
    (hdown : ∀ cu ∈ cols.zip jobs, ∀ u ∈ cu.2, ∀ ch, ch ≠ cu.1 → u.down.lookup ch = none)
    (τ : ℕ → ℤ)
    (hjob : ∀ cu ∈ cols.zip jobs, ∀ v : ℕ → ℤ, (∀ c, c ∉ cols → v c = runStages sig anchor s first val (start - first) c) →
      (cu.2.map fun u => SUnit.contrib sig anchor u v cu.1).sum = (τ cu.1 : ℚ) * pow2 CODE_EXP) :
    start ≤ last ∧ ∀ c, runStages sig anchor s first val (last + 1 - first) c =
      if c ∈ cols then τ c else runStages sig anchor s first val (start - first) c := by
  rw [placeJobs_eq] at hp
  obtain ⟨Ls, hLlen, hrange, hlast, hunits, _, _⟩ := placeJobsFrom_spec C jobs start start s1 s2 last hp
  have hsl : start ≤ last := hlast
  refine ⟨hsl, ?_⟩
  let J := jobsOf Ls cols jobs
  have hJcols : J.map (·.col) = cols := jobsOf_cols Ls cols jobs hLlen hlen
  have hmemJ : ∀ c, (∃ j ∈ J, j.col = c) ↔ c ∈ cols := by
    intro c
    rw [← hJcols, List.mem_map]
  have key := runStages_level sig anchor first s val (start - first) (last + 1 - start) J τ
    (fun L hL1 hL2 => by
      rw [hkeep L (by omega), hunits L, hempty L (by omega), List.nil_append]
      exact (jobsOf_filter_flatMap Ls cols jobs L hLlen hlen).symm)
    (fun j hj => by
      have := hrange j.L (mem_jobsOf Ls cols jobs j hj).1
      omega)
    (by rw [hJcols]; exact hnd)
    (fun j hj => hfresh j.col ((hmemJ j.col).mp ⟨j, hj, rfl⟩))
    (fun j hj => hdown (j.col, j.us) (mem_jobsOf Ls cols jobs j hj).2)
    (fun j hj v hv => by
      apply hjob (j.col, j.us) (mem_jobsOf Ls cols jobs j hj).2 v
      intro c hc
      apply hv c
      intro j' hj' hjc
      exact hc ((hmemJ c).mp ⟨j', hj', hjc⟩))
  intro c
  have e : last + 1 - first = (start - first) + (last + 1 - start) := by omega
  rw [e, key c]
  by_cases hc : c ∈ cols
  · rw [if_pos ((hmemJ c).mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc ((hmemJ c).mp h)), if_neg hc]

end VC.TB
