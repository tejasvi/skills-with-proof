/-
VC.TemplateBJobsFacts: what the jobs of a Template B build (`TBJobs`) give stage after stage at a mark: the whole numbers after n
layers (`tbj_run`, `tbj_agree`), every layer adds exactly the change of the state (`tbj_step`), changes only fresh pool columns of
the build into values in [0, 256) (`tbj_change`), every value is at most 255 in size (`tbj_range`), the squares add up to at most the
mark's squares plus the recorded largest values (`tbj_sq`), and with the bf16 bridge (`EvalUnitsB`) every unit meets M2, adds whole
multiples of 2^-14 and stays within the 24-bit budget (`tbj_units`).
-/
import VC.TemplateBJobs

namespace VC.TB

open VC

variable {C : Ctx} {s : BState} {first layer : ℕ} {val σ : ℕ → ℤ} {J : List (Job × Lin × List ℤ)}

theorem tbj_nodup1 (hJ : TBJobs C s first layer val J σ) : (J.map (·.1)).Nodup :=
  List.Nodup.of_map (·.col) (by rw [List.map_map]; exact hJ.cols)

theorem tbj_inj (hJ : TBJobs C s first layer val J σ) {x y : Job × Lin × List ℤ} (hx : x ∈ J) (hy : y ∈ J)
    (h : x.1.col = y.1.col) : x = y :=
  (List.inj_on_of_nodup_map hJ.cols) hx hy h

/-- **the whole numbers after n layers**: σ on the columns of the jobs of the layers so far, the mark's values elsewhere -/
theorem tbj_run (hJ : TBJobs C s first layer val J σ) (hpool0 : ∀ c ∈ C.pool, val c = 0) :
    ∀ n, n ≤ layer - first → ∀ c, runStages C.sig C.anchor s first val n c =
      if (∃ x ∈ J, x.1.col = c ∧ x.1.L < first + n) then σ c else val c := by
  intro n hn c
  have h := runStages_jobs C.sig C.anchor first (layer - first) s val σ (J.map (·.1))
    (fun L _ _ => hJ.layers L)
    (fun j hj => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj; exact hJ.lo x hx)
    (by rw [List.map_map]; exact hJ.cols)
    (fun c hc => hJ.out c (fun x hx => hc x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)))
    (fun j hj => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj; exact hpool0 _ (hJ.pool x hx))
    (fun j hj => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
      exact evaluate_down' C _ _ _ _ _ (hJ.eval x hx))
    (fun j hj v hv => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj; exact hJ.job x hx v hv)
    n hn c
  rw [h]
  by_cases hw : ∃ x ∈ J, x.1.col = c ∧ x.1.L < first + n
  · obtain ⟨x, hx, hxc, hxL⟩ := hw
    rw [if_pos ⟨x.1, List.mem_map.mpr ⟨x, hx, rfl⟩, hxc, hxL⟩, if_pos ⟨x, hx, hxc, hxL⟩]
  · rw [if_neg (fun ⟨j, hj, hjc, hjL⟩ => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
      exact hw ⟨x, hx, hjc, hjL⟩), if_neg hw]

/-- **the values after n layers agree with σ below layer first + n** -/
theorem tbj_agree (hJ : TBJobs C s first layer val J σ) (hpool0 : ∀ c ∈ C.pool, val c = 0) :
    ∀ n, n ≤ layer - first → AgreeBefore (J.map (·.1)) σ (first + n) (runStages C.sig C.anchor s first val n) := by
  intro n hn c hc
  rw [tbj_run hJ hpool0 n hn c]
  by_cases hw : ∃ x ∈ J, x.1.col = c
  · obtain ⟨x, hx, hxc⟩ := hw
    rw [if_pos ⟨x, hx, hxc, hc x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩) hxc⟩]
  · rw [if_neg (fun ⟨x, hx, hxc, _⟩ => hw ⟨x, hx, hxc⟩)]
    exact (hJ.out c (fun x hx hxc => hw ⟨x, hx, hxc⟩)).symm

/-- the column of a job holds 0 before the job's layer -/
theorem tbj_before (hJ : TBJobs C s first layer val J σ) (hpool0 : ∀ c ∈ C.pool, val c = 0) {x : Job × Lin × List ℤ}
    (hx : x ∈ J) (k : ℕ) (hk : k ≤ layer - first) (hkx : first + k ≤ x.1.L) :
    runStages C.sig C.anchor s first val k x.1.col = 0 := by
  rw [tbj_run hJ hpool0 k hk, if_neg]
  · exact hpool0 _ (hJ.pool x hx)
  · rintro ⟨y, hy, hyc, hyL⟩
    rw [tbj_inj hJ hy hx hyc] at hyL
    omega

/-- the column of a job holds its value from the layer after the job's on -/
theorem tbj_after (hJ : TBJobs C s first layer val J σ) (hpool0 : ∀ c ∈ C.pool, val c = 0) {x : Job × Lin × List ℤ}
    (hx : x ∈ J) (k : ℕ) (hk : k ≤ layer - first) (hkx : x.1.L < first + k) :
    runStages C.sig C.anchor s first val k x.1.col = σ x.1.col := by
  rw [tbj_run hJ hpool0 k hk, if_pos ⟨x, hx, rfl, hkx⟩]

/-- a state changes only at the column of a job of the layer -/
theorem tbj_change (hJ : TBJobs C s first layer val J σ) (hpool0 : ∀ c ∈ C.pool, val c = 0) :
    ∀ k, k < layer - first → ∀ ch, runStages C.sig C.anchor s first val (k + 1) ch ≠ runStages C.sig C.anchor s first val k ch →
      ∃ x ∈ J, x.1.col = ch ∧ x.1.L = first + k := by
  intro k hk ch hne
  by_contra hno
  apply hne
  rw [tbj_run hJ hpool0 (k + 1) (by omega), tbj_run hJ hpool0 k (by omega)]
  have hiff : (∃ x ∈ J, x.1.col = ch ∧ x.1.L < first + (k + 1)) ↔ (∃ x ∈ J, x.1.col = ch ∧ x.1.L < first + k) := by
    constructor
    · rintro ⟨x, hx, hxc, hxL⟩
      refine ⟨x, hx, hxc, ?_⟩
      by_contra hge
      exact hno ⟨x, hx, hxc, by omega⟩
    · rintro ⟨x, hx, hxc, hxL⟩
      exact ⟨x, hx, hxc, by omega⟩
  by_cases hw : ∃ x ∈ J, x.1.col = ch ∧ x.1.L < first + k
  · rw [if_pos (hiff.mpr hw), if_pos hw]
  · rw [if_neg (fun h => hw (hiff.mp h)), if_neg hw]

/-- the units of a layer, by job -/
theorem tbj_sum_layer (hJ : TBJobs C s first layer val J σ) (L : ℕ) (g : SUnit → ℚ) :
    ((unitsAt s L).map g).sum = (((J.map (·.1)).filter fun j => decide (j.L = L)).map fun j => (j.us.map g).sum).sum := by
  rw [hJ.layers L, sum_map_flatMap]

/-- **every layer adds exactly the change of the state** -/
theorem tbj_step (hJ : TBJobs C s first layer val J σ) (hpool0 : ∀ c ∈ C.pool, val c = 0) :
    ∀ k, k < layer - first → ∀ ch,
      ((unitsAt s (first + k)).map fun u => SUnit.contrib C.sig C.anchor u (runStages C.sig C.anchor s first val k) ch).sum =
        ((runStages C.sig C.anchor s first val (k + 1) ch - runStages C.sig C.anchor s first val k ch : ℤ) : ℚ) *
          pow2 (-14) := by
  intro k hk ch
  rw [tbj_sum_layer hJ (first + k)]
  by_cases hw : ∃ x ∈ J, x.1.col = ch ∧ x.1.L = first + k
  · obtain ⟨x, hx, hxc, hxL⟩ := hw
    have hnd : ((J.map (·.1)).filter fun j => decide (j.L = first + k)).Nodup := List.Nodup.filter _ (tbj_nodup1 hJ)
    rw [sum_map_single _ _ x.1 hnd (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, hx, rfl⟩, by simp [hxL]⟩)]
    · show ((x.1.us.map fun u => SUnit.contrib C.sig C.anchor u (runStages C.sig C.anchor s first val k) ch).sum) = _
      rw [← hxc, hJ.job x hx (runStages C.sig C.anchor s first val k)
          (by rw [hxL]; exact tbj_agree hJ hpool0 k (by omega)),
        tbj_after hJ hpool0 hx (k + 1) (by omega) (by omega), tbj_before hJ hpool0 hx k (by omega) (by omega)]
      simp only [sub_zero, CODE_EXP]
    · intro j hj hne
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hjJ, -⟩ := List.mem_filter.mp hj
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hjJ
      apply contrib_none
      apply evaluate_down' C _ _ _ _ _ (hJ.eval z hz) u hu
      intro hzc
      apply hne
      rw [tbj_inj hJ hz hx (hzc.symm.trans hxc.symm)]
  · have h0 : (((J.map (·.1)).filter fun j => decide (j.L = first + k)).map fun j =>
        (j.us.map fun u => SUnit.contrib C.sig C.anchor u (runStages C.sig C.anchor s first val k) ch).sum).sum = 0 := by
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hjJ, hjL⟩ := List.mem_filter.mp hj
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hjJ
      apply List.sum_eq_zero
      intro y' hy'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy'
      apply contrib_none
      apply evaluate_down' C _ _ _ _ _ (hJ.eval z hz) u hu
      intro hzc
      exact hw ⟨z, hz, hzc.symm, by simpa using hjL⟩
    rw [h0]
    have heq : runStages C.sig C.anchor s first val (k + 1) ch = runStages C.sig C.anchor s first val k ch := by
      by_contra hne
      obtain ⟨x, hx, hxc, hxL⟩ := tbj_change hJ hpool0 k hk ch hne
      exact hw ⟨x, hx, hxc, hxL⟩
    rw [heq, sub_self]
    simp

/-- **a state changes only at a fresh column of a job, into a value in [0, 256)** -/
theorem tbj_fresh (hJ : TBJobs C s first layer val J σ) (hpool0 : ∀ c ∈ C.pool, val c = 0) :
    ∀ k, k < layer - first → ∀ ch, runStages C.sig C.anchor s first val (k + 1) ch ≠ runStages C.sig C.anchor s first val k ch →
      runStages C.sig C.anchor s first val k ch = 0 ∧ ch ∈ C.pool ∧ ch ∈ s.used ∧
      0 ≤ runStages C.sig C.anchor s first val (k + 1) ch ∧ runStages C.sig C.anchor s first val (k + 1) ch < 256 := by
  intro k hk ch hne
  obtain ⟨x, hx, rfl, hxL⟩ := tbj_change hJ hpool0 k hk ch hne
  refine ⟨tbj_before hJ hpool0 hx k (by omega) (by omega), hJ.pool x hx, hJ.used x hx, ?_⟩
  rw [tbj_after hJ hpool0 hx (k + 1) (by omega) (by omega)]
  exact hJ.range x hx

/-- **every value is at most 255 in size** (when the mark's values are 0 or 1) -/
theorem tbj_range (hJ : TBJobs C s first layer val J σ) (hpool0 : ∀ c ∈ C.pool, val c = 0)
    (hzo : ∀ c, val c = 0 ∨ val c = 1) :
    ∀ n, n ≤ layer - first → ∀ c, |runStages C.sig C.anchor s first val n c| ≤ 255 := by
  intro n hn c
  rw [tbj_run hJ hpool0 n hn c]
  split_ifs with hw
  · obtain ⟨x, hx, rfl, -⟩ := hw
    obtain ⟨h1, h2⟩ := hJ.range x hx
    rw [abs_le]
    constructor <;> omega
  · rcases hzo c with h | h <;> rw [h] <;> norm_num

/-! ## The squares -/

theorem sum_toFinset_le_stg {β : Type} [DecidableEq β] (h : β → ℤ) (hh : ∀ b, 0 ≤ h b) :
    ∀ l : List β, ∑ b ∈ l.toFinset, h b ≤ (l.map h).sum
  | [] => by simp
  | a :: l => by
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    have ih := sum_toFinset_le_stg h hh l
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      linarith [hh a]
    · rw [Finset.sum_insert ha]
      linarith

/-- the sum over distinct columns below d of a function that vanishes off a list of distinct columns -/
theorem sum_fin_le_stg (d : ℕ) (cols : List ℕ) (hnd : cols.Nodup) (g : ℕ → ℤ) (hg : ∀ c, 0 ≤ g c) :
    ∑ c : Fin d, (if c.val ∈ cols then g c.val else 0) ≤ (cols.map g).sum := by
  rw [Fin.sum_univ_eq_sum_range (fun c => if c ∈ cols then g c else 0) d, ← Finset.sum_filter,
    ← List.sum_toFinset g hnd]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro c hc
    rw [Finset.mem_filter] at hc
    exact List.mem_toFinset.mpr hc.2
  · intro c _ _
    exact hg c

/-- **the squares of a state**: at most the mark's squares plus the squares of the recorded largest values of the build -/
theorem tbj_sq (hJ : TBJobs C s first layer val J σ) (hpool0 : ∀ c ∈ C.pool, val c = 0) (d : ℕ) :
    ∀ n, n ≤ layer - first → ∑ c : Fin d, (runStages C.sig C.anchor s first val n c.val) ^ 2 ≤
      ∑ c : Fin d, (val c.val) ^ 2 + (((s.codeMax.map fun e => e.2 ^ 2).sum : ℕ) : ℤ) := by
  intro n hn
  -- pointwise
  have hpt : ∀ c : Fin d, (runStages C.sig C.anchor s first val n c.val) ^ 2 ≤ (val c.val) ^ 2 +
      (if c.val ∈ J.map (·.1.col) then (σ c.val) ^ 2 else 0) := by
    intro c
    rw [tbj_run hJ hpool0 n hn c.val]
    split_ifs with hw hm
    · obtain ⟨x, hx, hxc, -⟩ := hw
      rw [← hxc, hpool0 _ (hJ.pool x hx)]
      simp
    · exact absurd (List.mem_map.mpr (by obtain ⟨x, hx, hxc, -⟩ := hw; exact ⟨x, hx, hxc⟩)) hm
    · linarith [sq_nonneg (σ c.val)]
    · linarith
  have h1 := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hpt c
  rw [Finset.sum_add_distrib] at h1
  -- the job columns
  have h2 : ∑ c : Fin d, (if c.val ∈ J.map (·.1.col) then (σ c.val) ^ 2 else 0) ≤
      ((J.map (·.1.col)).map fun c => (σ c) ^ 2).sum :=
    sum_fin_le_stg d (J.map (·.1.col)) hJ.cols (fun c => (σ c) ^ 2) (fun c => sq_nonneg _)
  rw [List.map_map] at h2
  -- every job column has its own recorded largest value
  have hex : ∀ x : Job × Lin × List ℤ, ∃ e : ℕ × ℕ, x ∈ J → e ∈ s.codeMax ∧ e.1 = x.1.col ∧ σ x.1.col ≤ (e.2 : ℤ) := by
    intro x
    by_cases hx : x ∈ J
    · obtain ⟨e, he, he1, he2⟩ := hJ.codeMax x hx
      exact ⟨e, fun _ => ⟨he, he1, he2⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hx⟩
  choose f hf using hex
  have h3 : (J.map ((fun c => (σ c) ^ 2) ∘ (·.1.col))).sum ≤ (J.map fun x => (((f x).2 ^ 2 : ℕ) : ℤ)).sum := by
    apply List.sum_le_sum
    intro x hx
    obtain ⟨-, -, hle⟩ := hf x hx
    obtain ⟨h0, -⟩ := hJ.range x hx
    show (σ x.1.col) ^ 2 ≤ (((f x).2 ^ 2 : ℕ) : ℤ)
    push_cast
    nlinarith
  have hfnd : (J.map f).Nodup := by
    apply List.Nodup.map_on _ (List.Nodup.of_map (·.1.col) hJ.cols)
    intro x hx y hy hxy
    apply tbj_inj hJ hx hy
    rw [← (hf x hx).2.1, ← (hf y hy).2.1, hxy]
  have h4 : (J.map fun x => (((f x).2 ^ 2 : ℕ) : ℤ)).sum ≤ ((s.codeMax.map fun e => e.2 ^ 2).sum : ℕ) := by
    have e1 : (J.map fun x => (((f x).2 ^ 2 : ℕ) : ℤ)) = (J.map f).map fun e => ((e.2 ^ 2 : ℕ) : ℤ) := by
      rw [List.map_map]
      rfl
    rw [e1, ← List.sum_toFinset _ hfnd]
    have e2 : (((s.codeMax.map fun e => e.2 ^ 2).sum : ℕ) : ℤ) = (s.codeMax.map fun e => ((e.2 ^ 2 : ℕ) : ℤ)).sum := by
      simp [Nat.cast_list_sum, List.map_map, Function.comp_def]
    rw [e2]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (sum_toFinset_le_stg (fun e => ((e.2 ^ 2 : ℕ) : ℤ)) (fun _ => by positivity) s.codeMax)
    intro e he
    rw [List.mem_toFinset] at he ⊢
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact (hf x hx).1
  linarith

/-! ## The units, with the bf16 bridge -/

/-- **the units of a layer at the state before it**: each meets M2 for its job's column (`UnitAt`), adds whole multiples of
2^-14, and the sizes on every channel add up to at most 2^24 units of 2^-14 -/
theorem tbj_units (hJ : TBJobs C s first layer val J σ) (hpool0 : ∀ c ∈ C.pool, val c = 0) (hEU : EvalUnitsB)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) (hnn : C.nameCol ∉ C.pool) (hcn : C.constCol ∉ C.pool) :
    ∀ k, k < layer - first →
      (∀ u ∈ unitsAt s (first + k), ∃ col, UnitAt C (runStages C.sig C.anchor s first val k) col u) ∧
      (∀ u ∈ unitsAt s (first + k), ∀ ch, ∃ z : ℤ,
        SUnit.contrib C.sig C.anchor u (runStages C.sig C.anchor s first val k) ch = z * pow2 (-14)) ∧
      (∀ ch, ((unitsAt s (first + k)).map fun u =>
        |SUnit.contrib C.sig C.anchor u (runStages C.sig C.anchor s first val k) ch|).sum ≤ 2 ^ 24 * pow2 (-14)) := by
  intro k hk
  set v := runStages C.sig C.anchor s first val k with hv
  have hag := tbj_agree hJ hpool0 k (by omega)
  have hvn : v C.nameCol = 1 := by
    rw [hv, tbj_run hJ hpool0 k (by omega), if_neg (fun ⟨x, hx, hxc, _⟩ => hnn (hxc ▸ hJ.pool x hx))]
    exact hname
  have hvc : v C.constCol = 1 := by
    rw [hv, tbj_run hJ hpool0 k (by omega), if_neg (fun ⟨x, hx, hxc, _⟩ => hcn (hxc ▸ hJ.pool x hx))]
    exact hconst
  -- the bridge for every job of the layer
  have hbr : ∀ x ∈ J, x.1.L = first + k → (∀ u ∈ x.1.us, UnitAt C v x.1.col u) ∧
      (x.1.us.map fun u => |SUnit.contrib C.sig C.anchor u v x.1.col|).sum ≤ 2 ^ 24 * pow2 (-14) := by
    intro x hx hxL
    have hag' : AgreeBefore (J.map (·.1)) σ x.1.L v := by rw [hxL]; exact hag
    obtain ⟨hz0, hzh⟩ := hJ.zval x hx v hag'
    exact hEU C x.2.1 x.2.2 x.1.col x.1.us v (hJ.eval x hx) hna hca hnexp hvn hvc (hJ.form x hx) hz0 hzh (hJ.tab x hx)
  -- the job of a unit of the layer
  have hjob : ∀ u ∈ unitsAt s (first + k), ∃ x ∈ J, x.1.L = first + k ∧ u ∈ x.1.us := by
    intro u hu
    rw [hJ.layers (first + k)] at hu
    obtain ⟨j, hj, huj⟩ := List.mem_flatMap.mp hu
    obtain ⟨hjJ, hjL⟩ := List.mem_filter.mp hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hjJ
    exact ⟨x, hx, by simpa using hjL, huj⟩
  refine ⟨fun u hu => ?_, fun u hu ch => ?_, fun ch => ?_⟩
  · obtain ⟨x, hx, hxL, hux⟩ := hjob u hu
    exact ⟨x.1.col, (hbr x hx hxL).1 u hux⟩
  · obtain ⟨x, hx, hxL, hux⟩ := hjob u hu
    by_cases hch : ch = x.1.col
    · rw [hch]
      exact ((hbr x hx hxL).1 u hux).int
    · refine ⟨0, ?_⟩
      rw [contrib_none _ _ _ _ _ (evaluate_down' C _ _ _ _ _ (hJ.eval x hx) u hux ch hch)]
      simp
  · rw [tbj_sum_layer hJ (first + k)]
    by_cases hw : ∃ x ∈ J, x.1.col = ch ∧ x.1.L = first + k
    · obtain ⟨x, hx, hxc, hxL⟩ := hw
      have hnd : ((J.map (·.1)).filter fun j => decide (j.L = first + k)).Nodup := List.Nodup.filter _ (tbj_nodup1 hJ)
      rw [sum_map_single _ _ x.1 hnd (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, hx, rfl⟩, by simp [hxL]⟩)]
      · rw [← hxc]
        exact (hbr x hx hxL).2
      · intro j hj hne
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
        obtain ⟨hjJ, -⟩ := List.mem_filter.mp hj
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hjJ
        rw [contrib_none _ _ _ _ _ (evaluate_down' C _ _ _ _ _ (hJ.eval z hz) u hu ch (fun hzc => hne (by
          rw [tbj_inj hJ hz hx (hzc.symm.trans hxc.symm)])))]
        simp
    · have h0 : (((J.map (·.1)).filter fun j => decide (j.L = first + k)).map fun j =>
          (j.us.map fun u => |SUnit.contrib C.sig C.anchor u v ch|).sum).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        obtain ⟨hjJ, hjL⟩ := List.mem_filter.mp hj
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hjJ
        apply List.sum_eq_zero
        intro y' hy'
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy'
        rw [contrib_none _ _ _ _ _ (evaluate_down' C _ _ _ _ _ (hJ.eval z hz) u hu ch (fun hzc =>
          hw ⟨z, hz, hzc.symm, by simpa using hjL⟩))]
        simp
      rw [h0]
      exact mul_nonneg (by norm_num) (pow2_pos _).le

end VC.TB
