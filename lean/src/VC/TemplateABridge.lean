/-
VC.TemplateABridge: the facts of the bf16 bridge for one gate layer of a Template A program at a mark, from M5's description of its
layers (`automaton_right`: the jobs of a layer, distinct fresh pool columns, each an evaluation of readable forms).  At the state w
before the layer (name and constant column 1): every unit meets M2's hypotheses (`UnitAt`, from `evaluate_units`); the sizes of the
contributions to every column add up to at most 2^24 units of 2^-14; the contributions to a column add up to the change of its whole
number (exact, no rounding); a column changes only from 0; the pool columns keep their values in [0, S) (`layer_factsA`).
-/
import VC.EvalBridge3
import VC.TemplateARun

open B16 NetSem NetSem2

namespace VC

open VC.TB

/-- a sum over the jobs of a layer whose terms vanish for every job but the one of column ch -/
theorem sum_jobs_single (jl : List Job) (hnd : (jl.map (·.col)).Nodup) (ch : ℕ) (f : Job → ℚ)
    (hf : ∀ j ∈ jl, j.col ≠ ch → f j = 0) :
    (jl.map f).sum = ((jl.find? fun j => j.col == ch).map f).getD 0 := by
  induction jl with
  | nil => simp
  | cons j jl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih' := ih hnd.2 (fun j' hj' => hf j' (List.mem_cons_of_mem _ hj'))
    by_cases hj : j.col = ch
    · have hb : (j.col == ch) = true := by simp [hj]
      have hfind : (j :: jl).find? (fun j => j.col == ch) = some j := by simp [List.find?, hb]
      have hrest : (jl.map f).sum = 0 := by
        rw [ih']
        have hnone : jl.find? (fun j => j.col == ch) = none := by
          rw [List.find?_eq_none]
          intro j' hj' hb'
          apply hnd.1
          rw [List.mem_map]
          refine ⟨j', hj', ?_⟩
          have : j'.col = ch := by simpa using hb'
          rw [this, hj]
        rw [hnone]
        rfl
      rw [hfind, List.map_cons, List.sum_cons, hrest, add_zero]
      rfl
    · have hb : (j.col == ch) = false := by simp [hj]
      have hfind : (j :: jl).find? (fun j => j.col == ch) = jl.find? (fun j => j.col == ch) := by
        simp only [List.find?, hb]
      rw [hfind, List.map_cons, List.sum_cons, hf j List.mem_cons_self hj, zero_add, ih']

theorem sum_flatMap_jobs (jl : List Job) (g : SUnit → ℚ) :
    ((jl.flatMap (·.us)).map g).sum = (jl.map fun j => (j.us.map g).sum).sum := by
  induction jl with
  | nil => simp
  | cons j jl ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

/-- **one gate layer of a Template A program at a mark**: the facts of the bf16 bridge, from M5's jobs of the layer -/
theorem layer_factsA (C : Ctx) (S : ℕ) (hS : S ≤ 16) (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor)
    (hnexp : C.nameExp = CODE_EXP) (us : List SUnit) (w w' : ℕ → ℤ)
    (hname : w C.nameCol = 1) (hconst : w C.constCol = 1)
    (hw' : ∀ c, w' c = (stageVal C.sig C.anchor us w c).floor)
    (jl : List Job) (A' : ℕ → Prop) (hnd : (jl.map (·.col)).Nodup) (hus : us = jl.flatMap (·.us))
    (hj : ∀ j ∈ jl, w j.col = 0 ∧ (∀ u ∈ j.us, ∀ ch, ch ≠ j.col → u.down.lookup ch = none) ∧
      ∃ (z : Lin) (g : List Lin), evaluate C z g j.col CODE_EXP = .ok j.us ∧ ZOK C S A' w z ∧ g.length = S ∧
        ∀ st < S, ZOK C S A' w (g.getD st default)) :
    (∀ u ∈ us, ∃ col, UnitAt C w col u) ∧
    (∀ ch, (us.map fun u => |SUnit.contrib C.sig C.anchor u w ch|).sum ≤ 2 ^ 24 * pow2 (-14)) ∧
    (∀ u ∈ us, ∀ ch, ∃ k : ℤ, SUnit.contrib C.sig C.anchor u w ch = k * pow2 (-14)) ∧
    (∀ ch, (us.map fun u => SUnit.contrib C.sig C.anchor u w ch).sum = ((w' ch - w ch : ℤ) : ℚ) * pow2 (-14)) ∧
    (∀ ch, w' ch ≠ w ch → w ch = 0) ∧
    (∀ ch, w' ch ≠ w ch → 0 ≤ w' ch ∧ w' ch < S ∧ ∃ j ∈ jl, j.col = ch) := by
  -- one job: its units, their sizes, their sum
  have hjob : ∀ j ∈ jl, (∀ u ∈ j.us, UnitAt C w j.col u) ∧
      (j.us.map fun u => |SUnit.contrib C.sig C.anchor u w j.col|).sum ≤ 2 ^ 24 * pow2 (-14) ∧
      ∃ t : ℤ, 0 ≤ t ∧ t < S ∧ (j.us.map fun u => SUnit.contrib C.sig C.anchor u w j.col).sum = (t : ℚ) * pow2 CODE_EXP := by
    intro j hjm
    obtain ⟨_, _, z, g, hev, hz, hgl, hg⟩ := hj j hjm
    obtain ⟨b, hb1, hb2⟩ := hz.hi
    have hzh : z.eval w ≤ z.hi.getD ((g.length : ℤ) - 1) := by rw [hb1]; exact hb2
    have hgF : ∀ L ∈ g, FormOK C L := by
      intro L hL
      obtain ⟨k, hk, hkL⟩ := List.getElem_of_mem hL
      have := (hg k (by omega)).form
      rwa [List.getD_eq_getElem _ _ hk, hkL] at this
    obtain ⟨hU, hB⟩ := evaluate_units C z g j.col j.us hev w hna hca hnexp hname hconst hz.form hgF (by omega)
      hz.nonneg hzh (fun i hi => ⟨(hg i (by omega)).sound, (hg i (by omega)).nonneg, by have := (hg i (by omega)).lt; omega⟩)
    refine ⟨hU, hB, ?_⟩
    have hsum := evaluate_sum C z g j.col j.us hev w hna hca hnexp hname hconst hz.form hgF ⟨hz.nonneg, hzh⟩
    have hk : (z.eval w).toNat < S := by have := hz.lt; have := hz.nonneg; omega
    exact ⟨(g.getD (z.eval w).toNat default).eval w, (hg _ hk).nonneg, (hg _ hk).lt, hsum⟩
  -- a unit writes only its job's column
  have hzero : ∀ j ∈ jl, ∀ u ∈ j.us, ∀ ch, ch ≠ j.col → SUnit.contrib C.sig C.anchor u w ch = 0 := by
    intro j hjm u hu ch hch
    rw [contrib_unitH, (hj j hjm).2.1 u hu ch hch]
    simp
  -- the sum over the layer at a column: the sum of the job of that column, if any
  have hlay : ∀ (F : SUnit → ℚ) (ch : ℕ), (∀ j ∈ jl, j.col ≠ ch → ∀ u ∈ j.us, F u = 0) →
      (us.map F).sum = ((jl.find? fun j => j.col == ch).map fun j => (j.us.map F).sum).getD 0 := by
    intro F ch hF
    rw [hus, sum_flatMap_jobs]
    apply sum_jobs_single jl hnd ch
    intro j hjm hjc
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact hF j hjm hjc u hu
  -- the exact sum at a column and the new whole number
  have hstep : ∀ ch, ∃ t : ℤ, (us.map fun u => SUnit.contrib C.sig C.anchor u w ch).sum = (t : ℚ) * pow2 (-14) ∧
      (t ≠ 0 → w ch = 0 ∧ 0 ≤ t ∧ t < S ∧ ∃ j ∈ jl, j.col = ch) := by
    intro ch
    rw [hlay _ ch (fun j hjm hjc u hu => hzero j hjm u hu ch (fun e => hjc e.symm))]
    cases hf : jl.find? (fun j => j.col == ch) with
    | none => exact ⟨0, by simp, fun h => absurd rfl h⟩
    | some j =>
      have hjm := List.mem_of_find?_eq_some hf
      have hjc : j.col = ch := by simpa using List.find?_some hf
      obtain ⟨-, -, t, ht0, htS, hts⟩ := hjob j hjm
      refine ⟨t, ?_, fun _ => ⟨by rw [← hjc]; exact (hj j hjm).1, ht0, htS, j, hjm, hjc⟩⟩
      show (j.us.map fun u => SUnit.contrib C.sig C.anchor u w ch).sum = _
      rw [← hjc, hts]
      rfl
  have hw'eq : ∀ ch, ∀ t : ℤ, (us.map fun u => SUnit.contrib C.sig C.anchor u w ch).sum = (t : ℚ) * pow2 (-14) →
      w' ch = w ch + t := by
    intro ch t ht
    rw [hw' ch]
    unfold stageVal
    rw [ht]
    have h16 : pow2 (-14) * 16384 = 1 := by
      unfold pow2
      norm_num
    have e : (w ch : ℚ) + (t : ℚ) * pow2 (-14) * 16384 = ((w ch + t : ℤ) : ℚ) := by
      rw [mul_assoc, h16]
      push_cast
      ring
    rw [e, Rat.floor_intCast]
  refine ⟨fun u hu => ?_, fun ch => ?_, fun u hu ch => ?_, fun ch => ?_, fun ch hne => ?_, fun ch hne => ?_⟩
  · rw [hus] at hu
    obtain ⟨j, hjm, hju⟩ := List.mem_flatMap.mp hu
    exact ⟨j.col, (hjob j hjm).1 u hju⟩
  · rw [hlay _ ch (fun j hjm hjc u hu => by rw [hzero j hjm u hu ch (fun e => hjc e.symm), abs_zero])]
    cases hf : jl.find? (fun j => j.col == ch) with
    | none =>
      show (0 : ℚ) ≤ _
      have := pow2_pos (-14)
      positivity
    | some j =>
      have hjm := List.mem_of_find?_eq_some hf
      have hjc : j.col = ch := by simpa using List.find?_some hf
      show (j.us.map fun u => |SUnit.contrib C.sig C.anchor u w ch|).sum ≤ _
      rw [← hjc]
      exact (hjob j hjm).2.1
  · rw [hus] at hu
    obtain ⟨j, hjm, hju⟩ := List.mem_flatMap.mp hu
    by_cases hc : ch = j.col
    · rw [hc]
      exact ((hjob j hjm).1 u hju).int
    · exact ⟨0, by rw [hzero j hjm u hju ch hc]; simp⟩
  · obtain ⟨t, ht, -⟩ := hstep ch
    rw [ht, hw'eq ch t ht]
    congr 1
    push_cast
    ring
  · obtain ⟨t, ht, ht2⟩ := hstep ch
    have := hw'eq ch t ht
    have htne : t ≠ 0 := fun h0 => hne (by rw [this, h0, add_zero])
    exact (ht2 htne).1
  · obtain ⟨t, ht, ht2⟩ := hstep ch
    have := hw'eq ch t ht
    have htne : t ≠ 0 := fun h0 => hne (by rw [this, h0, add_zero])
    obtain ⟨hw0, ht0, htS, hjj⟩ := ht2 htne
    rw [this, hw0, zero_add]
    exact ⟨ht0, htS, hjj⟩

end VC
