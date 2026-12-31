/-
VC.ProgramA: Template A in whole numbers, the whole program.  The stages that `buildProgramA` makes for a program P (its automaton
stages from the reading's first layer on, then the writer), run in whole numbers at a mark where P is called with the classes cls of
its places, write exactly 2^eZ u_c into every channel c of the width, u the certified answer vector of P's answer
`P.outOf (P.run cls)`, and nothing when P has no answer there (`programA_right`).  It puts together M5 (`automaton_right`, for the
renumbered automaton `noAnswerFirst P`), M6 (`noAnswerFirst_answer`) and M7 (`writer_sum`).
-/
import VC.Writer
import VC.NoAnswer

namespace VC

theorem naOrder_length (P : ProgA) : (naOrder P).length = P.S := by
  unfold naOrder
  rw [List.length_append]
  have key : ∀ l : List ℕ, (l.filter (fun s => (P.outOf s).isNone)).length +
      (l.filter (fun s => (P.outOf s).isSome)).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases h : P.outOf a with
      | none =>
        simp only [List.filter_cons, h, Option.isNone_none, Option.isSome_none, if_true, Bool.false_eq_true, if_false,
          List.length_cons]
        omega
      | some L =>
        simp only [List.filter_cons, h, Option.isNone_some, Option.isSome_some, if_true, Bool.false_eq_true, if_false,
          List.length_cons]
        omega
  rw [key, List.length_range]

/-- the states of a run stay below S -/
theorem foldl_step_lt (P : ProgA) (cls : ℕ → String)
    (hstep : ∀ q, 1 ≤ q → q ≤ P.W → ∀ st < P.S, P.step q st (cls q) < P.S) :
    ∀ (l : List ℕ), (∀ i ∈ l, i < P.W) → ∀ s0, s0 < P.S →
      l.foldl (fun s i => P.step (P.W - i) s (cls (P.W - i))) s0 < P.S
  | [], _, s0, h => h
  | i :: l, hl, s0, hs0 => by
    rw [List.foldl_cons]
    have hi := hl i (by simp)
    exact foldl_step_lt P cls hstep l (fun j hj => hl j (by simp [hj])) _
      (hstep (P.W - i) (by omega) (by omega) s0 hs0)

/-- **Template A in whole numbers**: the stages of `buildProgramA`, run in whole numbers at a mark where the program is called (the
codes of a class of every place, the pool at 0, the name and the constant column at 1), write 2^eZ u_c into channel c (c below the
width) when the program's answer there is the label L with certified vector u, and nothing when it has no answer. -/
theorem programA_right (M : HostC) (Rd : Reading) (lib : AnsLib) (pool : List ℕ) (P : ProgA)
    (stages : List (List SUnit)) (s : BState) (hb : buildProgramA M Rd lib pool P = .ok (stages, s))
    (nameCol : ℕ) (hnc : (Rd.code 1).cols.lookup P.name = some nameCol)
    (hna : nameCol ≠ Rd.anchor) (hca : Rd.constCol ≠ Rd.anchor) (hnexp : (Rd.code 1).exp = CODE_EXP)
    (hpnd : pool.Nodup) (hpa : Rd.anchor ∉ pool) (hpn : nameCol ∉ pool) (hpc : Rd.constCol ∉ pool)
    (hcodes : ∀ q, 1 ≤ q → q ≤ P.W → (Rd.code (q + 1)).exp = CODE_EXP ∧ ((Rd.code (q + 1)).cols.map (·.2)).Nodup ∧
      ∀ e ∈ (Rd.code (q + 1)).cols, e.2 ≠ Rd.anchor ∧ e.2 ∉ pool)
    (hW : 1 ≤ P.W) (hS : P.start < P.S)
    (hwf : ∀ q, 1 ≤ q → q ≤ P.W → (P.cls q).Nodup ∧ ∀ st < P.S, ∀ nm ∈ P.cls q,
      (((P.delta.getD (q - 1) []).getD st []).lookup nm).isSome ∧ P.step q st nm < P.S)
    (cls : ℕ → String) (hcls : ∀ q, 1 ≤ q → q ≤ P.W → cls q ∈ P.cls q) (val : ℕ → ℤ)
    (hval : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, ∀ col, (Rd.code (q + 1)).cols.lookup nm = some col →
      val col = if nm = cls q then 1 else 0)
    (hpool : ∀ c ∈ pool, val c = 0) (hname : val nameCol = 1) (hconst : val Rd.constCol = 1)
    (c : ℕ) (hc : c < M.d) :
    (∀ L u, P.outOf (P.run cls) = some L → lib.vec L = some u →
      (((stages.getLast?).getD []).map fun w => SUnit.contrib Rd.sig Rd.anchor w
        (runStages Rd.sig Rd.anchor s Rd.first val (stages.length - 1)) c).sum = (u.getD c 0 : ℚ) * pow2 lib.eZ) ∧
    (P.outOf (P.run cls) = none →
      (((stages.getLast?).getD []).map fun w => SUnit.contrib Rd.sig Rd.anchor w
        (runStages Rd.sig Rd.anchor s Rd.first val (stages.length - 1)) c).sum = 0) := by
  -- the run of P and of its renumbering
  have hstepP : ∀ q, 1 ≤ q → q ≤ P.W → ∀ st < P.S, P.step q st (cls q) < P.S :=
    fun q h1 h2 st hst => ((hwf q h1 h2).2 st hst (cls q) (hcls q h1 h2)).2
  have hrunP : P.run cls < P.S := foldl_step_lt P cls hstepP _ (fun i hi => List.mem_range.mp hi) _ hS
  have hbefore : (List.range (P.W - 1)).foldl (fun s i => P.step (P.W - i) s (cls (P.W - i))) P.start < P.S :=
    foldl_step_lt P cls hstepP _ (fun i hi => by have := List.mem_range.mp hi; omega) _ hS
  have hsome1 := ((hwf 1 (le_refl _) hW).2 _ hbefore (cls 1) (hcls 1 (le_refl _) hW)).1
  obtain ⟨hrun', hout'⟩ := noAnswerFirst_answer P cls hW hsome1 hrunP
  have hrunP' : (noAnswerFirst P).run cls < P.S := by
    rw [hrun']
    have := (posOf_spec _ _ (mem_naOrder P _ hrunP)).1
    rwa [naOrder_length] at this
  -- the steps of the build
  unfold buildProgramA at hb
  simp only [hnc] at hb
  obtain ⟨⟨⟨z, labels, layer⟩, s1⟩, h1, h2⟩ := bind_ok hb
  obtain ⟨wu, hwu, h3⟩ := bind_ok h2
  -- M5 for the renumbered automaton
  obtain ⟨hlab, hnp, -, zc, hzc, hz, hzrun⟩ := automaton_right
    { d := M.d, sig := Rd.sig, anchor := Rd.anchor, pool, upl := M.upl, vetoZero := M.vetoZero, Kv := M.Kv,
      nameCol, nameExp := (Rd.code 1).exp, constCol := Rd.constCol }
    (noAnswerFirst P) (fun p => Rd.code (p + 1)) Rd.first z labels layer s1 h1 hna hca hnexp hpnd hpa hpn hpc
    hcodes hW hS
    (fun q h1q h2q => by
      refine ⟨(hwf q h1q h2q).1, fun st hst nm hnm => ?_⟩
      by_cases hq : 2 ≤ q
      · rw [noAnswerFirst_step P q st nm hq]
        exact ((hwf q h1q h2q).2 st hst nm hnm).2
      · have hq1 : q = 1 := by omega
        subst hq1
        have hs1 := ((hwf 1 h1q h2q).2 st hst nm hnm)
        rw [noAnswerFirst_step1 P st nm hs1.1]
        have := (posOf_spec _ _ (mem_naOrder P _ hs1.2)).1
        rwa [naOrder_length] at this)
    cls hcls val hval hpool hname hconst
  -- M7 at the end state of the renumbered automaton
  have hzv : z.eval (runStages Rd.sig Rd.anchor s1 Rd.first val (layer - Rd.first)) = ((noAnswerFirst P).run cls : ℤ) := by
    rw [hz, Lin.eval_stored]
    exact hzrun
  have hSS : (noAnswerFirst P).S = P.S := rfl
  have hzh : (((noAnswerFirst P).run cls : ℕ) : ℤ) ≤ z.hi.getD ((labels.length : ℤ) - 1) := by
    rw [hz, stored_hi]
    simp only [Option.getD_some]
    rw [hSS]
    omega
  have hlen : (noAnswerFirst P).run cls < labels.length := by
    rw [hlab, List.length_map, List.length_range]
    exact hrunP'
  have hlabel : labels.getD ((noAnswerFirst P).run cls) none = P.outOf (P.run cls) := by
    rw [hlab, getD_range_map _ _ _ _ (show (noAnswerFirst P).run cls < (noAnswerFirst P).S from hrunP')]
    exact hout'
  obtain ⟨hw1, hw2⟩ := writer_sum
    { d := M.d, sig := Rd.sig, anchor := Rd.anchor, pool, upl := M.upl, vetoZero := M.vetoZero, Kv := M.Kv,
      nameCol, nameExp := (Rd.code 1).exp, constCol := Rd.constCol }
    lib z labels wu hwu (runStages Rd.sig Rd.anchor s1 Rd.first val (layer - Rd.first)) hna hca hnexp
    (by rw [hnp nameCol hpn]; exact hname) (by rw [hnp Rd.constCol hpc]; exact hconst)
    (by rw [hz]; exact formOK_stored _ zc 0 _ hzc) _ hzv hzh hlen c hc
  -- the stages
  cases h3
  have hlast : ((((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]).getLast?).getD [] = wu := by
    simp
  have hslen : (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]).length - 1 =
      layer - Rd.first := by
    simp
  rw [hlast, hslen]
  rw [hlabel] at hw1 hw2
  exact ⟨hw1, hw2⟩

end VC
