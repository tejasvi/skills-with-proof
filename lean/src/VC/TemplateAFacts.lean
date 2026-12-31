/-
VC.TemplateAFacts: `TemplateOK` for Template A (what the file level needs of an automaton program).
* `programA_writer`: the writer of a program's stages at the final integer state (`writerUnits` of the program's context, its form z
  with the value of the end state of the renumbered automaton, the labels, the answer);
* `ProgA.wfB_spec`, `progA_hyps`: the hypotheses of `programA_stages` for a well-formed program of a well-formed reading;
* `unitOK_called`: `UnitOK` of a unit of the called program from its M2 facts, its static facts and the checks;
* `templateA_ok`: every unit is made by `mkUnit` (from `programA_stages` and `programA_writer` at an integer state where the program
  reads its implicit classes), and at every mark row that calls the program its stages run (`CalledOK`).
-/
import VC.M9
import VC.ProgramA
import VC.ProgramABridge
import VC.ProgramAStates

open B16 NetSem NetSem2

namespace VC

/-- **the writer of a Template A program at the final integer state** -/
theorem programA_writer (M : HostC) (Rd : Reading) (lib : AnsLib) (pool : List ℕ) (P : ProgA)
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
    (hpool : ∀ c ∈ pool, val c = 0) (hname : val nameCol = 1) (hconst : val Rd.constCol = 1) :
    ∃ (z : Lin) (labels : List (Option String)),
      writerUnits (ctxA M Rd pool nameCol) lib z labels = .ok (stages.getD (stages.length - 1) []) ∧
      FormOK (ctxA M Rd pool nameCol) z ∧
      z.eval (stateAfter Rd.sig Rd.anchor stages val (stages.length - 1)) = ((noAnswerFirst P).run cls : ℤ) ∧
      (((noAnswerFirst P).run cls : ℕ) : ℤ) ≤ z.hi.getD ((labels.length : ℤ) - 1) ∧
      (noAnswerFirst P).run cls < labels.length ∧
      labels.getD ((noAnswerFirst P).run cls) none = P.outOf (P.run cls) ∧
      (noAnswerFirst P).run cls < P.S ∧ 1 ≤ stages.length := by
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
  -- the stages
  cases h3
  have hslen : (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]).length - 1 =
      layer - Rd.first := by
    simp
  have hlast : (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]).getD
      ((((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]).length - 1) [] = wu := by
    rw [hslen, List.getD_append_right _ _ _ _ (by simp)]
    simp
  have hsa : stateAfter Rd.sig Rd.anchor (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu])
      val (layer - Rd.first) = runStages Rd.sig Rd.anchor s1 Rd.first val (layer - Rd.first) := by
    apply stateAfter_runStages Rd.sig Rd.anchor _ s1 Rd.first val (layer - Rd.first) _ _ le_rfl
    intro i hi
    rw [List.getD_append _ _ _ _ (by simp; exact hi), getD_range_map _ _ _ _ hi]
  refine ⟨z, labels, ?_, by rw [hz]; exact formOK_stored _ zc 0 _ hzc, ?_, hzh, hlen, hlabel, hrunP', by simp⟩
  · rw [hlast]
    exact hwu
  · rw [hslen, hsa]
    exact hzv

/-- what a well-formed Template A program says -/
theorem ProgA.wfB_spec (Rd : Reading) (P : ProgA) (h : P.wfB Rd = true) :
    1 ≤ P.W ∧ P.W + 1 ≤ Rd.codes.length ∧ P.S ≤ 16 ∧ P.start < P.S ∧ P.classes.length = P.W ∧
    ∀ i < P.W, (P.cls (i + 1)).Nodup ∧
      ((P.cls (i + 1)).filter fun nm => ((Rd.code (i + 2)).cols.lookup nm).isNone).length = 1 ∧
      ∀ s < P.S, ∀ nm ∈ P.cls (i + 1), (((P.delta.getD i []).getD s []).lookup nm).isSome ∧
        P.step (i + 1) s nm < P.S := by
  unfold ProgA.wfB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, h5⟩, h6⟩, -⟩, -⟩, h9⟩ := h
  exact ⟨h1, h2, h4, h5, h6, fun i hi => ⟨(h9 i hi).1.1.1, (h9 i hi).1.1.2, fun s hs nm hnm => (h9 i hi).2 s hs nm hnm⟩⟩

/-- the code columns of two different reading places are different -/
theorem code_cols_ne {vq d : ℕ} {Rd : Reading} (hRd : Rd.wfB vq d = true) {i j : ℕ} (hij : i ≠ j)
    (hi : i < Rd.codes.length) (hj : j < Rd.codes.length) {e e' : String × ℕ} (he : e ∈ (Rd.code (i + 1)).cols)
    (he' : e' ∈ (Rd.code (j + 1)).cols) : e.2 ≠ e'.2 := by
  obtain ⟨-, -, hnd, -, -, -⟩ := wfB_spec hRd
  rw [List.nodup_append, List.nodup_cons, List.nodup_append] at hnd
  obtain ⟨-, ⟨-, hac, -, -⟩, -⟩ := hnd
  unfold Reading.allCodeCols at hac
  rw [List.nodup_flatMap] at hac
  have hcodek : ∀ k (hk : k < Rd.codes.length), Rd.code (k + 1) = Rd.codes[k] := by
    intro k hk
    unfold Reading.code
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hk]
  intro heq
  have h3 : e.2 ∈ Rd.codes[i].cols.map (·.2) := by rw [← hcodek i hi]; exact List.mem_map.mpr ⟨e, he, rfl⟩
  have h4 : e.2 ∈ Rd.codes[j].cols.map (·.2) := by rw [← hcodek j hj, heq]; exact List.mem_map.mpr ⟨e', he', rfl⟩
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact List.pairwise_iff_getElem.mp hac.2 i j hi hj hlt h3 h4
  · exact List.pairwise_iff_getElem.mp hac.2 j i hj hi hlt h4 h3

/-- a code column of a reading place is a code column of the reading -/
theorem code_col_mem {Rd : Reading} {i : ℕ} (hi : i < Rd.codes.length) {e : String × ℕ}
    (he : e ∈ (Rd.code (i + 1)).cols) : e.2 ∈ Rd.allCodeCols := by
  unfold Reading.allCodeCols
  rw [List.mem_flatMap]
  exact ⟨Rd.code (i + 1), code_mem Rd i hi, List.mem_map.mpr ⟨e, he, rfl⟩⟩

/-- **the hypotheses of `programA_stages` for a program of a valid file** -/
theorem progA_hyps {vq Kn Ks d F : ℕ} {Rd : Reading} {lib : AnsLib} {P : ProgA} {stages : List (List SUnit)}
    (hRd : Rd.wfB vq d = true) (hwf : P.wfB Rd = true)
    (h : progStages (hostC vq Kn Ks d F) Rd lib (.A P) = .ok stages) :
    (Rd.code 1).cols.lookup P.name = some (nameColOf Rd (.A P)) ∧ nameColOf Rd (.A P) ≠ Rd.anchor ∧
    Rd.constCol ≠ Rd.anchor ∧ (Rd.code 1).exp = CODE_EXP ∧ (poolOf (hostC vq Kn Ks d F) Rd).Nodup ∧
    Rd.anchor ∉ poolOf (hostC vq Kn Ks d F) Rd ∧ nameColOf Rd (.A P) ∉ poolOf (hostC vq Kn Ks d F) Rd ∧
    Rd.constCol ∉ poolOf (hostC vq Kn Ks d F) Rd ∧
    (∀ q, 1 ≤ q → q ≤ P.W → (Rd.code (q + 1)).exp = CODE_EXP ∧ ((Rd.code (q + 1)).cols.map (·.2)).Nodup ∧
      ∀ e ∈ (Rd.code (q + 1)).cols, e.2 ≠ Rd.anchor ∧ e.2 ∉ poolOf (hostC vq Kn Ks d F) Rd) ∧
    (∀ q, 1 ≤ q → q ≤ P.W → (P.cls q).Nodup ∧ ∀ st < P.S, ∀ nm ∈ P.cls q,
      (((P.delta.getD (q - 1) []).getD st []).lookup nm).isSome ∧ P.step q st nm < P.S) := by
  obtain ⟨hanc, hcp, hnd, -, -, -⟩ := wfB_spec hRd
  obtain ⟨hW, hWl, -, -, -, hall⟩ := ProgA.wfB_spec Rd P hwf
  obtain ⟨hna, hpn, -⟩ := nameCol_facts hRd h
  have hnd' := hnd
  rw [List.nodup_append, List.nodup_cons, List.nodup_append] at hnd'
  obtain ⟨-, ⟨-, hac, -, -⟩, hdis⟩ := hnd'
  have hca : Rd.constCol ≠ Rd.anchor := fun h' => hdis _ hanc _ (List.mem_cons_self) h'.symm
  refine ⟨progStages_name h, hna, hca, ?_, ?_, ?_, hpn, pool_not_const Rd hRd, fun q hq1 hq2 => ?_, fun q hq1 hq2 => ?_⟩
  · have := (hcp _ (code_mem Rd 0 (by omega))).1
    rw [this]
    rfl
  · unfold poolOf
    exact List.Nodup.filter _ List.nodup_range
  · intro hp
    simp only [poolOf, List.mem_filter] at hp
    simp at hp
  · have hq : q < Rd.codes.length := by omega
    have hqm : q = (q - 1) + 1 := by omega
    refine ⟨by rw [(hcp _ (code_mem Rd q hq)).1]; rfl, ?_, fun e he => ⟨?_, ?_⟩⟩
    · unfold Reading.allCodeCols at hac
      rw [List.nodup_flatMap] at hac
      exact hac.1 _ (code_mem Rd q hq)
    · intro h'
      exact hdis _ hanc _ (List.mem_cons_of_mem _ (List.mem_append_left _ (code_col_mem hq he))) h'.symm
    · intro hp
      simp only [poolOf, List.mem_filter] at hp
      obtain ⟨-, hp⟩ := hp
      have h1 : (Rd.cols ++ Rd.codes.flatMap fun cp => cp.cols.map (·.2)).contains e.2 = true :=
        List.contains_iff_mem.mpr (List.mem_append_right _ (code_col_mem hq he))
      rw [h1] at hp
      simp at hp
  · obtain ⟨h1, -, h3⟩ := hall (q - 1) (by omega)
    rw [show q - 1 + 1 = q by omega] at h1 h3
    exact ⟨h1, h3⟩

/-- **`UnitOK` of a unit of the called program**, from its M2 facts, its static facts and the checks -/
theorem unitOK_called {vq Kn Ks d F : ℕ} (Rd : Reading) {nc : ℕ} {u : SUnit} (hs : UnitStatic Rd d vq nc u)
    (hok : u.ok = true) (hgb : SUnit.gateBudgetOK Rd.sig Rd.anchor nc Rd.constCol u = true)
    (hub : SUnit.upBudgetOK Rd.sig Rd.anchor u = true) (hna : nc ≠ Rd.anchor) (hca : Rd.constCol ≠ Rd.anchor)
    (val : ℕ → ℤ) (hrange : ∀ c, |val c| ≤ 255) (hname : val nc = 1) (hconst : val Rd.constCol = 1)
    (Cu : Ctx) (gL uL : Lin) (down : List (ℕ × ℚ)) (hmk : mkUnit Cu gL uL down = .ok u) (hg : FormOK Cu gL)
    (hu : FormOK Cu uL) (hCn : Cu.nameCol = nc) (hCc : Cu.constCol = Rd.constCol) (hCa : Cu.anchor = Rd.anchor)
    (hCs : Cu.sig = Rd.sig) (hCe : Cu.nameExp = CODE_EXP)
    (hgL : gL.eval val ≤ 256) (hmb : ∃ (mb : ℤ) (tb : ℕ), uL.eval val = mb * 2 ^ tb ∧ |mb| ≤ 256 ∧ tb ≤ 100)
    (hprod : 0 < gL.eval val → ∃ (mm : ℤ) (t : ℕ), gL.eval val * uL.eval val = mm * 2 ^ t ∧ |mm| ≤ 256 ∧ t ≤ 100) :
    UnitOK (ctxR (hostC vq Kn Ks d F) Rd) val d vq u :=
  ⟨⟨Cu, gL, uL, down, hmk, hg, hu, by rw [hCn, hCa]; exact hna, by rw [hCc, hCa]; exact hca, hCe, hCa, hCs,
    by rw [hCc]; exact hconst, Or.inr ⟨by rw [hCn]; exact hname, hgL, hmb, hprod⟩⟩, hok, hs.gk, hs.uk, hs.gc, hs.uc,
    budG_of_check _ Rd val nc hrange (by rw [hname]; norm_num) (by rw [hconst]; norm_num) u hgb,
    budU_of_check _ Rd val hrange u hub⟩

/-- **`TemplateOK` for Template A**: every unit of a well-formed automaton program of a well-formed reading is made by `mkUnit`, and
at every mark row that calls it its stages run exactly and its writer writes its answer -/
theorem templateA_ok {vq Kn Ks d F : ℕ} (Rd : Reading) (lib : AnsLib) (hRd : Rd.wfB vq d = true) (P : ProgA)
    (hwf : (Prog.A P).wfB Rd = true) : TemplateOK (hostC vq Kn Ks d F) Rd lib d vq (.A P) := by
  intro stages hps
  have hwfA : P.wfB Rd = true := hwf
  obtain ⟨hnc, hna, hca, hnexp, hpnd, hpa, hpn, hpc, hcodes, hwf'⟩ := progA_hyps hRd hwfA hps
  obtain ⟨hW, hWl, hS16, hS, hclen, hall⟩ := ProgA.wfB_spec Rd P hwfA
  obtain ⟨s, hb, hsqA⟩ := progStages_build hps
  have hbA : buildProgramA (hostC vq Kn Ks d F) Rd lib (poolOf (hostC vq Kn Ks d F) Rd) P = .ok (stages, s) := hb
  have hsq := hsqA P rfl
  have hchk := progStages_checks hps
  have hkeys := progStages_keys hps
  -- the classes of every place are not empty
  have hne : ∀ q, 1 ≤ q → q ≤ P.W → P.cls q ≠ [] := by
    intro q hq1 hq2 h0
    have h1 := (hall (q - 1) (by omega)).2.1
    rw [show q - 1 + 1 = q by omega, h0] at h1
    simp at h1
  -- the implicit classes, and an integer state at which the program reads them
  have himp := Prog.implicit_of_wfB Rd (.A P) hwf
  obtain ⟨clsI, hclsI⟩ : ∃ clsI : ℕ → String, ∀ q, clsI q =
      ((P.cls q).find? fun nm => ((Rd.code (q + 1)).cols.lookup nm).isNone).getD "other" := ⟨_, fun _ => rfl⟩
  have hclsI_mem : ∀ q, 1 ≤ q → q ≤ P.W → clsI q ∈ P.cls q ∧ (Rd.code (q + 1)).cols.lookup (clsI q) = none := by
    intro q hq1 hq2
    obtain ⟨y, hy, hyl⟩ := himp q hq1 (hne q hq1 hq2)
    cases hf : (P.cls q).find? (fun nm => ((Rd.code (q + 1)).cols.lookup nm).isNone) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simp [hyl]) (hf y hy)
    | some x =>
      rw [hclsI q, hf, Option.getD_some]
      have hp := List.find?_some hf
      exact ⟨List.mem_of_find?_eq_some hf, Option.isNone_iff_eq_none.mp hp⟩
  obtain ⟨valI, hvalI⟩ : ∃ valI : ℕ → ℤ, ∀ c, valI c = if c = nameColOf Rd (.A P) ∨ c = Rd.constCol then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hlen0 : 0 < Rd.codes.length := by omega
  have hnmem : (P.name, nameColOf Rd (.A P)) ∈ (Rd.code (0 + 1)).cols := lookup_mem _ _ _ hnc
  obtain ⟨-, -, hndR, -, -, -⟩ := wfB_spec hRd
  have hconst_code : Rd.constCol ∉ Rd.allCodeCols := by
    rw [List.nodup_append, List.nodup_cons] at hndR
    exact fun h => hndR.2.1.1 (List.mem_append_left _ h)
  have hvalIc : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, ∀ col, (Rd.code (q + 1)).cols.lookup nm = some col →
      valI col = if nm = clsI q then 1 else 0 := by
    intro q hq1 hq2 nm hnm col hcol
    have hnmI : nm ≠ clsI q := by
      intro h
      rw [h, (hclsI_mem q hq1 hq2).2] at hcol
      cases hcol
    rw [if_neg hnmI, hvalI]
    have hmem : (nm, col) ∈ (Rd.code (q + 1)).cols := lookup_mem _ _ _ hcol
    have hq : q < Rd.codes.length := by omega
    have h1 : col ≠ nameColOf Rd (.A P) :=
      code_cols_ne hRd (show q ≠ 0 by omega) hq hlen0 hmem hnmem
    have h2 : col ≠ Rd.constCol := fun h => hconst_code (h ▸ code_col_mem hq hmem)
    rw [if_neg (by push_neg; exact ⟨h1, h2⟩)]
  have hpoolI : ∀ c ∈ poolOf (hostC vq Kn Ks d F) Rd, valI c = 0 := by
    intro c hc
    rw [hvalI, if_neg]
    rintro (h | h)
    · exact hpn (h ▸ hc)
    · exact hpc (h ▸ hc)
  have hnameI : valI (nameColOf Rd (.A P)) = 1 := by rw [hvalI]; simp
  have hconstI : valI Rd.constCol = 1 := by rw [hvalI]; simp
  have hclsI' : ∀ q, 1 ≤ q → q ≤ P.W → clsI q ∈ P.cls q := fun q h1 h2 => (hclsI_mem q h1 h2).1
  have hstgI := programA_stages (hostC vq Kn Ks d F) Rd lib _ P stages s hbA _ hnc hna hca hnexp hpnd hpa hpn hpc hcodes
    hW hS hS16 hwf' clsI hclsI' valI hvalIc hpoolI hnameI hconstI
  obtain ⟨zI, labelsI, hrunI, hzI, hzvI, -, -, -, hrunSI, hlen1⟩ := programA_writer (hostC vq Kn Ks d F) Rd lib _ P stages
    s hbA _ hnc hna hca hnexp hpnd hpa hpn hpc hcodes hW hS hwf' clsI hclsI' valI hvalIc hpoolI hnameI hconstI
  -- every unit is made by mkUnit
  have hmade : ∀ st ∈ stages, ∀ u ∈ st, MadeOK Rd (nameColOf Rd (.A P)) u := by
    intro st hst u hu
    obtain ⟨k, hk, hkst⟩ := List.mem_iff_getElem.mp hst
    have hkst' : stages.getD k [] = st := by rw [List.getD_eq_getElem _ _ hk]; exact hkst
    by_cases hk1 : k + 1 < stages.length
    · obtain ⟨col, hUA⟩ := (hstgI k hk1).1 u (by rw [hkst']; exact hu)
      obtain ⟨gL, uL, down, hmk, hg, hu', -⟩ := hUA.made
      exact ⟨_, gL, uL, down, hmk, hg, hu', rfl, rfl, rfl, rfl, hnexp⟩
    · have hkl : k = stages.length - 1 := by omega
      have hz16 : zI.eval (stateAfter Rd.sig Rd.anchor stages valI (stages.length - 1)) ≤ 16 := by
        rw [hzvI]
        have : (noAnswerFirst P).run clsI < P.S := hrunSI
        omega
      obtain ⟨gL, uL, down, hmk, hg, hu', -⟩ := writer_unitsAt _ lib zI labelsI _ hrunI _ hzI hz16 u
        (by rw [← hkl, hkst']; exact hu)
      exact ⟨_, gL, uL, down, hmk, hg, hu', rfl, rfl, rfl, rfl, hnexp⟩
  -- the static facts of every unit
  have hstat : ∀ st ∈ stages, ∀ u ∈ st, UnitStatic Rd d vq (nameColOf Rd (.A P)) u :=
    fun st hst u hu => unitStatic_of_made hRd (hmade st hst u hu) (hkeys st hst u hu) (hchk st hst u hu).2.2.2
  refine ⟨hmade, fun val0 cls hMV hsq0 => ?_⟩
  -- the run at a mark row that calls the program
  have hcls : ∀ q, 1 ≤ q → q ≤ P.W → cls q ∈ P.cls q := fun q h1 h2 => hMV.mem q h1 (hne q h1 h2)
  have hval : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, ∀ col, (Rd.code (q + 1)).cols.lookup nm = some col →
      val0 col = if nm = cls q then 1 else 0 := fun q h1 _ => hMV.codes q h1
  have hstg := programA_stages (hostC vq Kn Ks d F) Rd lib _ P stages s hbA _ hnc hna hca hnexp hpnd hpa hpn hpc hcodes
    hW hS hS16 hwf' cls hcls val0 hval hMV.pool hMV.name hMV.const
  have hsts := programA_states (hostC vq Kn Ks d F) Rd lib _ P stages s hbA _ hnc hna hca hnexp hpnd hpa hpn hpc hcodes
    hW hS hS16 hwf' cls hcls val0 hval hMV.pool hMV.name hMV.const
    (fun c => by rcases hMV.zo c with h | h <;> rw [h] <;> norm_num)
  obtain ⟨z, labels, hrun, hz, hzv, hzh, hlen, hlabel, hrunS, -⟩ := programA_writer (hostC vq Kn Ks d F) Rd lib _ P
    stages s hbA _ hnc hna hca hnexp hpnd hpa hpn hpc hcodes hW hS hwf' cls hcls val0 hval hMV.pool hMV.name hMV.const
  -- the states keep the name and the constant column
  have hkeep : ∀ k, k + 1 ≤ stages.length → ∀ c, c ∉ poolOf (hostC vq Kn Ks d F) Rd →
      stateAfter Rd.sig Rd.anchor stages val0 k c = val0 c := fun k hk => (hsts k hk).1
  refine ⟨stateAfter Rd.sig Rd.anchor stages val0, ⟨rfl, hlen1, fun k hk u hu => ?_, fun k hk => (hstg k hk).2.2.1,
    fun k hk => (hstg k hk).2.1, fun k hk => (hstg k hk).2.2.2.1, fun k hk => (hstg k hk).2.2.2.2.1,
    fun k hk => (hsts k hk).2.2.2, fun k hk => ?_, fun k hk c hc => ?_, fun u hu => ?_, ?_⟩⟩
  · -- the units of an automaton stage
    obtain ⟨col, hUA⟩ := (hstg k hk).1 u hu
    obtain ⟨gL, uL, down, hmk, hg, hu', hgL, hmb, hprod, -⟩ := hUA.made
    have hst' : stages.getD k [] ∈ stages := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    obtain ⟨c1, c2, c3, -⟩ := hchk _ hst' u hu
    exact unitOK_called Rd (hstat _ hst' u hu) c1 c2 c3 hna hca _ (hsts k (by omega)).2.2.2
      (by rw [hkeep k (by omega) _ hpn]; exact hMV.name) (by rw [hkeep k (by omega) _ hpc]; exact hMV.const)
      _ gL uL down hmk hg hu' rfl rfl rfl rfl hnexp hgL hmb hprod
  · -- the squares of the states
    have h1 := sum_sq_state (d := d) (poolOf (hostC vq Kn Ks d F) Rd) s.used val0
      (stateAfter Rd.sig Rd.anchor stages val0 k) P.S (Rd.codes.length + 1) (hsts k (by omega)).1
      (hsts k (by omega)).2.1 (hsts k (by omega)).2.2.1
      (le_trans (Finset.sum_le_sum fun c _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hsq0)
    have h2 : ((Rd.codes.length + 1 : ℕ) : ℤ) + (s.used.length : ℤ) * ((P.S : ℤ) - 1) ^ 2 ≤ 2 ^ 19 := by
      have h3 : ((P.S : ℤ) - 1) = ((P.S - 1 : ℕ) : ℤ) := by push_cast [Nat.cast_sub (show 1 ≤ P.S by omega)]; ring
      rw [h3]
      exact_mod_cast hsq
    push_cast at h2
    linarith
  · -- the states change only in the pool
    by_contra hp
    exact hc (hkeep k (by omega) c hp)
  · -- the units of the writer
    have hz16 : z.eval (stateAfter Rd.sig Rd.anchor stages val0 (stages.length - 1)) ≤ 16 := by
      rw [hzv]
      omega
    obtain ⟨gL, uL, down, hmk, hg, hu', hgL, hmb, hprod⟩ := writer_unitsAt _ lib z labels _ hrun _ hz hz16 u hu
    have hst' : stages.getD (stages.length - 1) [] ∈ stages := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    obtain ⟨c1, c2, c3, -⟩ := hchk _ hst' u hu
    exact unitOK_called Rd (hstat _ hst' u hu) c1 c2 c3 hna hca _ (hsts _ (by omega)).2.2.2
      (by rw [hkeep _ (by omega) _ hpn]; exact hMV.name) (by rw [hkeep _ (by omega) _ hpc]; exact hMV.const)
      _ gL uL down hmk hg hu' rfl rfl rfl rfl hnexp hgL hmb hprod
  · -- the writer and the answer
    exact ⟨labels, (noAnswerFirst P).run cls, ⟨_, z, hrun, rfl, rfl, rfl, rfl, rfl, hnexp, hz, hzv, hzh, hlen⟩, hlabel⟩

end VC
