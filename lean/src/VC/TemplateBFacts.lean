/-
VC.TemplateBFacts: `TemplateOK` for Template B (what the file level needs of a program with sums).  From the producers of the jobs of
`sumsUnits` (`TBProducer`: one sum, several sums), the consumer facts of VC.TemplateBJobsFacts and the bf16 bridge for Template B
(`EvalUnitsB`, `WriterUnitsB`): every unit is made by `mkUnit`, and at every mark row that calls the program its stages run exactly
and its writer writes its answer (`templateB_ok'`).
-/
import VC.TemplateBJobsFacts
import VC.TemplateAFacts

open B16 NetSem NetSem2

namespace VC

open VC.TB

/-- what a well-formed Template B program says -/
theorem ProgB.wfB_spec (Rd : Reading) (P : ProgB) (h : P.wfB Rd = true) :
    1 ≤ P.W ∧ P.W + 1 ≤ Rd.codes.length ∧ 1 ≤ P.m ∧ P.classes.length = P.W ∧ P.values.length = P.W ∧
    ∀ i < P.W, (P.cls (i + 1)).Nodup ∧
      ((P.cls (i + 1)).filter fun nm => ((Rd.code (i + 2)).cols.lookup nm).isNone).length = 1 ∧
      ∀ nm ∈ P.cls (i + 1), (((P.values.getD i []).lookup nm).map List.length) = some P.m := by
  unfold ProgB.wfB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun i hi => ⟨(h6 i hi).1.1, (h6 i hi).1.2, (h6 i hi).2⟩⟩

/-- the m values of every class of a well-formed Template B program -/
theorem ProgB.val_length (Rd : Reading) (P : ProgB) (h : P.wfB Rd = true) :
    ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, (P.val q nm).length = P.m := by
  obtain ⟨-, -, -, -, -, hall⟩ := ProgB.wfB_spec Rd P h
  intro q hq1 hq2 nm hnm
  have h3 := (hall (q - 1) (by omega)).2.2 nm (by rw [show q - 1 + 1 = q by omega]; exact hnm)
  unfold ProgB.val
  cases hl : (P.values.getD (q - 1) []).lookup nm with
  | none =>
    rw [hl] at h3
    cases h3
  | some l =>
    rw [hl] at h3
    have hl' : l.length = P.m := Option.some.inj h3
    exact hl'

/-- the bound of the squares of a program's codes, the first check of `progStages` -/
theorem progStages_sqB {M : HostC} {Rd : Reading} {lib : AnsLib} {P : Prog} {stages : List (List SUnit)}
    (h : progStages M Rd lib P = .ok stages) : ∃ s, buildProgramP M Rd lib (poolOf M Rd) P = .ok (stages, s) ∧
      Rd.codes.length + 1 + (s.codeMax.map fun e => e.2 ^ 2).sum ≤ 2 ^ 19 := by
  unfold progStages at h
  obtain ⟨⟨st0, s⟩, hb, h2⟩ := bind_ok h
  dsimp only at h2
  split_ifs at h2 with c1 c2 c3 c4 c5 c6 c7 <;> try (cases h2; done)
  cases h2
  refine ⟨s, hb, ?_⟩
  simpa using c1

/-- **the hypotheses of the producers for a program of a valid file** -/
theorem progB_hyps {vq Kn Ks d F : ℕ} {Rd : Reading} {lib : AnsLib} {P : ProgB} {stages : List (List SUnit)}
    (hRd : Rd.wfB vq d = true) (hwf : P.wfB Rd = true)
    (h : progStages (hostC vq Kn Ks d F) Rd lib (.B P) = .ok stages) :
    TBHyps (ctxA (hostC vq Kn Ks d F) Rd (poolOf (hostC vq Kn Ks d F) Rd) (nameColOf Rd (.B P))) P
      (fun p => Rd.code (p + 1)) := by
  obtain ⟨hanc, hcp, hnd, -, -, -⟩ := wfB_spec hRd
  obtain ⟨hW, hWl, hm1, -, -, hall⟩ := ProgB.wfB_spec Rd P hwf
  obtain ⟨hna, hpn, -⟩ := nameCol_facts hRd h
  have hnd' := hnd
  rw [List.nodup_append, List.nodup_cons, List.nodup_append] at hnd'
  obtain ⟨-, ⟨hcnot, hac, -, -⟩, hdis⟩ := hnd'
  have hca : Rd.constCol ≠ Rd.anchor := fun h' => hdis _ hanc _ (List.mem_cons_self) h'.symm
  have hnmem : (P.name, nameColOf Rd (.B P)) ∈ (Rd.code (0 + 1)).cols := lookup_mem _ _ _ (progStages_name h)
  have hlen0 : 0 < Rd.codes.length := by omega
  have hpa : Rd.anchor ∉ poolOf (hostC vq Kn Ks d F) Rd := by
    intro hp
    simp only [poolOf, List.mem_filter] at hp
    simp at hp
  have hpc := pool_not_const (vq := vq) (Kn := Kn) (Ks := Ks) (d := d) (F := F) Rd hRd
  refine ⟨hna, hca, ?_, hm1, ?_, ProgB.val_length Rd P hwf, ?_, ?_, ?_, hpn, hpc⟩
  · show (Rd.code 1).exp = CODE_EXP
    rw [(hcp _ (code_mem Rd 0 hlen0)).1]
    rfl
  · intro q hq1 hq2
    have h1 := (hall (q - 1) (by omega)).1
    rwa [show q - 1 + 1 = q by omega] at h1
  · intro q hq1 hq2
    have hq : q < Rd.codes.length := by omega
    refine ⟨by rw [(hcp _ (code_mem Rd q hq)).1]; rfl, ?_, fun e he => ⟨?_, ?_, ?_, ?_⟩⟩
    · unfold Reading.allCodeCols at hac
      rw [List.nodup_flatMap] at hac
      exact hac.1 _ (code_mem Rd q hq)
    · intro h'
      exact hdis _ hanc _ (List.mem_cons_of_mem _ (List.mem_append_left _ (code_col_mem hq he))) h'.symm
    · exact code_cols_ne hRd (show q ≠ 0 by omega) hq hlen0 he hnmem
    · intro h'
      have h'' : e.2 = Rd.constCol := h'
      exact hcnot (List.mem_append_left _ (h'' ▸ code_col_mem hq he))
    · intro hp
      change e.2 ∈ poolOf (hostC vq Kn Ks d F) Rd at hp
      simp only [poolOf, List.mem_filter] at hp
      obtain ⟨-, hp⟩ := hp
      have h1 : (Rd.cols ++ Rd.codes.flatMap fun cp => cp.cols.map (·.2)).contains e.2 = true :=
        List.contains_iff_mem.mpr (List.mem_append_right _ (code_col_mem hq he))
      rw [h1] at hp
      simp at hp
  · intro q q' hq1 hq2 hq1' hq2' hqq e he e' he'
    exact code_cols_ne hRd hqq (by omega) (by omega) he he'
  · intro c hc
    have hc' : c ∈ poolOf (hostC vq Kn Ks d F) Rd := hc
    refine ⟨rfl, fun h' => hpa ?_, fun h' => hpn ?_, fun h' => hpc ?_⟩
    · have h'' : c = Rd.anchor := h'
      exact h'' ▸ hc'
    · have h'' : c = nameColOf Rd (.B P) := h'
      exact h'' ▸ hc'
    · have h'' : c = Rd.constCol := h'
      exact h'' ▸ hc'

/-- **`TemplateOK` for Template B**, from the producers of the jobs and the bf16 bridge for Template B: every unit of a well-formed
program with sums of a well-formed reading is made by `mkUnit`, and at every mark row that calls it its stages run exactly and its
writer writes its answer -/
theorem templateB_ok' {vq Kn Ks d F : ℕ} (Rd : Reading) (lib : AnsLib) (hRd : Rd.wfB vq d = true) (P : ProgB)
    (hwf : (Prog.B P).wfB Rd = true) (hEU : EvalUnitsB) (hWU : WriterUnitsB)
    (hprod : ∀ (C : Ctx) (codes : ℕ → Codes) (first : ℕ), TBHyps C P codes → TBProducer C P codes first) :
    TemplateOK (hostC vq Kn Ks d F) Rd lib d vq (.B P) := by
  intro stages hps
  have hwfB : P.wfB Rd = true := hwf
  have hH := progB_hyps hRd hwfB hps
  have hnc : (Rd.code 1).cols.lookup P.name = some (nameColOf Rd (.B P)) := progStages_name hps
  obtain ⟨hW, hWl, -, -, -, hall⟩ := ProgB.wfB_spec Rd P hwfB
  obtain ⟨s, hb, hsq⟩ := progStages_sqB hps
  have hchk := progStages_checks hps
  have hkeys := progStages_keys hps
  -- the steps of the build
  have hbB : buildProgramB (hostC vq Kn Ks d F) Rd lib (poolOf (hostC vq Kn Ks d F) Rd) P = .ok (stages, s) := hb
  unfold buildProgramB at hbB
  simp only [hnc] at hbB
  obtain ⟨⟨⟨z, labels, layer⟩, s1⟩, h1, h2⟩ := bind_ok hbB
  obtain ⟨wu, hwu, h3⟩ := bind_ok h2
  cases h3
  have hP := hprod _ _ Rd.first hH z labels layer s1 h1
  -- the stages as layers of the builder state
  have hslen : (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]).length =
      layer - Rd.first + 1 := by simp
  have hstk : ∀ k, k < layer - Rd.first →
      (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]).getD k [] = unitsAt s1 (Rd.first + k) := by
    intro k hk
    rw [List.getD_append _ _ _ _ (by simp; exact hk), getD_range_map _ _ _ _ hk]
  have hlast' : (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]).getD
      (layer - Rd.first) [] = wu := by
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  have hlast : (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]).getD
      ((((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]).length - 1) [] = wu := by
    rw [hslen, Nat.add_sub_cancel]
    exact hlast'
  have hsa : ∀ (val : ℕ → ℤ) k, k ≤ layer - Rd.first → stateAfter Rd.sig Rd.anchor
      (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]) val k =
      runStages Rd.sig Rd.anchor s1 Rd.first val k := by
    intro val k hk
    exact stateAfter_runStages Rd.sig Rd.anchor _ s1 Rd.first val (layer - Rd.first) (fun i hi => hstk i hi) k hk
  -- the classes of every place are not empty
  have hne : ∀ q, 1 ≤ q → q ≤ P.W → P.cls q ≠ [] := by
    intro q hq1 hq2 h0
    have h1' := (hall (q - 1) (by omega)).2.1
    rw [show q - 1 + 1 = q by omega, h0] at h1'
    simp at h1'
  -- the implicit classes, and an integer state at which the program reads them
  have himp := Prog.implicit_of_wfB Rd (.B P) hwf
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
  obtain ⟨valI, hvalI⟩ : ∃ valI : ℕ → ℤ, ∀ c, valI c = if c = nameColOf Rd (.B P) ∨ c = Rd.constCol then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hlen0 : 0 < Rd.codes.length := by omega
  have hnmem : (P.name, nameColOf Rd (.B P)) ∈ (Rd.code (0 + 1)).cols := lookup_mem _ _ _ hnc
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
    have h1' : col ≠ nameColOf Rd (.B P) :=
      code_cols_ne hRd (show q ≠ 0 by omega) hq hlen0 hmem hnmem
    have h2' : col ≠ Rd.constCol := fun h => hconst_code (h ▸ code_col_mem hq hmem)
    rw [if_neg (by push_neg; exact ⟨h1', h2'⟩)]
  have hpoolI : ∀ c ∈ poolOf (hostC vq Kn Ks d F) Rd, valI c = 0 := by
    intro c hc
    rw [hvalI, if_neg]
    rintro (h | h)
    · exact hH.nn (h ▸ hc : nameColOf Rd (.B P) ∈ poolOf (hostC vq Kn Ks d F) Rd)
    · exact hH.cn (h ▸ hc : Rd.constCol ∈ poolOf (hostC vq Kn Ks d F) Rd)
  have hnameI : valI (nameColOf Rd (.B P)) = 1 := by rw [hvalI]; simp
  have hconstI : valI Rd.constCol = 1 := by rw [hvalI]; simp
  have hclsI' : ∀ q, 1 ≤ q → q ≤ P.W → clsI q ∈ P.cls q := fun q h1 h2 => (hclsI_mem q h1 h2).1
  -- every unit is made by mkUnit (at the state where the program reads its implicit classes)
  have hmade : ∀ st ∈ (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]), ∀ u ∈ st,
      MadeOK Rd (nameColOf Rd (.B P)) u := by
    obtain ⟨hFz, hl256, hfl, J, σ, hJ, hz0, hzl, -, -⟩ := hP clsI valI hclsI' hvalIc hpoolI hnameI hconstI
    intro st hst u hu
    obtain ⟨k, hk, hkst⟩ := List.mem_iff_getElem.mp hst
    have hkst' : (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]).getD k [] = st := by
      rw [List.getD_eq_getElem _ _ hk]
      exact hkst
    rw [hslen] at hk
    by_cases hk1 : k < layer - Rd.first
    · rw [hstk k hk1] at hkst'
      obtain ⟨col, hUA⟩ := (tbj_units hJ hpoolI hEU hH.na hH.ca hH.nexp hnameI hconstI hH.nn hH.cn k hk1).1 u
        (by rw [hkst']; exact hu)
      obtain ⟨gL, uL, down, hmk, hg, hu', -⟩ := hUA.made
      exact ⟨_, gL, uL, down, hmk, hg, hu', rfl, rfl, rfl, rfl, hH.nexp⟩
    · have hkl : k = layer - Rd.first := by omega
      have hwst : st = wu := by
        rw [← hkst', hkl, hlast']
      have hzl' : z.eval (runStages Rd.sig Rd.anchor s1 Rd.first valI (layer - Rd.first)) < labels.length := hzl
      have hz255 : z.eval (runStages Rd.sig Rd.anchor s1 Rd.first valI (layer - Rd.first)) ≤ 255 := by
        have : (labels.length : ℤ) ≤ 256 := by exact_mod_cast hl256
        linarith
      obtain ⟨gL, uL, down, hmk, hg, hu', -⟩ := hWU _ lib z labels wu _ hwu hFz hz255 u (by rw [← hwst]; exact hu)
      exact ⟨_, gL, uL, down, hmk, hg, hu', rfl, rfl, rfl, rfl, hH.nexp⟩
  -- the static facts of every unit
  have hstat : ∀ st ∈ (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]), ∀ u ∈ st,
      UnitStatic Rd d vq (nameColOf Rd (.B P)) u :=
    fun st hst u hu => unitStatic_of_made hRd (hmade st hst u hu) (hkeys st hst u hu) (hchk st hst u hu).2.2.2
  refine ⟨hmade, fun val0 cls hMV hsq0 => ?_⟩
  -- the run at a mark row that calls the program
  have hcls : ∀ q, 1 ≤ q → q ≤ P.W → cls q ∈ P.cls q := fun q h1 h2 => hMV.mem q h1 (hne q h1 h2)
  have hval : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, ∀ col, (Rd.code (q + 1)).cols.lookup nm = some col →
      val0 col = if nm = cls q then 1 else 0 := fun q h1 _ => hMV.codes q h1
  obtain ⟨hFz, hl256, hfl, J, σ, hJ, hz0, hzl, hzh, hlab⟩ := hP cls val0 hcls hval hMV.pool hMV.name hMV.const
  have hzo : ∀ c, val0 c = 0 ∨ val0 c = 1 := hMV.zo
  have hrun' : ∀ n, n ≤ layer - Rd.first → ∀ c, runStages Rd.sig Rd.anchor s1 Rd.first val0 n c =
      if (∃ x ∈ J, x.1.col = c ∧ x.1.L < Rd.first + n) then σ c else val0 c := tbj_run hJ hMV.pool
  have hz0' : 0 ≤ z.eval (runStages Rd.sig Rd.anchor s1 Rd.first val0 (layer - Rd.first)) := hz0
  have hzl' : z.eval (runStages Rd.sig Rd.anchor s1 Rd.first val0 (layer - Rd.first)) < labels.length := hzl
  have hzh' : z.eval (runStages Rd.sig Rd.anchor s1 Rd.first val0 (layer - Rd.first)) ≤
      z.hi.getD ((labels.length : ℤ) - 1) := hzh
  have hlab' : labels.getD (z.eval (runStages Rd.sig Rd.anchor s1 Rd.first val0 (layer - Rd.first))).toNat none =
      P.lookup (P.sums cls) := hlab
  have hstA : ∀ k, k ≤ layer - Rd.first → ∀ c,
      stateAfter Rd.sig Rd.anchor (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]) val0 k c =
        runStages Rd.sig Rd.anchor s1 Rd.first val0 k c := fun k hk c => by rw [hsa val0 k hk]
  have hkeepN : ∀ k, k ≤ layer - Rd.first → runStages Rd.sig Rd.anchor s1 Rd.first val0 k (nameColOf Rd (.B P)) = 1 := by
    intro k hk
    rw [hrun' k hk, if_neg (fun ⟨x, hx, hxc, _⟩ =>
      hH.nn (hxc ▸ hJ.pool x hx : nameColOf Rd (.B P) ∈ poolOf (hostC vq Kn Ks d F) Rd))]
    exact hMV.name
  have hkeepC : ∀ k, k ≤ layer - Rd.first → runStages Rd.sig Rd.anchor s1 Rd.first val0 k Rd.constCol = 1 := by
    intro k hk
    rw [hrun' k hk, if_neg (fun ⟨x, hx, hxc, _⟩ =>
      hH.cn (hxc ▸ hJ.pool x hx : Rd.constCol ∈ poolOf (hostC vq Kn Ks d F) Rd))]
    exact hMV.const
  have hU := tbj_units hJ hMV.pool hEU hH.na hH.ca hH.nexp hMV.name hMV.const hH.nn hH.cn
  refine ⟨stateAfter Rd.sig Rd.anchor (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu])
    val0, ⟨rfl, by simp, fun k hk u hu => ?_, fun k hk u hu ch => ?_, fun k hk ch => ?_, fun k hk ch => ?_,
      fun k hk ch hch => ?_, fun k hk c => ?_, fun k hk => ?_, fun k hk c hc => ?_, fun u hu => ?_, ?_⟩⟩
  · -- the units of a stage
    rw [hslen] at hk
    have hk' : k < layer - Rd.first := by omega
    rw [hstk k hk'] at hu
    obtain ⟨col, hUA⟩ := (hU k hk').1 u hu
    obtain ⟨gL, uL, down, hmk, hg, hu', hgL, hmb, hprod', -⟩ := hUA.made
    have hst' : unitsAt s1 (Rd.first + k) ∈ (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]) :=
      List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk', rfl⟩)
    obtain ⟨c1, c2, c3, -⟩ := hchk _ hst' u hu
    rw [hsa val0 k (by omega)]
    exact unitOK_called Rd (hstat _ hst' u hu) c1 c2 c3 hH.na hH.ca _ (tbj_range hJ hMV.pool hzo k (by omega))
      (hkeepN k (by omega)) (hkeepC k (by omega)) _ gL uL down hmk hg hu' rfl rfl rfl rfl hH.nexp hgL hmb hprod'
  · -- whole multiples of 2^-14
    rw [hslen] at hk
    have hk' : k < layer - Rd.first := by omega
    rw [hstk k hk'] at hu
    rw [hsa val0 k (by omega)]
    exact (hU k hk').2.1 u hu ch
  · -- the 24-bit budget
    rw [hslen] at hk
    have hk' : k < layer - Rd.first := by omega
    rw [hstk k hk', hsa val0 k (by omega)]
    exact (hU k hk').2.2 ch
  · -- every stage adds exactly the change of the state
    rw [hslen] at hk
    have hk' : k < layer - Rd.first := by omega
    rw [hstk k hk', hsa val0 k (by omega), hsa val0 (k + 1) (by omega)]
    exact tbj_step hJ hMV.pool k hk' ch
  · -- changes only where the state was 0
    rw [hslen] at hk
    have hk' : k < layer - Rd.first := by omega
    rw [hsa val0 k (by omega), hsa val0 (k + 1) (by omega)] at hch
    rw [hsa val0 k (by omega)]
    exact (tbj_fresh hJ hMV.pool k hk' ch hch).1
  · -- every value at most 255 in size
    rw [hslen] at hk
    rw [hsa val0 k (by omega)]
    exact tbj_range hJ hMV.pool hzo k (by omega) c
  · -- the squares
    rw [hslen] at hk
    rw [hsa val0 k (by omega)]
    have h1' : ∑ c : Fin d, (runStages Rd.sig Rd.anchor s1 Rd.first val0 k c.val) ^ 2 ≤
        ∑ c : Fin d, (val0 c.val) ^ 2 + (((s1.codeMax.map fun e => e.2 ^ 2).sum : ℕ) : ℤ) :=
      tbj_sq hJ hMV.pool d k (by omega)
    have h2' : (Rd.codes.length : ℤ) + 1 + (((s1.codeMax.map fun e => e.2 ^ 2).sum : ℕ) : ℤ) ≤ 2 ^ 19 := by
      exact_mod_cast hsq
    linarith
  · -- the states change only in the pool
    rw [hslen] at hk
    rw [hsa val0 k (by omega)] at hc
    by_contra hp
    apply hc
    rw [hrun' k (by omega), if_neg (fun ⟨x, hx, hxc, _⟩ => hp (hxc ▸ hJ.pool x hx))]
  · -- the units of the writer
    rw [hlast] at hu
    have hz255 : z.eval (runStages Rd.sig Rd.anchor s1 Rd.first val0 (layer - Rd.first)) ≤ 255 := by
      have : (labels.length : ℤ) ≤ 256 := by exact_mod_cast hl256
      linarith
    obtain ⟨gL, uL, down, hmk, hg, hu', hgL, hmb, hprod'⟩ := hWU _ lib z labels wu _ hwu hFz hz255 u hu
    have hst' : wu ∈ (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]) :=
      List.mem_append_right _ (List.mem_singleton.mpr rfl)
    obtain ⟨c1, c2, c3, -⟩ := hchk _ hst' u hu
    rw [hslen, Nat.add_sub_cancel, hsa val0 _ le_rfl]
    exact unitOK_called Rd (hstat _ hst' u hu) c1 c2 c3 hH.na hH.ca _ (tbj_range hJ hMV.pool hzo _ le_rfl)
      (hkeepN _ le_rfl) (hkeepC _ le_rfl) _ gL uL down hmk hg hu' rfl rfl rfl rfl hH.nexp hgL hmb hprod'
  · -- the writer and the answer
    have hw : stateAfter Rd.sig Rd.anchor (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu])
        val0 ((((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]).length - 1) =
        runStages Rd.sig Rd.anchor s1 Rd.first val0 (layer - Rd.first) := by
      rw [hslen, Nat.add_sub_cancel]
      exact hsa val0 _ le_rfl
    unfold WriterOf
    rw [hlast, hw]
    refine ⟨labels, (z.eval (runStages Rd.sig Rd.anchor s1 Rd.first val0 (layer - Rd.first))).toNat,
      ⟨_, z, hwu, rfl, rfl, rfl, rfl, rfl, hH.nexp, hFz, (Int.toNat_of_nonneg hz0').symm, ?_, ?_⟩, hlab'⟩
    · rw [Int.toNat_of_nonneg hz0']
      exact hzh'
    · omega

end VC
