/-
VC.ProgramABridge: the facts of the bf16 bridge for the automaton stages of a Template A program (`buildProgramA`) at a mark where it
is called: every stage's units meet M2 at the program's integer state, write whole multiples of 2^-14 within the 24-bit budget, add
exactly the change of the state, and change only fresh pool columns, into states below S (`programA_stages`).  The integer state of
a mark after k stages (`stateAfter`) is that of `runStages` over the builder's layers.
-/
import VC.TemplateABridge
import VC.ProgramA

open B16 NetSem NetSem2

namespace VC

open VC.TB

/-- the context in which `buildProgramA` compiles a program -/
def ctxA (M : HostC) (Rd : Reading) (pool : List ℕ) (nameCol : ℕ) : Ctx :=
  { d := M.d, sig := Rd.sig, anchor := Rd.anchor, pool, upl := M.upl, vetoZero := M.vetoZero, Kv := M.Kv,
    nameCol, nameExp := (Rd.code 1).exp, constCol := Rd.constCol }

/-- the integer state of a mark after the first k stages of a program (exact when the stages are) -/
def stateAfter (sig anchor : ℕ) (st : List (List SUnit)) (val0 : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => val0
  | k + 1 => fun c => (stageVal sig anchor (st.getD k []) (stateAfter sig anchor st val0 k) c).floor

theorem stateAfter_runStages (sig anchor : ℕ) (st : List (List SUnit)) (s : BState) (first : ℕ) (val0 : ℕ → ℤ) (n : ℕ)
    (h : ∀ i < n, st.getD i [] = unitsAt s (first + i)) :
    ∀ k, k ≤ n → stateAfter sig anchor st val0 k = runStages sig anchor s first val0 k
  | 0, _ => rfl
  | k + 1, hk => by
    funext c
    show (stageVal sig anchor (st.getD k []) (stateAfter sig anchor st val0 k) c).floor =
      (stageVal sig anchor (unitsAt s (first + k)) (runStages sig anchor s first val0 k) c).floor
    rw [h k (by omega), stateAfter_runStages sig anchor st s first val0 n h k (by omega)]

/-- **the automaton stages of a Template A program at a mark where it is called, in bf16**: the facts of the bridge, stage by stage -/
theorem programA_stages (M : HostC) (Rd : Reading) (lib : AnsLib) (pool : List ℕ) (P : ProgA)
    (stages : List (List SUnit)) (s : BState) (hb : buildProgramA M Rd lib pool P = .ok (stages, s))
    (nameCol : ℕ) (hnc : (Rd.code 1).cols.lookup P.name = some nameCol)
    (hna : nameCol ≠ Rd.anchor) (hca : Rd.constCol ≠ Rd.anchor) (hnexp : (Rd.code 1).exp = CODE_EXP)
    (hpnd : pool.Nodup) (hpa : Rd.anchor ∉ pool) (hpn : nameCol ∉ pool) (hpc : Rd.constCol ∉ pool)
    (hcodes : ∀ q, 1 ≤ q → q ≤ P.W → (Rd.code (q + 1)).exp = CODE_EXP ∧ ((Rd.code (q + 1)).cols.map (·.2)).Nodup ∧
      ∀ e ∈ (Rd.code (q + 1)).cols, e.2 ≠ Rd.anchor ∧ e.2 ∉ pool)
    (hW : 1 ≤ P.W) (hS : P.start < P.S) (hS16 : P.S ≤ 16)
    (hwf : ∀ q, 1 ≤ q → q ≤ P.W → (P.cls q).Nodup ∧ ∀ st < P.S, ∀ nm ∈ P.cls q,
      (((P.delta.getD (q - 1) []).getD st []).lookup nm).isSome ∧ P.step q st nm < P.S)
    (cls : ℕ → String) (hcls : ∀ q, 1 ≤ q → q ≤ P.W → cls q ∈ P.cls q) (val : ℕ → ℤ)
    (hval : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, ∀ col, (Rd.code (q + 1)).cols.lookup nm = some col →
      val col = if nm = cls q then 1 else 0)
    (hpool : ∀ c ∈ pool, val c = 0) (hname : val nameCol = 1) (hconst : val Rd.constCol = 1) :
    ∀ k, k + 1 < stages.length →
      (∀ u ∈ stages.getD k [], ∃ col, UnitAt (ctxA M Rd pool nameCol) (stateAfter Rd.sig Rd.anchor stages val k) col u) ∧
      (∀ ch, ((stages.getD k []).map fun u =>
        |SUnit.contrib Rd.sig Rd.anchor u (stateAfter Rd.sig Rd.anchor stages val k) ch|).sum ≤ 2 ^ 24 * pow2 (-14)) ∧
      (∀ u ∈ stages.getD k [], ∀ ch, ∃ z : ℤ,
        SUnit.contrib Rd.sig Rd.anchor u (stateAfter Rd.sig Rd.anchor stages val k) ch = z * pow2 (-14)) ∧
      (∀ ch, ((stages.getD k []).map fun u => SUnit.contrib Rd.sig Rd.anchor u (stateAfter Rd.sig Rd.anchor stages val k) ch).sum =
        ((stateAfter Rd.sig Rd.anchor stages val (k + 1) ch - stateAfter Rd.sig Rd.anchor stages val k ch : ℤ) : ℚ) *
          pow2 (-14)) ∧
      (∀ ch, stateAfter Rd.sig Rd.anchor stages val (k + 1) ch ≠ stateAfter Rd.sig Rd.anchor stages val k ch →
        stateAfter Rd.sig Rd.anchor stages val k ch = 0) ∧
      (∀ ch, stateAfter Rd.sig Rd.anchor stages val (k + 1) ch ≠ stateAfter Rd.sig Rd.anchor stages val k ch →
        ch ∈ pool ∧ ch ∈ s.used ∧ 0 ≤ stateAfter Rd.sig Rd.anchor stages val (k + 1) ch ∧
          stateAfter Rd.sig Rd.anchor stages val (k + 1) ch < P.S) := by
  -- the steps of the build
  unfold buildProgramA at hb
  simp only [hnc] at hb
  obtain ⟨⟨⟨z, labels, layer⟩, s1⟩, h1, h2⟩ := bind_ok hb
  obtain ⟨wu, hwu, h3⟩ := bind_ok h2
  cases h3
  -- M5's layers for the renumbered automaton
  obtain ⟨-, -, hlayA, -⟩ := automaton_right (ctxA M Rd pool nameCol)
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
  -- the stages are the builder's layers
  have hgetD : ∀ i < layer - Rd.first,
      (((List.range (layer - Rd.first)).map fun i => unitsAt s1 (Rd.first + i)) ++ [wu]).getD i [] =
        unitsAt s1 (Rd.first + i) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_map,
      List.getElem_range]
  intro k hk
  have hkn : k < layer - Rd.first := by simp at hk; omega
  have hsA := stateAfter_runStages Rd.sig Rd.anchor _ s1 Rd.first val (layer - Rd.first) hgetD
  rw [hgetD k hkn, hsA k hkn.le, hsA (k + 1) hkn]
  -- the columns off the pool keep their values
  have hoff : ∀ n, n ≤ layer - Rd.first → ∀ c, c ∉ pool → runStages Rd.sig Rd.anchor s1 Rd.first val n c = val c := by
    intro n hn c hc
    have e := runStages_keep Rd.sig Rd.anchor s1 Rd.first val 0 c n (fun n' _ hn' u hu => by
      obtain ⟨jl, A', -, hus, hjs⟩ := hlayA (Rd.first + n') (by omega) (by omega)
      rw [hus] at hu
      obtain ⟨j, hj, hju⟩ := List.mem_flatMap.mp hu
      obtain ⟨hjp, -, -, hdn, -⟩ := hjs j hj
      exact hdn u hju c (fun e' => hc (e' ▸ hjp)))
    rw [Nat.zero_add] at e
    rw [e]
    rfl
  -- one layer of M5
  obtain ⟨jl, A', hnd, hus, hjs⟩ := hlayA (Rd.first + k) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at hjs
  have hF := layer_factsA (ctxA M Rd pool nameCol) (noAnswerFirst P).S hS16 hna hca hnexp
    (unitsAt s1 (Rd.first + k)) (runStages Rd.sig Rd.anchor s1 Rd.first val k)
    (runStages Rd.sig Rd.anchor s1 Rd.first val (k + 1))
    (by rw [show (ctxA M Rd pool nameCol).nameCol = nameCol from rfl, hoff k hkn.le nameCol hpn]; exact hname)
    (by rw [show (ctxA M Rd pool nameCol).constCol = Rd.constCol from rfl, hoff k hkn.le Rd.constCol hpc]; exact hconst)
    (fun c => rfl) jl A' hnd hus
    (fun j hj => by
      obtain ⟨-, -, h0, hdn, hprov⟩ := hjs j hj
      exact ⟨h0, hdn, hprov⟩)
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hF
  refine ⟨f1, f2, f3, f4, f5, fun ch hne => ?_⟩
  obtain ⟨g1, g2, j, hj, hjc⟩ := f6 ch hne
  exact ⟨hjc ▸ (hjs j hj).1, hjc ▸ (hjs j hj).2.1, g1, g2⟩

end VC
