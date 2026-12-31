/-
VC.ReadMark: the reading row at a mark that calls a program P gives P its classes: the code column of a class of a place of P holds
1 exactly when the class is the one P sees there (`clsAt`, `classAtL`), so the reading row's integer state is a `MarkVal` for P
(`readVal_markVal`).
-/
import VC.ReadCallee

open B16 NetSem NetSem2

namespace VC

/-- the classes that a program sees at the mark q: at its place k the class of the token at reading place k + 1 -/
def clsAt (Rd : Reading) (P : Prog) {V T : ℕ} (ts : Fin T → Fin V) (q : Fin T) : ℕ → String :=
  fun k => classAtL Rd (P.cls k) k (tokAt ts q (k + 1))

/-- **the code column of a class of reading place j holds 1 in the reading row exactly when the class is read there** -/
theorem readVal_code {vq d : ℕ} (Rd : Reading) (hRd : Rd.wfB vq d = true) {V T : ℕ} (ts : Fin T → Fin V) (q : Fin T)
    (k : ℕ) (nm : String) (col : ℕ) (hcol : (Rd.code (k + 1)).cols.lookup nm = some col) :
    readVal Rd ts q col = 1 ↔ readName Rd (k + 1) (tokAt ts q (k + 1)) = some nm := by
  obtain ⟨-, hcp, hnd, -, -, -⟩ := wfB_spec hRd
  have hmem : (nm, col) ∈ (Rd.code (k + 1)).cols := lookup_mem _ _ _ hcol
  have hk : k < Rd.codes.length := by
    by_contra hk
    have hc1 : (Rd.code (k + 1)).cols = [] := by
      unfold Reading.code
      rw [Nat.add_sub_cancel, List.getD_eq_default _ _ (by omega)]
      rfl
    rw [hc1] at hmem
    simp at hmem
  rw [List.nodup_append, List.nodup_cons, List.nodup_append] at hnd
  obtain ⟨-, ⟨hcc, hac, -, -⟩, -⟩ := hnd
  unfold Reading.allCodeCols at hcc hac
  rw [List.nodup_flatMap] at hac
  obtain ⟨hac1, hac2⟩ := hac
  have hcodek : ∀ i (hi : i < Rd.codes.length), Rd.code (i + 1) = Rd.codes[i] := by
    intro i hi
    unfold Reading.code
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi]
  have hne : col ≠ Rd.constCol := by
    intro h
    apply hcc
    rw [List.mem_append, List.mem_flatMap]
    left
    exact ⟨Rd.code (k + 1), code_mem Rd k hk, List.mem_map.mpr ⟨(nm, col), hmem, h⟩⟩
  constructor
  · intro h1
    unfold readVal at h1
    rw [if_neg hne] at h1
    split_ifs at h1 with h2
    · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨i, hi, e, he, hec, hrn⟩ := h2
      have hik : i = k := by
        by_contra hne'
        have h3 : col ∈ Rd.codes[k].cols.map (·.2) := by
          rw [← hcodek k hk]; exact List.mem_map.mpr ⟨(nm, col), hmem, rfl⟩
        have h4 : col ∈ Rd.codes[i].cols.map (·.2) := by
          rw [← hcodek i hi]; exact List.mem_map.mpr ⟨e, he, hec⟩
        rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
        · exact List.pairwise_iff_getElem.mp hac2 i k hi hk hlt h4 h3
        · exact List.pairwise_iff_getElem.mp hac2 k i hk hi hlt h3 h4
      subst hik
      have heq : e = (nm, col) := eq_of_nodup_map (·.2) (hac1 _ (code_mem Rd i hk)) he hmem hec
      rw [heq] at hrn
      exact hrn
    · simp at h1
  · intro h1
    unfold readVal
    rw [if_neg hne, if_pos]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    exact ⟨k, hk, (nm, col), hmem, rfl, h1⟩

/-- a well-formed program has at every place an implicit class (one without a code column) -/
theorem Prog.implicit_of_wfB (Rd : Reading) (P : Prog) (hwf : P.wfB Rd = true) :
    ∀ k, 1 ≤ k → P.cls k ≠ [] → ∃ x ∈ P.cls k, (Rd.code (k + 1)).cols.lookup x = none := by
  intro k hk hne
  -- the place lies within the program's width, where exactly one class has no code column
  have key : ∀ (W : ℕ) (classes : List (List String)) (cls : ℕ → List String),
      (∀ p, cls p = classes.getD (p - 1) []) → classes.length = W →
      (∀ i < W, ((cls (i + 1)).filter fun nm => ((Rd.code (i + 2)).cols.lookup nm).isNone).length = 1) →
      cls k ≠ [] → ∃ x ∈ cls k, (Rd.code (k + 1)).cols.lookup x = none := by
    intro W classes cls hcls hlen hone hne'
    have hkW : k - 1 < W := by
      by_contra h
      apply hne'
      rw [hcls k, List.getD_eq_default _ _ (by omega)]
    have h1 := hone (k - 1) hkW
    rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at h1
    obtain ⟨x, hx⟩ : ∃ x, x ∈ (cls k).filter fun nm => ((Rd.code (k + 1)).cols.lookup nm).isNone := by
      rcases hf : (cls k).filter (fun nm => ((Rd.code (k + 1)).cols.lookup nm).isNone) with _ | ⟨x, _⟩
      · rw [hf] at h1; simp at h1
      · exact ⟨x, List.mem_cons_self⟩
    rw [List.mem_filter] at hx
    exact ⟨x, hx.1, Option.isNone_iff_eq_none.mp hx.2⟩
  cases P with
  | A Pa =>
    unfold Prog.wfB ProgA.wfB at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hwf
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hlen⟩, -⟩, -⟩, hall⟩ := hwf
    exact key Pa.W Pa.classes (Prog.cls (.A Pa)) (fun p => rfl) hlen (fun i hi => (hall i hi).1.1.2) hne
  | B Pb =>
    unfold Prog.wfB ProgB.wfB at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hwf
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hlen⟩, -⟩, hall⟩ := hwf
    exact key Pb.W Pb.classes (Prog.cls (.B Pb)) (fun p => rfl) hlen (fun i hi => (hall i hi).1.2) hne

/-- **the reading row's integer state at a mark that calls P is a `MarkVal` for P with the classes P sees** -/
theorem readVal_markVal {vq Kn Ks d F : ℕ} (Rd : Reading) (hRd : Rd.wfB vq d = true) (P : Prog) (hwf : P.wfB Rd = true)
    {V T : ℕ} (ts : Fin T → Fin V) (q : Fin T) (hname : readVal Rd ts q (nameColOf Rd P) = 1) :
    MarkVal (hostC vq Kn Ks d F) Rd P (readVal Rd ts q) (clsAt Rd P ts q) := by
  have himp := Prog.implicit_of_wfB Rd P hwf
  -- the implicit class of a place with classes
  have hfind : ∀ k, 1 ≤ k → P.cls k ≠ [] → ∃ x, ((P.cls k).find? fun nm => ((Rd.code (k + 1)).cols.lookup nm).isNone) =
      some x ∧ x ∈ P.cls k ∧ (Rd.code (k + 1)).cols.lookup x = none := by
    intro k hk hne
    obtain ⟨y, hy, hyl⟩ := himp k hk hne
    cases hf : (P.cls k).find? (fun nm => ((Rd.code (k + 1)).cols.lookup nm).isNone) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simp [hyl]) (hf y hy)
    | some x =>
      have hx := List.find?_some hf
      exact ⟨x, rfl, List.mem_of_find?_eq_some hf, Option.isNone_iff_eq_none.mp hx⟩
  refine ⟨hname, readVal_const Rd ts q, fun k hk nm hnm col hcol => ?_, fun k hk hne => ?_, fun c hc => ?_,
    readVal_zo Rd ts q⟩
  · -- the code columns of the classes of place k
    have hne : P.cls k ≠ [] := List.ne_nil_of_mem hnm
    obtain ⟨x, hxf, hxm, hxl⟩ := hfind k hk hne
    have hxnm : x ≠ nm := by
      intro h
      rw [h, hcol] at hxl
      cases hxl
    have hiff := readVal_code Rd hRd ts q k nm col hcol
    unfold clsAt classAtL
    simp only [hxf, Option.getD_some]
    cases hrn : readName Rd (k + 1) (tokAt ts q (k + 1)) with
    | none =>
      dsimp only
      rw [if_neg (Ne.symm hxnm)]
      rcases readVal_zo Rd ts q col with h | h
      · exact h
      · rw [hiff, hrn] at h; cases h
    | some nm' =>
      dsimp only
      by_cases hnn : nm' = nm
      · subst hnn
        have hcon : (P.cls k).contains nm' = true := List.contains_iff_mem.mpr hnm
        simp only [hcon, ↓reduceIte]
        exact hiff.mpr hrn
      · have h0 : readVal Rd ts q col = 0 := by
          rcases readVal_zo Rd ts q col with h | h
          · exact h
          · rw [hiff, hrn] at h
            exact absurd (Option.some.inj h) hnn
        rw [h0]
        by_cases hc : (P.cls k).contains nm' = true
        · simp only [hc, ↓reduceIte]
          rw [if_neg (fun h => hnn h.symm)]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          rw [if_neg (fun h => hxnm h.symm)]
  · -- the class P sees is one of its classes
    obtain ⟨x, hxf, hxm, -⟩ := hfind k hk hne
    unfold clsAt classAtL
    simp only [hxf, Option.getD_some]
    cases readName Rd (k + 1) (tokAt ts q (k + 1)) with
    | none => dsimp only; exact hxm
    | some nm' =>
      dsimp only
      split_ifs with h1
      · exact List.contains_iff_mem.mp h1
      · exact hxm
  · -- the pool holds 0
    unfold readVal
    split_ifs with h1 h2
    · exact absurd (h1 ▸ hc) (pool_not_const Rd hRd)
    · exfalso
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨i, hi, e, he, hec, -⟩ := h2
      simp only [poolOf, List.mem_filter] at hc
      obtain ⟨-, hc⟩ := hc
      have h3 : (Rd.cols ++ Rd.codes.flatMap fun cp => cp.cols.map (·.2)).contains c = true := by
        apply List.contains_iff_mem.mpr
        apply List.mem_append_right
        rw [List.mem_flatMap]
        exact ⟨Rd.code (i + 1), code_mem Rd i hi, List.mem_map.mpr ⟨e, he, hec⟩⟩
      rw [h3] at hc
      simp at hc
    · rfl

end VC
