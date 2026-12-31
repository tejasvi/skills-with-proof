/-
VC.ReadCallee: which program a mark calls, as the reading row's name columns say.  The name column of a program holds 1 in the
reading row exactly when the token just before the mark is the program's name (`readVal_name`, `name_match`); in a valid file at most
one program matches, the one the file calls (`calleeIdx`, `callee_name_cols`, `callee_eq`).
-/
import VC.ReadBase

open B16 NetSem NetSem2

namespace VC

/-- what `Reading.wfB` says of the tokens of every reading place -/
theorem wfB_toks {Rd : Reading} {vq d : ℕ} (h : Rd.wfB vq d = true) :
    Rd.codes.length = Rd.toks.length ∧ ∀ i < Rd.codes.length,
      (Rd.toks.getD i []).map (·.1) = (Rd.code (i + 1)).cols.map (·.1) ∧ ((Rd.toks.getD i []).map (·.2)).Nodup := by
  unfold Reading.wfB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h2⟩, -⟩, -⟩, h5⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact ⟨h2, fun i hi => h5 i hi⟩

theorem lookup_none_str {β : Type} : ∀ (l : List (String × β)) (k : String), l.lookup k = none → ∀ b, (k, b) ∉ l
  | [], _, _, _, hb => by simp at hb
  | (k', b') :: l, k, h, b, hb => by
    by_cases hk : k = k'
    · subst hk
      simp [List.lookup] at h
    · have hb' : (k == k') = false := beq_false_of_ne hk
      simp only [List.lookup, hb'] at h
      rcases List.mem_cons.mp hb with e | hb2
      · exact hk (Prod.mk.inj e).1
      · exact lookup_none_str l k h b hb2

/-- two entries of a list with distinct keys (resp. values) and the same key (resp. value) are the same -/
theorem eq_of_nodup_map {α β : Type} (f : α → β) {l : List α} (hnd : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (h : f a = f b) : a = b :=
  List.inj_on_of_nodup_map hnd ha hb h

/-- **the name column of a class of place 1 holds 1 in the reading row exactly when the class is read at place 1** -/
theorem readVal_name {vq d : ℕ} (Rd : Reading) (hRd : Rd.wfB vq d = true) {V T : ℕ} (ts : Fin T → Fin V) (q : Fin T)
    (nm : String) (nc : ℕ) (hnc : (Rd.code 1).cols.lookup nm = some nc) :
    readVal Rd ts q nc = 1 ↔ readName Rd 1 (tokAt ts q 1) = some nm := by
  obtain ⟨-, hcp, hnd, -, -, -⟩ := wfB_spec hRd
  have hmem : (nm, nc) ∈ (Rd.code 1).cols := lookup_mem _ _ _ hnc
  -- the reading has a place 1
  have hlen : 0 < Rd.codes.length := by
    rcases Nat.eq_zero_or_pos Rd.codes.length with h | h
    · exfalso
      have h0 : Rd.codes = [] := List.eq_nil_of_length_eq_zero h
      have hc1 : (Rd.code 1).cols = [] := by unfold Reading.code; rw [h0]; rfl
      rw [hc1] at hmem
      simp at hmem
    · exact h
  -- the code columns of different places are distinct, and so are those of one place
  rw [List.nodup_append, List.nodup_cons, List.nodup_append] at hnd
  obtain ⟨-, ⟨hcc, hac, -, -⟩, -⟩ := hnd
  unfold Reading.allCodeCols at hcc hac
  rw [List.nodup_flatMap] at hac
  obtain ⟨hac1, hac2⟩ := hac
  have hcode1 : Rd.code 1 = Rd.codes[0] := by
    unfold Reading.code
    rw [show 1 - 1 = 0 from rfl, List.getD_eq_getElem _ _ hlen]
  have hnc_ne : nc ≠ Rd.constCol := by
    intro h
    apply hcc
    rw [List.mem_append, List.mem_flatMap]
    left
    exact ⟨Rd.code 1, code_mem Rd 0 hlen, List.mem_map.mpr ⟨(nm, nc), hmem, h⟩⟩
  constructor
  · intro h1
    unfold readVal at h1
    rw [if_neg hnc_ne] at h1
    split_ifs at h1 with h2
    · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨i, hi, e, he, hec, hrn⟩ := h2
      -- the place is place 1
      have hi0 : i = 0 := by
        by_contra hne
        have hpw := List.pairwise_iff_getElem.mp hac2 0 i hlen hi (by omega)
        have h3 : nc ∈ Rd.codes[0].cols.map (·.2) := by rw [← hcode1]; exact List.mem_map.mpr ⟨(nm, nc), hmem, rfl⟩
        have h4 : nc ∈ Rd.codes[i].cols.map (·.2) := by
          have : Rd.code (i + 1) = Rd.codes[i] := by
            unfold Reading.code
            rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi]
          rw [← this]
          exact List.mem_map.mpr ⟨e, he, hec⟩
        exact hpw h3 h4
      subst hi0
      have heq : e = (nm, nc) := eq_of_nodup_map (·.2) (hac1 _ (code_mem Rd 0 hlen)) he hmem hec
      rw [heq] at hrn
      exact hrn
    · simp at h1
  · intro h1
    unfold readVal
    rw [if_neg hnc_ne, if_pos]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    exact ⟨0, hlen, (nm, nc), hmem, rfl, h1⟩

/-- **a program's name token stands just before the mark exactly when the reading reads its name at place 1** -/
theorem name_match {vq d : ℕ} (Rd : Reading) (hRd : Rd.wfB vq d = true) {V T : ℕ} (ts : Fin T → Fin V) (q : Fin T)
    (P : Prog) (hlen : 0 < Rd.codes.length) :
    (match P.nameTok Rd, tokAt ts q 1 with
      | some n, some t => n == t.val
      | _, _ => false) = true ↔ readName Rd 1 (tokAt ts q 1) = some P.name := by
  obtain ⟨-, htk⟩ := wfB_toks hRd
  obtain ⟨-, hcp, -, -, -, -⟩ := wfB_spec hRd
  obtain ⟨hnames, htoks⟩ := htk 0 hlen
  -- the names of place 1 are distinct
  have hnn : ((Rd.toks.getD 0 []).map (·.1)).Nodup := by
    rw [hnames]
    exact (hcp _ (code_mem Rd 0 hlen)).2
  unfold Prog.nameTok
  cases ht : tokAt ts q 1 with
  | none =>
    simp only [readName, Option.bind_none]
    cases (Rd.toks.getD 0 []).lookup P.name <;> simp
  | some t =>
    simp only [readName, Option.bind_some, show (1 - 1 : ℕ) = 0 from rfl]
    constructor
    · intro h
      cases hl : (Rd.toks.getD 0 []).lookup P.name with
      | none => rw [hl] at h; simp at h
      | some n =>
        rw [hl] at h
        simp only [beq_iff_eq] at h
        have hm : (P.name, n) ∈ Rd.toks.getD 0 [] := lookup_mem _ _ _ hl
        cases hf : (Rd.toks.getD 0 []).find? (fun e => e.2 == t.val) with
        | none =>
          rw [List.find?_eq_none] at hf
          exact absurd (by simp [h]) (hf _ hm)
        | some e =>
          have he := List.mem_of_find?_eq_some hf
          have hp := List.find?_some hf
          simp only [beq_iff_eq] at hp
          have heq : e = (P.name, n) := eq_of_nodup_map (·.2) htoks he hm (by rw [hp, h])
          simp [heq]
    · intro h
      cases hf : (Rd.toks.getD 0 []).find? (fun e => e.2 == t.val) with
      | none => rw [hf] at h; simp at h
      | some e =>
        rw [hf] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have he := List.mem_of_find?_eq_some hf
        have hp := List.find?_some hf
        simp only [beq_iff_eq] at hp
        have hl : (Rd.toks.getD 0 []).lookup P.name = some e.2 := by
          have hm : (P.name, e.2) ∈ Rd.toks.getD 0 [] := by rw [← h]; exact he
          cases hl' : (Rd.toks.getD 0 []).lookup P.name with
          | none => exact absurd hm (lookup_none_str _ _ hl' _)
          | some n =>
            have hm' := lookup_mem _ _ _ hl'
            have := eq_of_nodup_map (·.1) hnn hm' hm rfl
            rw [Prod.mk.injEq] at this
            rw [this.2]
        rw [hl]
        simp [hp]

/-! ## The called program by its index -/

/-- the index of the first element of a list with the property -/
def firstIdx {α : Type} (p : α → Bool) : List α → Option ℕ
  | [] => none
  | a :: l => if p a then some 0 else (firstIdx p l).map (· + 1)

theorem firstIdx_some {α : Type} [Inhabited α] (p : α → Bool) :
    ∀ (l : List α) (i : ℕ), firstIdx p l = some i → i < l.length ∧ p (l.getD i default) = true
  | [], i, h => by simp [firstIdx] at h
  | a :: l, i, h => by
    unfold firstIdx at h
    by_cases ha : p a = true
    · rw [if_pos ha] at h
      cases h
      exact ⟨by simp, by simpa using ha⟩
    · rw [if_neg ha] at h
      cases hf : firstIdx p l with
      | none => rw [hf] at h; simp at h
      | some j =>
        rw [hf] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := firstIdx_some p l j hf
        exact ⟨by simp; omega, by simpa using h2⟩

theorem firstIdx_none {α : Type} (p : α → Bool) : ∀ (l : List α), firstIdx p l = none → ∀ x ∈ l, p x = false
  | [], _, x, hx => by simp at hx
  | a :: l, h, x, hx => by
    unfold firstIdx at h
    by_cases ha : p a = true
    · rw [if_pos ha] at h; cases h
    · rw [if_neg ha] at h
      cases hf : firstIdx p l with
      | some j => rw [hf] at h; simp at h
      | none =>
        rcases List.mem_cons.mp hx with rfl | hx
        · simpa using ha
        · exact firstIdx_none p l hf x hx

theorem find_firstIdx {α : Type} [Inhabited α] (p : α → Bool) :
    ∀ (l : List α), l.find? p = (firstIdx p l).map (fun i => l.getD i default)
  | [] => rfl
  | a :: l => by
    unfold firstIdx
    by_cases ha : p a = true
    · rw [List.find?_cons_of_pos ha, if_pos ha]
      rfl
    · rw [List.find?_cons_of_neg ha, if_neg ha, find_firstIdx p l, Option.map_map]
      rfl

/-- the index of the program that the file calls at the mark q -/
def calleeIdx (Rd : Reading) (Fl : File) {V T : ℕ} (ts : Fin T → Fin V) (q : Fin T) : Option ℕ :=
  firstIdx (fun P => match P.nameTok Rd, tokAt ts q 1 with
    | some n, some t => n == t.val
    | _, _ => false) Fl.progs

theorem callee_idx (Rd : Reading) (Fl : File) {V T : ℕ} (ts : Fin T → Fin V) (q : Fin T) :
    Fl.callee Rd ts q = (calleeIdx Rd Fl ts q).map (fun i => Fl.progs.getD i default) :=
  find_firstIdx _ Fl.progs

/-- the program of a valid file has a name column -/
theorem progStages_name {M : HostC} {Rd : Reading} {lib : AnsLib} {P : Prog} {stages : List (List SUnit)}
    (h : progStages M Rd lib P = .ok stages) : (Rd.code 1).cols.lookup P.name = some (nameColOf Rd P) := by
  unfold progStages at h
  obtain ⟨⟨st0, s⟩, hb, -⟩ := bind_ok h
  cases hl : (Rd.code 1).cols.lookup P.name with
  | some nc => unfold nameColOf; rw [hl]; rfl
  | none =>
    exfalso
    cases P with
    | A Pa =>
      simp only [Prog.name] at hl
      unfold buildProgramP buildProgramA at hb
      simp only [hl] at hb
      cases hb
    | B Pb =>
      simp only [Prog.name] at hl
      unfold buildProgramP buildProgramB at hb
      simp only [hl] at hb
      cases hb

/-- the name column of a program of a valid file is a code column of place 1: not the anchor, not in the pool -/
theorem nameCol_facts {vq Kn Ks d F : ℕ} {Rd : Reading} {lib : AnsLib} {P : Prog} {stages : List (List SUnit)}
    (hRd : Rd.wfB vq d = true) (h : progStages (hostC vq Kn Ks d F) Rd lib P = .ok stages) :
    nameColOf Rd P ≠ Rd.anchor ∧ nameColOf Rd P ∉ poolOf (hostC vq Kn Ks d F) Rd ∧ nameColOf Rd P < d := by
  obtain ⟨hanc, -, hnd, hcols, -, -⟩ := wfB_spec hRd
  have hl := progStages_name h
  have hmem : (P.name, nameColOf Rd P) ∈ (Rd.code 1).cols := lookup_mem _ _ _ hl
  have hlen : 0 < Rd.codes.length := by
    rcases Nat.eq_zero_or_pos Rd.codes.length with h0 | h0
    · exfalso
      have h0' : Rd.codes = [] := List.eq_nil_of_length_eq_zero h0
      have hc1 : (Rd.code 1).cols = [] := by unfold Reading.code; rw [h0']; rfl
      rw [hc1] at hmem
      simp at hmem
    · exact h0
  have hcode : nameColOf Rd P ∈ Rd.allCodeCols := by
    unfold Reading.allCodeCols
    rw [List.mem_flatMap]
    exact ⟨Rd.code 1, code_mem Rd 0 hlen, List.mem_map.mpr ⟨_, hmem, rfl⟩⟩
  refine ⟨fun ha => ?_, fun hp => ?_, ?_⟩
  · rw [List.nodup_append] at hnd
    exact hnd.2.2 _ hanc _ (List.mem_cons_of_mem _ (List.mem_append_left _ hcode)) ha.symm
  · simp only [poolOf, List.mem_filter] at hp
    obtain ⟨-, hp⟩ := hp
    have h1 : (Rd.cols ++ Rd.codes.flatMap fun cp => cp.cols.map (·.2)).contains (nameColOf Rd P) = true :=
      List.contains_iff_mem.mpr (List.mem_append_right _ hcode)
    rw [h1] at hp
    simp at hp
  · exact (hcols _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hcode)))).1

/-- **at a mark, the name column of a program of a valid file holds 1 exactly for the program the file calls, 0 for the
others** -/
theorem callee_name_cols {vq Kn Ks d F : ℕ} {Rd : Reading} {lib : AnsLib} {Fl : File}
    (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hRd : Rd.wfB vq d = true) {V T : ℕ} (ts : Fin T → Fin V)
    (q : Fin T) :
    (∀ i, calleeIdx Rd Fl ts q = some i → i < Fl.progs.length) ∧
    (∀ i, calleeIdx Rd Fl ts q = some i → readVal Rd ts q (nameColOf Rd (Fl.progs.getD i default)) = 1) ∧
    (∀ i < Fl.progs.length, calleeIdx Rd Fl ts q ≠ some i →
      readVal Rd ts q (nameColOf Rd (Fl.progs.getD i default)) = 0) := by
  obtain ⟨-, -, -, -, hnames, hps, -, -⟩ := validB_spec hF
  obtain ⟨-, htk⟩ := wfB_toks hRd
  -- the name of a program of the file has a column at place 1, so the reading has a place 1
  have hcol : ∀ i < Fl.progs.length,
      (Rd.code 1).cols.lookup (Fl.progs.getD i default).name = some (nameColOf Rd (Fl.progs.getD i default)) :=
    fun i hi => progStages_name (hps i hi)
  have hplace : ∀ i < Fl.progs.length, 0 < Rd.codes.length := by
    intro i hi
    have hmem := lookup_mem _ _ _ (hcol i hi)
    rcases Nat.eq_zero_or_pos Rd.codes.length with h0 | h0
    · exfalso
      have h0' : Rd.codes = [] := List.eq_nil_of_length_eq_zero h0
      have hc1 : (Rd.code 1).cols = [] := by unfold Reading.code; rw [h0']; rfl
      rw [hc1] at hmem
      simp at hmem
    · exact h0
  -- the name column holds 1 exactly when the program's name token stands before the mark
  have hiff : ∀ i < Fl.progs.length, readVal Rd ts q (nameColOf Rd (Fl.progs.getD i default)) = 1 ↔
      (match (Fl.progs.getD i default).nameTok Rd, tokAt ts q 1 with
        | some n, some t => n == t.val
        | _, _ => false) = true := by
    intro i hi
    rw [readVal_name Rd hRd ts q _ _ (hcol i hi), name_match Rd hRd ts q _ (hplace i hi)]
  -- at most one program matches
  have huniq : ∀ i < Fl.progs.length, ∀ j < Fl.progs.length,
      (match (Fl.progs.getD i default).nameTok Rd, tokAt ts q 1 with
        | some n, some t => n == t.val
        | _, _ => false) = true →
      (match (Fl.progs.getD j default).nameTok Rd, tokAt ts q 1 with
        | some n, some t => n == t.val
        | _, _ => false) = true → i = j := by
    intro i hi j hj h1 h2
    rw [← hiff i hi, readVal_name Rd hRd ts q _ _ (hcol i hi)] at h1
    rw [← hiff j hj, readVal_name Rd hRd ts q _ _ (hcol j hj)] at h2
    rw [h1] at h2
    have hn : (Fl.progs.map (·.name))[i]'(by simpa using hi) = (Fl.progs.map (·.name))[j]'(by simpa using hj) := by
      simp only [List.getElem_map]
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h2
      exact Option.some.inj h2
    exact (List.Nodup.getElem_inj_iff hnames).mp hn
  refine ⟨fun i h => (firstIdx_some _ _ i h).1, fun i h => ?_, fun i hi hne => ?_⟩
  · obtain ⟨h1, h2⟩ := firstIdx_some _ _ i h
    exact (hiff i h1).mpr h2
  · rcases readVal_zo Rd ts q (nameColOf Rd (Fl.progs.getD i default)) with h0 | h1
    · exact h0
    · exfalso
      have hm := (hiff i hi).mp h1
      cases hc : calleeIdx Rd Fl ts q with
      | none =>
        have := firstIdx_none _ _ hc (Fl.progs.getD i default) (by
          rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
        rw [this] at hm
        exact absurd hm (by decide)
      | some j =>
        obtain ⟨hj, hmj⟩ := firstIdx_some _ _ j hc
        exact hne (by rw [hc, huniq j hj i hi hmj hm])

end VC
