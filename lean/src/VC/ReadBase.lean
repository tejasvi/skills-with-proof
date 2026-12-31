/-
VC.ReadBase: the integer state of the reading row at a mark (`readVal`) and its facts: the reading row is canonical for it
(`read_canon`); its values are 0 or 1, 1 in the constant column (`readVal_zo`, `readVal_const`), 0 where the veto is not 0
(`readVal_veto`), and its squares add up to at most the number of reading places plus one (`readVal_sq`).
-/
import VC.FileAll

open B16 NetSem NetSem2

namespace VC

/-- the integer state of the row that the reading layers leave at the mark p (as `readRow`: 1 in the constant column and in the
code column of the class of the token at every reading place, 0 elsewhere) -/
def readVal (Rd : Reading) {V T : ℕ} (ts : Fin T → Fin V) (p : Fin T) (c : ℕ) : ℤ :=
  if c = Rd.constCol then 1
  else if (List.range Rd.codes.length).any (fun i => (Rd.code (i + 1)).cols.any fun e =>
      e.2 == c && readName Rd (i + 1) (tokAt ts p (i + 1)) == some e.1) then 1 else 0

theorem readVal_zo (Rd : Reading) {V T : ℕ} (ts : Fin T → Fin V) (p : Fin T) (c : ℕ) :
    readVal Rd ts p c = 0 ∨ readVal Rd ts p c = 1 := by
  unfold readVal
  split_ifs <;> simp

theorem readVal_const (Rd : Reading) {V T : ℕ} (ts : Fin T → Fin V) (p : Fin T) : readVal Rd ts p Rd.constCol = 1 := by
  unfold readVal
  simp

/-- **the reading row is canonical for its integer state** -/
theorem read_canon {V d T : ℕ} (Rd : Reading) (mrow : Fin d → B16) (ts : Fin T → Fin V) (p : Fin T) (r : Fin d → B16)
    (hr : ∀ c : Fin d, c.val ∉ Rd.sepCols → r c = readRow Rd mrow ts p c) :
    ∀ c, r c = canonRow Rd r (readVal Rd ts p) c := by
  intro c
  unfold canonRow
  split_ifs with h
  · rfl
  · push_neg at h
    rw [hr c h.2]
    unfold readRow readVal
    rw [if_neg h.1]
    split_ifs with h1 h2
    · exact b14_eq
    · exact b14_eq
    · exact codeBits_zero.symm

theorem code_mem (Rd : Reading) (i : ℕ) (hi : i < Rd.codes.length) : Rd.code (i + 1) ∈ Rd.codes := by
  unfold Reading.code
  rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- the reading row is 0 where the veto is not 0 -/
theorem readVal_veto {vq d : ℕ} (Rd : Reading) (hRd : Rd.wfB vq d = true) {V T : ℕ} (ts : Fin T → Fin V) (p : Fin T)
    (c : ℕ) (hc : Cert.fld vq c % 32768 ≠ 0) : readVal Rd ts p c = 0 := by
  obtain ⟨-, -, -, hcols, -, -⟩ := wfB_spec hRd
  unfold readVal
  split_ifs with h1 h2
  · exact absurd (hcols c (by rw [h1]; exact List.mem_append_right _ (List.mem_cons_self))).2 hc
  · exfalso
    apply hc
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨i, hi, e, he, hec, -⟩ := h2
    refine (hcols c (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_)))).2
    unfold Reading.allCodeCols
    rw [List.mem_flatMap]
    exact ⟨Rd.code (i + 1), code_mem Rd i hi, List.mem_map.mpr ⟨e, he, hec⟩⟩
  · rfl

/-- **the squares of the reading row's integer state add up to at most the number of reading places plus one** -/
theorem readVal_sq {vq d : ℕ} (Rd : Reading) (hRd : Rd.wfB vq d = true) {V T : ℕ} (ts : Fin T → Fin V) (p : Fin T) :
    ∑ c : Fin d, (readVal Rd ts p c.val) ^ 2 ≤ Rd.codes.length + 1 := by
  classical
  obtain ⟨-, hcp, -, -, -, -⟩ := wfB_spec hRd
  -- the column that place i sets
  obtain ⟨col, hcol⟩ : ∃ col : ℕ → ℕ, ∀ i, col i = (((Rd.code (i + 1)).cols.find? fun e =>
      readName Rd (i + 1) (tokAt ts p (i + 1)) == some e.1).map (·.2)).getD Rd.constCol := ⟨_, fun _ => rfl⟩
  have hset : ∀ c, readVal Rd ts p c = 1 → c ∈ insert Rd.constCol ((Finset.range Rd.codes.length).image col) := by
    intro c hc
    unfold readVal at hc
    split_ifs at hc with h1 h2
    · rw [h1]; exact Finset.mem_insert_self _ _
    · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨i, hi, e, he, hec, hrn⟩ := h2
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_image]
      refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
      rw [hcol i]
      cases hf : (Rd.code (i + 1)).cols.find? (fun e => readName Rd (i + 1) (tokAt ts p (i + 1)) == some e.1) with
      | none =>
        rw [List.find?_eq_none] at hf
        exact absurd (by simp [hrn]) (hf e he)
      | some e' =>
        have he' := List.mem_of_find?_eq_some hf
        have hp' := List.find?_some hf
        simp only [beq_iff_eq] at hp'
        have hnm : e'.1 = e.1 := by rw [hrn] at hp'; exact (Option.some.inj hp').symm
        have hinj := List.inj_on_of_nodup_map ((hcp _ (code_mem Rd i hi)).2) he' he hnm
        simp only [Option.map_some, Option.getD_some]
        rw [hinj, hec]
    · simp at hc
  have hsq : ∀ c : Fin d, (readVal Rd ts p c.val) ^ 2 = if readVal Rd ts p c.val = 1 then 1 else 0 := by
    intro c
    rcases readVal_zo Rd ts p c.val with h | h <;> rw [h] <;> norm_num
  have hcard : (Finset.univ.filter fun c : Fin d => readVal Rd ts p c.val = 1).card ≤ Rd.codes.length + 1 := by
    have h1 : ((Finset.univ.filter fun c : Fin d => readVal Rd ts p c.val = 1).image Fin.val).card =
        (Finset.univ.filter fun c : Fin d => readVal Rd ts p c.val = 1).card :=
      Finset.card_image_of_injective _ Fin.val_injective
    rw [← h1]
    have hsub : ((Finset.univ.filter fun c : Fin d => readVal Rd ts p c.val = 1).image Fin.val) ⊆
        insert Rd.constCol ((Finset.range Rd.codes.length).image col) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      rw [Finset.mem_filter] at hc
      exact hset c.val hc.2
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_insert_le Rd.constCol ((Finset.range Rd.codes.length).image col)
    have h4 := Finset.card_image_le (s := Finset.range Rd.codes.length) (f := col)
    rw [Finset.card_range] at h4
    omega
  calc ∑ c : Fin d, (readVal Rd ts p c.val) ^ 2
      = ∑ c : Fin d, (if readVal Rd ts p c.val = 1 then (1 : ℤ) else 0) := Finset.sum_congr rfl (fun c _ => hsq c)
    _ = ((Finset.univ.filter fun c : Fin d => readVal Rd ts p c.val = 1).card : ℤ) := by
        rw [Finset.card_filter]
        push_cast
        rfl
    _ ≤ Rd.codes.length + 1 := by exact_mod_cast hcard

end VC
