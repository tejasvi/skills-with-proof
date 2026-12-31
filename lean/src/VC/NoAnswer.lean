/-
VC.NoAnswer: lemma M6 of the plan, the end states without an answer first (`noAnswerFirst`, gates_link.py `no_answer_first`).  The
renumbering of the states after place 1 changes no answer: the renumbered automaton ends in the new number of the old end state, and
the new number carries the old label (`noAnswerFirst_answer`).
-/
import VC.TemplateARun

namespace VC

/-- the position of an element of a list: below the length, and the element stands there -/
theorem posOf_spec (x : ℕ) : ∀ (l : List ℕ), x ∈ l → posOf x l < l.length ∧ l.getD (posOf x l) 0 = x
  | [], h => by simp at h
  | y :: ys, h => by
    unfold posOf
    by_cases hy : y = x
    · subst hy
      simp
    · have hb : (y == x) = false := beq_eq_false_iff_ne.mpr hy
      have hx : x ∈ ys := by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd h'.symm hy
        · exact h'
      obtain ⟨h1, h2⟩ := posOf_spec x ys hx
      simp only [hb, Bool.false_eq_true, ite_false, List.length_cons, List.getD_cons_succ]
      exact ⟨by omega, h2⟩

/-- the lookup in a list whose values are mapped -/
theorem lookup_map_snd {β γ : Type} (g : β → γ) (k : String) :
    ∀ (l : List (String × β)), (l.map fun e => (e.1, g e.2)).lookup k = (l.lookup k).map g
  | [] => rfl
  | (k', b) :: l => by
    by_cases hk : k = k'
    · subst hk
      simp [List.lookup]
    · have hb : (k == k') = false := beq_eq_false_iff_ne.mpr hk
      simp [List.lookup, hb, lookup_map_snd g k l]

/-- the transition of a row whose targets are mapped -/
theorem map_getD_lookup (row1 : List (List (String × ℕ))) (f : ℕ → ℕ) (s : ℕ) (nm : String)
    (hsome : ((row1.getD s []).lookup nm).isSome) :
    (((row1.map fun r => r.map fun e => (e.1, f e.2)).getD s []).lookup nm).getD 0 = f (((row1.getD s []).lookup nm).getD 0) := by
  have hmap : (row1.map fun r => r.map fun e => (e.1, f e.2)).getD s [] = (row1.getD s []).map fun e => (e.1, f e.2) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases row1[s]? with
    | none => rfl
    | some r => rfl
  rw [hmap, lookup_map_snd]
  cases hl : (row1.getD s []).lookup nm with
  | none => rw [hl] at hsome; simp at hsome
  | some t => rfl

/-- the order of the states in `noAnswerFirst`: those without an answer, then those with one -/
def naOrder (P : ProgA) : List ℕ :=
  (List.range P.S).filter (fun s => (P.outOf s).isNone) ++ (List.range P.S).filter (fun s => (P.outOf s).isSome)

theorem mem_naOrder (P : ProgA) (s : ℕ) (hs : s < P.S) : s ∈ naOrder P := by
  unfold naOrder
  rw [List.mem_append, List.mem_filter, List.mem_filter]
  cases h : P.outOf s with
  | none => left; exact ⟨List.mem_range.mpr hs, by simp⟩
  | some L => right; exact ⟨List.mem_range.mpr hs, by simp⟩

/-- the new number of a state carries its old label -/
theorem noAnswerFirst_outOf (P : ProgA) (s : ℕ) (hs : s < P.S) :
    (noAnswerFirst P).outOf (posOf s (naOrder P)) = P.outOf s := by
  obtain ⟨h1, h2⟩ := posOf_spec s (naOrder P) (mem_naOrder P s hs)
  show ((naOrder P).map P.outOf).getD (posOf s (naOrder P)) none = P.outOf s
  rw [List.getD_eq_getElem _ _ (by simpa using h1), List.getElem_map]
  rw [List.getD_eq_getElem _ _ h1] at h2
  rw [h2]

/-- the transitions of the places after place 1 are not renumbered -/
theorem noAnswerFirst_step (P : ProgA) (p s : ℕ) (nm : String) (hp : 2 ≤ p) : (noAnswerFirst P).step p s nm = P.step p s nm := by
  unfold ProgA.step noAnswerFirst
  dsimp only
  obtain ⟨k, hk⟩ : ∃ k, p - 1 = k + 1 := ⟨p - 2, by omega⟩
  rw [hk]
  cases P.delta with
  | nil => rfl
  | cons row1 rest => rfl

/-- the transition of place 1 lands on the new number of the old target, when the class has a transition there -/
theorem noAnswerFirst_step1 (P : ProgA) (s : ℕ) (nm : String)
    (hsome : (((P.delta.getD 0 []).getD s []).lookup nm).isSome) :
    (noAnswerFirst P).step 1 s nm = posOf (P.step 1 s nm) (naOrder P) := by
  cases hd : P.delta with
  | nil => rw [hd] at hsome; simp at hsome
  | cons row1 rest =>
    rw [hd] at hsome
    have e1 : (noAnswerFirst P).delta = (row1.map fun r => r.map fun e => (e.1, posOf e.2 (naOrder P))) :: rest := by
      unfold noAnswerFirst
      simp only [hd]
      rfl
    have e2 : P.step 1 s nm = ((row1.getD s []).lookup nm).getD 0 := by
      unfold ProgA.step
      rw [hd]
      rfl
    rw [e2]
    show ((((noAnswerFirst P).delta.getD (1 - 1) []).getD s []).lookup nm).getD 0 = _
    rw [e1]
    simp only [Nat.sub_self, List.getD_cons_zero] at hsome ⊢
    exact map_getD_lookup row1 (fun t => posOf t (naOrder P)) s nm hsome

/-- **(M6) End states without an answer first**: the renumbered automaton ends in the new number of the old end state, which carries
the old end state's label, when the class of place 1 has a transition from the state before place 1 -/
theorem noAnswerFirst_answer (P : ProgA) (cls : ℕ → String) (hW : 1 ≤ P.W)
    (hsome : (((P.delta.getD 0 []).getD ((List.range (P.W - 1)).foldl (fun s i => P.step (P.W - i) s (cls (P.W - i))) P.start)
      []).lookup (cls 1)).isSome)
    (hrun : P.run cls < P.S) :
    (noAnswerFirst P).run cls = posOf (P.run cls) (naOrder P) ∧
      (noAnswerFirst P).outOf ((noAnswerFirst P).run cls) = P.outOf (P.run cls) := by
  -- the run is the run to place 2, then place 1
  have hsplit : ∀ Q : ProgA, Q.W = P.W → Q.run cls = Q.step 1 ((List.range (P.W - 1)).foldl
      (fun s i => Q.step (P.W - i) s (cls (P.W - i))) Q.start) (cls 1) := by
    intro Q hQ
    unfold ProgA.run
    rw [hQ]
    obtain ⟨k, hk⟩ : ∃ k, P.W = k + 1 := ⟨P.W - 1, by omega⟩
    rw [hk, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.add_sub_cancel,
      show k + 1 - k = 1 by omega]
  have hW' : (noAnswerFirst P).W = P.W := rfl
  have hst : (noAnswerFirst P).start = P.start := rfl
  have hfold : (List.range (P.W - 1)).foldl (fun s i => (noAnswerFirst P).step (P.W - i) s (cls (P.W - i))) P.start =
      (List.range (P.W - 1)).foldl (fun s i => P.step (P.W - i) s (cls (P.W - i))) P.start := by
    apply List.foldl_ext
    intro s i hi
    have : i < P.W - 1 := List.mem_range.mp hi
    exact noAnswerFirst_step P (P.W - i) s (cls (P.W - i)) (by omega)
  have hrun' : (noAnswerFirst P).run cls = posOf (P.run cls) (naOrder P) := by
    rw [hsplit (noAnswerFirst P) hW', hst, hfold, noAnswerFirst_step1 P _ _ hsome, ← hsplit P rfl]
  exact ⟨hrun', by rw [hrun', noAnswerFirst_outOf P _ hrun]⟩

end VC
