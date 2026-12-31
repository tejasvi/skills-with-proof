/-
VC.LinFacts: the algebra of the compiler's linear forms (VC.Compile, `Lin`) in whole numbers, proved: the value of a form that
`make` builds, of a constant, of a multiple (`scaled`), of a sum (`plus`, when the first form's columns are distinct), and of a zero
form; and that these operations keep the columns of a form distinct.
-/
import VC.IntSem

namespace VC

/-- the terms of a form have distinct columns -/
def Lin.WF (L : Lin) : Prop := (L.terms.map (·.1)).Nodup

theorem evalTerms_nil (val : ℕ → ℤ) : evalTerms [] val = 0 := rfl

theorem evalTerms_cons (e : ℕ × ℤ × ℤ) (t : List (ℕ × ℤ × ℤ)) (val : ℕ → ℤ) :
    evalTerms (e :: t) val = e.2.1 * val e.1 + evalTerms t val := by
  simp [evalTerms]

theorem evalTerms_append (t u : List (ℕ × ℤ × ℤ)) (val : ℕ → ℤ) :
    evalTerms (t ++ u) val = evalTerms t val + evalTerms u val := by
  simp [evalTerms, List.map_append, List.sum_append]

/-- dropping the terms with coefficient 0 changes no value -/
theorem evalTerms_filter (t : List (ℕ × ℤ × ℤ)) (val : ℕ → ℤ) :
    evalTerms (t.filter fun e => e.2.1 ≠ 0) val = evalTerms t val := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    rw [List.filter_cons]
    split_ifs with h
    · rw [evalTerms_cons, evalTerms_cons, ih]
    · have h0 : e.2.1 = 0 := by simpa using h
      rw [ih, evalTerms_cons, h0, zero_mul, zero_add]

/-- the coefficients of a form times a: the value times a -/
theorem evalTerms_mul (t : List (ℕ × ℤ × ℤ)) (a : ℤ) (val : ℕ → ℤ) :
    evalTerms (t.map fun e => (e.1, e.2.1 * a, e.2.2)) val = a * evalTerms t val := by
  induction t with
  | nil => simp [evalTerms]
  | cons e t ih =>
    rw [List.map_cons, evalTerms_cons, evalTerms_cons, ih]
    ring

theorem Lin.eval_make (c : ℤ) (t : List (ℕ × ℤ × ℤ)) (lo hi : Option ℤ) (vs : Option (List ℤ)) (val : ℕ → ℤ) :
    (Lin.make c t lo hi vs).eval val = c + evalTerms t val := by
  unfold Lin.make
  dsimp only
  split <;> simp only [Lin.eval, evalTerms_filter]

theorem Lin.eval_ofConst (c : ℤ) (val : ℕ → ℤ) : (Lin.ofConst c).eval val = c := by
  unfold Lin.ofConst
  rw [Lin.eval_make, evalTerms_nil, add_zero]

theorem Lin.eval_stored (col : ℕ) (exp lo hi : ℤ) (val : ℕ → ℤ) : (Lin.stored col exp lo hi).eval val = val col := by
  unfold Lin.stored
  rw [Lin.eval_make, evalTerms_cons, evalTerms_nil]
  ring

theorem Lin.eval_scaled (L : Lin) (a : ℤ) (val : ℕ → ℤ) : (L.scaled a).eval val = a * L.eval val := by
  have key : ∀ (lo hi : Option ℤ) (vs : Option (List ℤ)),
      (Lin.make (L.const * a) (L.terms.map fun e => (e.1, e.2.1 * a, e.2.2)) lo hi vs).eval val = a * L.eval val := by
    intro lo hi vs
    rw [Lin.eval_make, evalTerms_mul]
    unfold Lin.eval
    ring
  unfold Lin.scaled
  dsimp only
  split
  · exact key _ _ _
  · split_ifs
    · exact key _ _ _
    · exact key _ _ _
  · exact key _ _ _

/-- a zero form is worth 0 -/
theorem Lin.eval_isZero (L : Lin) (h : L.isZero = true) (val : ℕ → ℤ) : L.eval val = 0 := by
  unfold Lin.isZero at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨h0, hall⟩ := h
  unfold Lin.eval
  rw [h0, zero_add]
  unfold evalTerms
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  have h2 : e.2.1 = 0 := by simpa using hall e he
  rw [h2, zero_mul]

/-! ### sums of forms -/

/-- the number of terms on column c -/
theorem evalTerms_map_add (t : List (ℕ × ℤ × ℤ)) (e : ℕ × ℤ × ℤ) (val : ℕ → ℤ) :
    evalTerms (t.map fun f => if f.1 == e.1 then (f.1, f.2.1 + e.2.1, f.2.2) else f) val =
      evalTerms t val + e.2.1 * val e.1 * ((t.map (·.1)).count e.1 : ℤ) := by
  induction t with
  | nil => simp [evalTerms]
  | cons f t ih =>
    rw [List.map_cons, evalTerms_cons, evalTerms_cons, ih, List.map_cons, List.count_cons]
    by_cases hf : f.1 = e.1
    · have hb : (f.1 == e.1) = true := by simp [hf]
      simp only [ite_true, hf, beq_self_eq_true]
      push_cast
      ring
    · have hb : (f.1 == e.1) = false := by simp [hf]
      simp only [hb, Bool.false_eq_true, ite_false]
      push_cast
      ring

/-- one step of `mergeTerms` keeps the columns distinct and adds the value of the new term -/
theorem mergeStep_spec (t : List (ℕ × ℤ × ℤ)) (e : ℕ × ℤ × ℤ) (val : ℕ → ℤ) (ht : (t.map (·.1)).Nodup) :
    let t' := if t.any (·.1 == e.1) then t.map (fun f => if f.1 == e.1 then (f.1, f.2.1 + e.2.1, f.2.2) else f) else t ++ [e]
    (t'.map (·.1)).Nodup ∧ evalTerms t' val = evalTerms t val + e.2.1 * val e.1 := by
  dsimp only
  split_ifs with hany
  · have hkeys : ((t.map fun f => if f.1 == e.1 then (f.1, f.2.1 + e.2.1, f.2.2) else f).map (·.1)) = t.map (·.1) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro f _
      by_cases hf : f.1 = e.1
      · simp [hf]
      · simp [hf]
    refine ⟨by rw [hkeys]; exact ht, ?_⟩
    rw [evalTerms_map_add]
    have hmem : e.1 ∈ t.map (·.1) := by
      rw [List.any_eq_true] at hany
      obtain ⟨f, hf, hfe⟩ := hany
      rw [List.mem_map]
      exact ⟨f, hf, by simpa using hfe⟩
    rw [List.count_eq_one_of_mem ht hmem]
    push_cast
    ring
  · have hnot : e.1 ∉ t.map (·.1) := by
      intro hm
      apply hany
      rw [List.any_eq_true]
      rw [List.mem_map] at hm
      obtain ⟨f, hf, hfe⟩ := hm
      exact ⟨f, hf, by simp [hfe]⟩
    refine ⟨?_, ?_⟩
    · rw [List.map_append]
      simp only [List.map_cons, List.map_nil]
      rw [← List.concat_eq_append]
      exact List.Nodup.concat hnot ht
    · rw [evalTerms_append, evalTerms_cons, evalTerms_nil, add_zero]

/-- `mergeTerms` keeps the columns of the first list distinct and adds the values -/
theorem mergeTerms_spec (val : ℕ → ℤ) (u : List (ℕ × ℤ × ℤ)) : ∀ (t : List (ℕ × ℤ × ℤ)), (t.map (·.1)).Nodup →
    ((Lin.mergeTerms t u).map (·.1)).Nodup ∧ evalTerms (Lin.mergeTerms t u) val = evalTerms t val + evalTerms u val := by
  induction u with
  | nil => intro t ht; exact ⟨ht, by simp [Lin.mergeTerms, evalTerms_nil]⟩
  | cons e u ih =>
    intro t ht
    have hs := mergeStep_spec t e val ht
    have hm : Lin.mergeTerms t (e :: u) = Lin.mergeTerms
        (if t.any (·.1 == e.1) then t.map (fun f => if f.1 == e.1 then (f.1, f.2.1 + e.2.1, f.2.2) else f) else t ++ [e]) u := by
      rfl
    rw [hm]
    obtain ⟨h1, h2⟩ := ih _ hs.1
    refine ⟨h1, ?_⟩
    rw [h2, hs.2, evalTerms_cons]
    ring

/-- **the value of a sum of forms** is the sum of the values, when the first form's columns are distinct -/
theorem Lin.eval_plus (L M : Lin) (hL : L.WF) (val : ℕ → ℤ) : (L.plus M).eval val = L.eval val + M.eval val := by
  unfold Lin.plus
  dsimp only
  rw [Lin.eval_make, evalTerms_filter, (mergeTerms_spec val M.terms L.terms hL).2]
  unfold Lin.eval
  ring

/-! ### distinct columns are kept -/

theorem Lin.wf_make (c : ℤ) (t : List (ℕ × ℤ × ℤ)) (lo hi : Option ℤ) (vs : Option (List ℤ)) (ht : (t.map (·.1)).Nodup) :
    (Lin.make c t lo hi vs).WF := by
  have hf : ((t.filter fun e => e.2.1 ≠ 0).map (·.1)).Nodup := (List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ht)
  unfold Lin.make Lin.WF
  dsimp only
  split <;> exact hf

theorem Lin.wf_ofConst (c : ℤ) : (Lin.ofConst c).WF := Lin.wf_make _ _ _ _ _ (by simp)

theorem Lin.wf_stored (col : ℕ) (exp lo hi : ℤ) : (Lin.stored col exp lo hi).WF := Lin.wf_make _ _ _ _ _ (by simp)

theorem Lin.wf_scaled (L : Lin) (hL : L.WF) (a : ℤ) : (L.scaled a).WF := by
  have ht : ((L.terms.map fun e => (e.1, e.2.1 * a, e.2.2)).map (·.1)).Nodup := by
    rw [List.map_map]
    exact hL
  unfold Lin.scaled
  dsimp only
  split
  · exact Lin.wf_make _ _ _ _ _ ht
  · split_ifs
    · exact Lin.wf_make _ _ _ _ _ ht
    · exact Lin.wf_make _ _ _ _ _ ht
  · exact Lin.wf_make _ _ _ _ _ ht

theorem Lin.wf_plus (L M : Lin) (hL : L.WF) : (L.plus M).WF := by
  have h := (mergeTerms_spec (fun _ => 0) M.terms L.terms hL).1
  unfold Lin.plus
  dsimp only
  exact Lin.wf_make _ _ _ _ _ (List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h)

end VC
