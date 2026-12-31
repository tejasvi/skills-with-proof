/-
VC.UnitMark: the units of the compiler at a mark, entry by entry.  Every gate entry of a unit that `mkUnit` makes, times the
normalised entry of its column at a mark (whole numbers val at scale 2^-14), is 128 times a whole number; every up entry, a whole number
(`mkUnit_int`); and a sum over the columns of a row with distinct columns below the width is the sum over the row's entries
(`sum_fin_lookup`).  These are the facts that the earlier paper's one-unit lemma (`unit_at_mark`, M2) asks for.
-/
import VC.LayerEntries
import VC.EvalSum

open B16 NetSem NetSem2

namespace VC

/-- a sum over the columns of the values of a row with distinct columns below d is the sum over its entries -/
theorem sum_fin_lookup {d : ℕ} (h : ℕ → ℚ) : ∀ (l : List (ℕ × ℚ)), (l.map (·.1)).Nodup → (∀ e ∈ l, e.1 < d) →
    ∑ c : Fin d, ((l.lookup c.val).getD 0) * h c.val = (l.map fun e => e.2 * h e.1).sum
  | [], _, _ => by simp
  | (k, x) :: l, hnd, hlt => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := sum_fin_lookup h l hnd.2 (fun e' he' => hlt e' (List.mem_cons_of_mem _ he'))
    have hl : l.lookup k = none := by
      cases hlk : l.lookup k with
      | none => rfl
      | some y =>
        exfalso
        apply hnd.1
        exact List.mem_map.mpr ⟨(k, y), lookup_mem_nat l k y hlk, rfl⟩
    have hsplit : ∀ c : Fin d, ((((k, x) :: l).lookup c.val).getD 0) * h c.val =
        (if c.val = k then x * h k else 0) + ((l.lookup c.val).getD 0) * h c.val := by
      intro c
      by_cases hc : c.val = k
      · rw [hc]
        simp [List.lookup, hl]
      · have hb : (c.val == k) = false := beq_eq_false_iff_ne.mpr hc
        simp [List.lookup, hb, hc]
    rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    have hk : k < d := hlt (k, x) List.mem_cons_self
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro c _ hne
      rw [if_neg]
      intro h'
      exact hne (Fin.ext h')
    · intro h'
      exact absurd (Finset.mem_univ _) h'

/-- the weights of a form against the normalised row at a mark: scale times whole numbers -/
theorem weights_int (C : Ctx) (val : ℕ → ℤ) (L : Lin) (scale : ℚ) (hL : FormOK C L) :
    ∀ e ∈ (L.weights scale C.sig).1, ∃ z : ℤ, e.2 * hN C val e.1 = scale * z := by
  intro e he
  unfold Lin.weights at he
  rw [List.mem_map] at he
  obtain ⟨t, ht, rfl⟩ := he
  have ht' := hL.1 t (List.mem_of_mem_filter ht)
  refine ⟨t.2.1 * val t.1, ?_⟩
  simp only [hN, if_neg ht'.2, ht'.1, CODE_EXP]
  have hp := pow2_ne ((-14 : ℤ) + (C.sig : ℤ))
  have hp2 : pow2 ((C.sig : ℤ) - 14) = pow2 ((-14 : ℤ) + (C.sig : ℤ)) := by
    rw [show (C.sig : ℤ) - 14 = -14 + (C.sig : ℤ) by ring]
  rw [hp2]
  field_simp
  push_cast
  ring

theorem addAt_mem (l : List (ℕ × ℚ)) (c : ℕ) (a : ℚ) (hc : c ∉ l.map (·.1)) (e : ℕ × ℚ) (he : e ∈ addAt l c a) :
    e ∈ l ∨ e = (c, a) := by
  unfold addAt at he
  split_ifs at he with ha hany
  · exact Or.inl he
  · exfalso
    apply hc
    rw [List.any_eq_true] at hany
    obtain ⟨f, hf, hfc⟩ := hany
    exact List.mem_map.mpr ⟨f, hf, by simpa using hfc⟩
  · rcases List.mem_append.mp he with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)

/-- the anchor entry of a form's row: scale times the constant -/
theorem anchor_int (C : Ctx) (val : ℕ → ℤ) (L : Lin) (scale : ℚ) :
    (L.weights scale C.sig).2 * hN C val C.anchor = scale * (L.const : ℤ) := by
  rw [weights_anchor]

/-- **the entries of a unit at a mark**: every gate entry times the normalised entry of its column is 128 times a whole number,
every up entry times it a whole number -/
theorem mkUnit_int (C : Ctx) (gL uL : Lin) (down : List (ℕ × ℚ)) (u : SUnit) (hu : mkUnit C gL uL down = .ok u)
    (hg : FormOK C gL) (hup : FormOK C uL) (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor)
    (hnexp : C.nameExp = CODE_EXP) (val : ℕ → ℤ) :
    (∀ e ∈ u.gate, ∃ z : ℤ, e.2 * hN C val e.1 = 128 * z) ∧ (∀ e ∈ u.up, ∃ z : ℤ, e.2 * hN C val e.1 = z) := by
  unfold mkUnit at hu
  simp only at hu
  split_ifs at hu <;> try (cases hu; done)
  split at hu <;> try (cases hu; done)
  rename_i j _
  try simp only at hu
  split at hu <;> try (cases hu; done)
  cases hu
  have hp := pow2_ne ((-14 : ℤ) + (C.sig : ℤ))
  have hp2 : pow2 ((C.sig : ℤ) - 14) = pow2 ((-14 : ℤ) + (C.sig : ℤ)) := by
    rw [show (C.sig : ℤ) - 14 = -14 + (C.sig : ℤ) by ring]
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · -- the gate: the base row, then the two entries of the name veto
    simp only [vetoGate, baseRows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he
    · rcases addAt_mem _ _ _ (weights_keys C gL 128 hg.1) e he with he | he
      · exact weights_int C val gL 128 hg e he
      · subst he
        exact ⟨gL.const, anchor_int C val gL 128⟩
    · subst he
      refine ⟨2 ^ j * val C.nameCol, ?_⟩
      simp only [hN, if_neg hna, hnexp, CODE_EXP]
      rw [hp2]
      field_simp
      push_cast
      ring
    · subst he
      refine ⟨-(2 ^ j * val C.constCol), ?_⟩
      simp only [hN, if_neg hca, CODE_EXP]
      rw [hp2]
      field_simp
      push_cast
      ring
  · simp only [baseRows] at he
    rcases addAt_mem _ _ _ (weights_keys C uL 1 hup.1) e he with he | he
    · obtain ⟨z, hz⟩ := weights_int C val uL 1 hup e he
      exact ⟨z, by rw [hz, one_mul]⟩
    · subst he
      exact ⟨uL.const, by rw [anchor_int C val uL 1, one_mul]⟩

end VC
