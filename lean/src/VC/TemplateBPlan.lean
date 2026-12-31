/-
VC.TemplateBPlan: Template B is right for the programs with several sums (m > 1), lemma group L10 of the general theorem: the
class codes of the sums and the staged lookups of `planUnits` (B3, B5), with the kept check of lookup_plan (B4).
-/
import VC.TemplateBSums

namespace VC.TB

open VC

/-! ## Several sums (m > 1): tools -/

/-- one step of `fillTable` -/
def fillTStep (cmap : List (ℤ × ℕ)) (acc : List ℤ × ℕ) (v : ℤ) : List ℤ × ℕ :=
  (acc.1 ++ [(((cmap.lookup v).getD acc.2 : ℕ) : ℤ)], (cmap.lookup v).getD acc.2)

theorem fillTable_eq (cmap : List (ℤ × ℕ)) (vs : List ℤ) : fillTable cmap vs = (vs.foldl (fillTStep cmap) ([], 0)).1 := rfl

theorem fillT_fold (cmap : List (ℤ × ℕ)) : ∀ (vs : List ℤ) (acc : List ℤ × ℕ),
    ((vs.foldl (fillTStep cmap) acc).1).length = acc.1.length + vs.length ∧
    (∃ t, (vs.foldl (fillTStep cmap) acc).1 = acc.1 ++ t) ∧
    ∀ k v c, vs[k]? = some v → cmap.lookup v = some c →
      ((vs.foldl (fillTStep cmap) acc).1)[acc.1.length + k]? = some (c : ℤ)
  | [], acc => ⟨by simp, ⟨[], by simp⟩, fun k v c h _ => by simp at h⟩
  | v0 :: rest, acc => by
    obtain ⟨h1, ⟨t, ht⟩, h3⟩ := fillT_fold cmap rest (fillTStep cmap acc v0)
    have hx : (fillTStep cmap acc v0).1 = acc.1 ++ [(((cmap.lookup v0).getD acc.2 : ℕ) : ℤ)] := rfl
    rw [List.foldl_cons]
    refine ⟨?_, ⟨(((cmap.lookup v0).getD acc.2 : ℕ) : ℤ) :: t, ?_⟩, fun k v c h hc => ?_⟩
    · rw [h1, hx]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [ht, hx, List.append_assoc]
      rfl
    · cases k with
      | zero =>
        have hv : v0 = v := by simpa using h
        subst hv
        rw [ht, hx, List.append_assoc, getElem?_append_len, hc]
        rfl
      | succ j =>
        have hj : rest[j]? = some v := by simpa using h
        have h4 := h3 j v c hj hc
        rw [hx] at h4
        simp only [List.length_append, List.length_cons, List.length_nil] at h4
        rw [show acc.1.length + (j + 1) = acc.1.length + (0 + 1) + j by omega]
        exact h4

theorem fillTable_length (cmap : List (ℤ × ℕ)) (vs : List ℤ) : (fillTable cmap vs).length = vs.length := by
  rw [fillTable_eq, (fillT_fold cmap vs ([], 0)).1]
  simp

/-- **the table of a class map at a value of the map is its class** -/
theorem fillTable_at (cmap : List (ℤ × ℕ)) (vs : List ℤ) (k : ℕ) (v : ℤ) (c : ℕ) (hk : vs[k]? = some v)
    (hc : cmap.lookup v = some c) : (fillTable cmap vs)[k]? = some (c : ℤ) := by
  have h3 := (fillT_fold cmap vs ([], 0)).2.2 k v c hk hc
  simp only [List.length_nil, Nat.zero_add] at h3
  rw [fillTable_eq]
  exact h3

theorem mem_distinctFirst_aux {α : Type} [DecidableEq α] : ∀ (l acc : List α) (x : α), x ∈ acc ∨ x ∈ l →
    x ∈ l.foldl (fun acc s => if s ∈ acc then acc else acc ++ [s]) acc
  | [], acc, x, h => by
    rcases h with h | h
    · exact h
    · simp at h
  | a :: l, acc, x, h => by
    rw [List.foldl_cons]
    apply mem_distinctFirst_aux l
    rcases h with h | h
    · left
      split
      · exact h
      · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with h | h
      · left
        subst h
        split
        · next hx => exact hx
        · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      · right
        exact h

theorem mem_distinctFirst {α : Type} [DecidableEq α] (l : List α) (x : α) (h : x ∈ l) : x ∈ distinctFirst l :=
  mem_distinctFirst_aux l [] x (Or.inr h)

theorem idxOf_lt {α : Type} [DecidableEq α] (x : α) : ∀ l : List α, x ∈ l → idxOf x l < l.length
  | [], h => by simp at h
  | y :: ys, h => by
    unfold idxOf
    split
    · simp
    · next hxy =>
      have h' : x ∈ ys := by
        rcases List.mem_cons.mp h with h1 | h1
        · exact absurd h1 hxy
        · exact h1
      have := idxOf_lt x ys h'
      simp only [List.length_cons]
      omega

theorem lookup_mem_int {β : Type} (l : List (ℤ × β)) (k : ℤ) (b : β) (h : l.lookup k = some b) : (k, b) ∈ l := by
  obtain ⟨l1, l2, hl12, _⟩ := List.lookup_eq_some_iff.mp h
  rw [hl12]
  simp

/-- **a class number is below the number of classes** -/
theorem classMap_lt (rows : List (ℤ × List ℤ × Option String)) (v : ℤ) (c : ℕ)
    (h : (classMap rows).1.lookup v = some c) : c < (classMap rows).2 := by
  have hm := lookup_mem_int _ _ _ h
  unfold classMap at hm ⊢
  dsimp only at hm ⊢
  obtain ⟨e, he, hec⟩ := List.mem_map.mp hm
  have hc : c = idxOf e.2 (distinctFirst ((dedupAdj (msort (fun a b => decide (a ≤ b)) (rows.map (·.1)))).map
      fun v => dedupAdj (msort pairLe ((rows.filter fun r => decide (r.1 = v)).map (·.2))))) := by
    have := congrArg Prod.snd hec
    exact this.symm
  rw [hc]
  apply idxOf_lt
  apply mem_distinctFirst
  exact List.of_mem_zip he |>.2

/-! ## The plan of several sums -/

/-- the plan's view of the reachable tuples: their labels, the class map and the number of classes of every sum, the classes of
every reachable tuple -/
def pLabs (P : ProgB) (reach : List (List ℤ)) : List (Option String) := reach.map P.lookup

def pSumRes (P : ProgB) (reach : List (List ℤ)) : List (List (ℤ × ℕ) × ℕ) :=
  (List.range P.m).map fun i => classMap ((reach.zip (pLabs P reach)).map fun e => (e.1.getD i 0, e.1.eraseIdx i, e.2))

def pSumMaps (P : ProgB) (reach : List (List ℤ)) : List (List (ℤ × ℕ)) := (pSumRes P reach).map (·.1)

def pSizes (P : ProgB) (reach : List (List ℤ)) : List ℕ := (pSumRes P reach).map (·.2)

def pRowRed (P : ProgB) (reach : List (List ℤ)) : List (List ℕ) :=
  reach.map fun r => (List.range P.m).map fun i => (((pSumMaps P reach).getD i []).lookup (r.getD i 0)).getD 0

/-- **(B4, kept check) the plan of several sums**: the class maps of the sums over the reachable tuples, the stages of
`planStages`, and the label of the last class of every reachable tuple is the lookup there -/
theorem lookupPlan_multi (P : ProgB) (pl : PlanB) (h : lookupPlan P = .ok pl) (hm : 1 < P.m) :
    ∃ (reach : List (List ℤ)) (st : List (List (ℤ × ℕ)) × List (ℕ × ℕ × ℕ) × List ℕ × ℕ),
      P.reachable = .ok reach ∧
      planStages (pLabs P reach) (pRowRed P reach) (pSizes P reach) P.m P.m 1
        ((pRowRed P reach).map fun rr => rr.getD 0 0) ((pSizes P reach).getD 0 0) = .ok st ∧
      pl.sumMaps = pSumMaps P reach ∧ pl.sizes = pSizes P reach ∧ pl.stageMaps = st.1 ∧ pl.stages = st.2.1 ∧
      pl.final = firstLabels st.2.2.1 (pLabs P reach) ∧
      ∀ e ∈ st.2.2.1.zip (pLabs P reach), pl.final.lookup e.1 = some e.2 := by
  unfold lookupPlan at h
  dsimp only at h
  by_cases hW : P.W = 0
  · rw [if_pos hW] at h
    cases h
  rw [if_neg hW] at h
  have hm0 : ¬ (P.m = 0) := by omega
  rw [if_neg hm0] at h
  split at h
  · have hm1 : ¬ (P.m = 1) := by omega
    rw [if_neg hm1] at h
    cases h
  · obtain ⟨reach, hreach, h5⟩ := except_bind_ok _ _ _ h
    try dsimp only at h5
    obtain ⟨st, hst, h6⟩ := except_bind_ok _ _ _ h5
    try dsimp only at h6
    split at h6
    · cases h6
    · next hchk =>
      split at h6
      · cases h6
      · cases h6
        refine ⟨reach, st, hreach, hst, rfl, rfl, rfl, rfl, rfl, ?_⟩
        intro e he
        exact of_decide_eq_true (List.all_eq_true.mp (bnot_ne hchk) e he)

end VC.TB
