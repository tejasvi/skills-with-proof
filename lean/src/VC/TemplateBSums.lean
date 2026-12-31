/-
VC.TemplateBSums: Template B is right for the programs with one sum (m = 1), lemma group L10 of the general theorem.  The stages
that `sumsUnits` builds, run in whole numbers (VC.IntSem) from the reading's codes at a mark where the program is called, give the
writer a value in the range of its labels whose label is the lookup at the sum, none included: then the writer writes nothing
(`sums_right1`).  Two paths:
* a sum of at most 256 values is read by the writer itself (`narrow`): its label is the label of the sum's class, the class of a
  reachable sum (`sums_mem_reachable`, `classMap_lookup`) whose label the plan's kept check fixes (`lookupPlan_one_narrow`), and the
  no-answer writer keeps the labels of reachable values (`fillR_some`).  The plan takes the same path as `sumsUnits`, because the sum
  form's range contains the static range (`staticRange_narrow`: the sum form is sound at the classes of least and of largest value);
* a wider sum takes the period rule (`period_right`, VC.TemplateBPeriod).
M3a, the evaluation of one table, is `evaluate_sum` (VC.EvalSum) (`evalSumProp_holds`).
-/
import VC.EvalSum
import VC.TemplateBPeriod

namespace VC.TB

open VC

/-! ## M3a -/

theorem evalSumProp_holds (C : Ctx) (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor)
    (hnexp : C.nameExp = CODE_EXP) : EvalSumProp C := by
  intro z table outCol us hrun val hname hconst hterms hz hwf
  have hz0 : z ∈ z :: table := List.mem_cons.mpr (Or.inl rfl)
  have hzF : FormOK C z := by
    unfold FormOK
    exact ⟨fun e he => ⟨(hterms z hz0 e he).1, (hterms z hz0 e he).2.1⟩, hwf z hz0⟩
  have htF : ∀ L ∈ table, FormOK C L := by
    intro L hL
    have hL' : L ∈ z :: table := List.mem_cons.mpr (Or.inr hL)
    unfold FormOK
    exact ⟨fun e he => ⟨(hterms L hL' e he).1, (hterms L hL' e he).2.1⟩, hwf L hL'⟩
  exact evaluate_sum C z table outCol us hrun val hna hca hnexp hname hconst hzF htF ⟨hz.1, hz.2.2⟩

/-! ## The no-answer writer's labels (`fillR`) -/

/-- one step of the pass of `fillR` -/
def fillStep (acc : List (Bool × Option String) × Option String) (e : Option (Option String)) :
    List (Bool × Option String) × Option String :=
  match e with
  | some lab => (acc.1 ++ [(true, lab)], if lab.isSome then lab else acc.2)
  | none => (acc.1 ++ [(false, acc.2)], acc.2)

theorem fillR_eq (entries : List (Option (Option String))) : fillR entries =
    ((entries.foldl fillStep ([], none)).1).map
      (fun x => if x.1 then x.2 else if x.2.isSome then x.2 else entries.findSome? fun e => e.join) := rfl

theorem fillStep_fst (acc : List (Bool × Option String) × Option String) (e : Option (Option String)) :
    ∃ x, (fillStep acc e).1 = acc.1 ++ [x] ∧ ∀ lab, e = some lab → x = (true, lab) := by
  cases e with
  | none => exact ⟨_, rfl, fun lab h => by cases h⟩
  | some lab => exact ⟨_, rfl, fun lab' h => by cases h; rfl⟩

theorem getElem?_append_len {α : Type} (l1 l2 : List α) (k : ℕ) : (l1 ++ l2)[l1.length + k]? = l2[k]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem fill_fold : ∀ (entries : List (Option (Option String))) (acc : List (Bool × Option String) × Option String),
    ((entries.foldl fillStep acc).1).length = acc.1.length + entries.length ∧
    (∃ t, (entries.foldl fillStep acc).1 = acc.1 ++ t) ∧
    ∀ i lab, entries[i]? = some (some lab) → ((entries.foldl fillStep acc).1)[acc.1.length + i]? = some (true, lab)
  | [], acc => ⟨by simp, ⟨[], by simp⟩, fun i lab h => by simp at h⟩
  | e :: rest, acc => by
    obtain ⟨x, hx, hxe⟩ := fillStep_fst acc e
    obtain ⟨h1, ⟨t, ht⟩, h3⟩ := fill_fold rest (fillStep acc e)
    rw [List.foldl_cons]
    refine ⟨?_, ⟨x :: t, ?_⟩, fun i lab h => ?_⟩
    · rw [h1, hx]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [ht, hx, List.append_assoc]
      rfl
    · cases i with
      | zero =>
        have he : e = some lab := by simpa using h
        rw [ht, hx, hxe lab he, List.append_assoc, getElem?_append_len]
        rfl
      | succ j =>
        have hj : rest[j]? = some (some lab) := by simpa using h
        have h4 := h3 j lab hj
        rw [hx, List.length_append, List.length_singleton] at h4
        rw [show acc.1.length + (j + 1) = acc.1.length + 1 + j by omega]
        exact h4

theorem fillR_length (entries : List (Option (Option String))) : (fillR entries).length = entries.length := by
  rw [fillR_eq, List.length_map, (fill_fold entries ([], none)).1]
  simp

/-- **the no-answer writer keeps the label of a reachable value** (none included) -/
theorem fillR_some (entries : List (Option (Option String))) (i : ℕ) (lab : Option String)
    (h : entries[i]? = some (some lab)) : (fillR entries)[i]? = some lab := by
  have h3 := (fill_fold entries ([], none)).2.2 i lab h
  simp only [List.length_nil, Nat.zero_add] at h3
  rw [fillR_eq, List.getElem?_map, h3]
  rfl

/-! ## Lists -/

theorem flatMap_single {α β : Type} (f : α → β) : ∀ l : List α, l.flatMap (fun a => [f a]) = l.map f
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, flatMap_single f l]; rfl

theorem rangeZ_eq (lo hi : ℤ) : rangeZ lo hi = (List.range (hi - lo + 1).toNat).map (fun (k : ℕ) => lo + (k : ℤ)) := by
  unfold rangeZ
  simp
  rw [flatMap_single, List.map_map]
  rfl

theorem rangeZ_length (lo hi : ℤ) : (rangeZ lo hi).length = (hi - lo + 1).toNat := by
  rw [rangeZ_eq, List.length_map, List.length_range]

theorem rangeZ_getElem? (lo hi : ℤ) (k : ℕ) (hk : k < (hi - lo + 1).toNat) : (rangeZ lo hi)[k]? = some (lo + k) := by
  rw [rangeZ_eq, List.getElem?_map, List.getElem?_range hk]
  rfl

theorem mergeF_perm {α : Type} (le : α → α → Bool) : ∀ (f : ℕ) (xs ys : List α), (mergeF le f xs ys).Perm (xs ++ ys)
  | 0, xs, ys => by simp only [mergeF]; exact List.Perm.refl _
  | _ + 1, [], ys => by simp only [mergeF]; exact List.Perm.refl _
  | _ + 1, x :: xs, [] => by simp only [mergeF]; rw [List.append_nil]
  | f + 1, x :: xs, y :: ys => by
    simp only [mergeF]
    split
    · exact List.Perm.cons x (mergeF_perm le f xs (y :: ys))
    · exact (List.Perm.cons y (mergeF_perm le f (x :: xs) ys)).trans List.perm_middle.symm

theorem msortF_perm {α : Type} (le : α → α → Bool) : ∀ (f : ℕ) (xs : List α), (msortF le f xs).Perm xs
  | 0, xs => by simp only [msortF]; exact List.Perm.refl _
  | f + 1, xs => by
    simp only [msortF]
    split
    · exact List.Perm.refl _
    · refine (mergeF_perm le _ _ _).trans ?_
      refine ((msortF_perm le f _).append (msortF_perm le f _)).trans ?_
      exact List.Perm.of_eq (List.take_append_drop _ _)

theorem mem_msort {α : Type} (le : α → α → Bool) (xs : List α) (x : α) : x ∈ msort le xs ↔ x ∈ xs :=
  (msortF_perm le _ xs).mem_iff

theorem mem_dedupAdj {α : Type} [DecidableEq α] : ∀ (l : List α) (x : α), x ∈ dedupAdj l ↔ x ∈ l
  | [], x => by simp [dedupAdj]
  | a :: l, x => by
    have ih := mem_dedupAdj l
    have e : dedupAdj (a :: l) = (match dedupAdj l with
        | b :: _ => if a = b then dedupAdj l else a :: dedupAdj l
        | [] => [a]) := rfl
    rw [e]
    split
    · next b r heq =>
      split
      · next hab =>
        rw [ih x, List.mem_cons]
        constructor
        · intro h
          exact Or.inr h
        · rintro (h | h)
          · rw [h, hab]
            exact (ih b).mp (by rw [heq]; simp)
          · exact h
      · rw [List.mem_cons, ih x, List.mem_cons]
    · next heq =>
      have hl : l = [] := by
        cases l with
        | nil => rfl
        | cons y ys => exact absurd ((ih y).mpr (by simp)) (by rw [heq]; simp)
      subst hl
      simp

theorem mem_zip_map {α β γ : Type} (f : α → β) (g : α → γ) : ∀ (l : List α) (x : α), x ∈ l →
    (f x, g x) ∈ (l.map f).zip (l.map g)
  | [], x, h => by simp at h
  | a :: l, x, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h
      simp
    · simp only [List.map_cons, List.zip_cons_cons]
      exact List.mem_cons.mpr (Or.inr (mem_zip_map f g l x h))

theorem lookup_zip_map {β γ : Type} (sig : ℤ → β) (h : β → γ) : ∀ (ks : List ℤ) (v : ℤ), v ∈ ks →
    ((ks.zip (ks.map sig)).map fun e => (e.1, h e.2)).lookup v = some (h (sig v))
  | [], v, hv => by simp at hv
  | k :: ks, v, hv => by
    by_cases hvk : v = k
    · subst hvk
      simp [List.lookup]
    · have hv' : v ∈ ks := by
        rcases List.mem_cons.mp hv with h1 | h1
        · exact absurd h1 hvk
        · exact h1
      have ih := lookup_zip_map sig h ks v hv'
      have hb : (v == k) = false := beq_false_of_ne hvk
      simp only [List.map_cons, List.zip_cons_cons, List.lookup, hb, ih]

/-- every value of the rows has a class -/
theorem classMap_lookup (rows : List (ℤ × List ℤ × Option String)) (v : ℤ) (hv : v ∈ rows.map (·.1)) :
    ∃ c, (classMap rows).1.lookup v = some c := by
  unfold classMap
  dsimp only
  exact ⟨_, lookup_zip_map _ (fun s => idxOf s _) _ v (by rw [mem_dedupAdj, mem_msort]; exact hv)⟩

theorem lookup_mem' {β : Type} (l : List (String × β)) (k : String) (b : β) (h : l.lookup k = some b) : (k, b) ∈ l := by
  obtain ⟨l1, l2, hl12, _⟩ := List.lookup_eq_some_iff.mp h
  rw [hl12]
  simp

theorem minL_mem : ∀ (xs : List ℤ) (x : ℤ), xs.foldl min x ∈ x :: xs
  | [], x => by simp
  | y :: ys, x => by
    rw [List.foldl_cons]
    have h := minL_mem ys (min x y)
    rcases List.mem_cons.mp h with h1 | h1
    · rw [h1]
      rcases min_choice x y with h2 | h2
      · rw [h2]; simp
      · rw [h2]; simp
    · simp [h1]

theorem maxL_mem : ∀ (xs : List ℤ) (x : ℤ), xs.foldl max x ∈ x :: xs
  | [], x => by simp
  | y :: ys, x => by
    rw [List.foldl_cons]
    have h := maxL_mem ys (max x y)
    rcases List.mem_cons.mp h with h1 | h1
    · rw [h1]
      rcases max_choice x y with h2 | h2
      · rw [h2]; simp
      · rw [h2]; simp
    · simp [h1]

theorem minL_mem' (l : List ℤ) (h : l ≠ []) : minL l ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons x xs => exact minL_mem xs x

theorem maxL_mem' (l : List ℤ) (h : l ≠ []) : maxL l ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons x xs => exact maxL_mem xs x

/-! ## The sums as forms -/

theorem foldlM_plus {ε α : Type} (g : α → Except ε Lin) : ∀ (l : List α) (L r : Lin),
    l.foldlM (fun tot q => do let f ← g q; pure (tot.plus f)) L = .ok r →
    ∃ fs, l.mapM g = .ok fs ∧ r = fs.foldl Lin.plus L
  | [], L, r, h => by
    rw [List.foldlM_nil] at h
    cases h
    exact ⟨[], rfl, rfl⟩
  | q :: l, L, r, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨L', h1, h2⟩ := except_bind_ok _ _ _ h
    obtain ⟨f, hf, h3⟩ := except_bind_ok _ _ _ h1
    cases h3
    obtain ⟨fs, hfs, hr⟩ := foldlM_plus g l _ r h2
    refine ⟨f :: fs, ?_, hr⟩
    rw [List.mapM_cons, hf, hfs]
    rfl

/-- the place forms of the one sum -/
def sumPlaces (P : ProgB) (codes : ℕ → Codes) : Except String (List Lin) :=
  (List.range P.W).mapM fun q => placeForms (codes (q + 1)) (P.cls (q + 1)) (fun nm => (P.val (q + 1) nm).getD 0 0)

theorem sumForms_one (P : ProgB) (codes : ℕ → Codes) (sums : List Lin) (h : sumForms P codes = .ok sums) (hm : P.m = 1) :
    ∃ s0 fs, sums = [s0] ∧ sumPlaces P codes = .ok fs ∧ s0 = fs.foldl Lin.plus Lin.zero0 := by
  unfold sumForms at h
  rw [hm, show List.range 1 = [0] from rfl, List.mapM_cons, List.mapM_nil] at h
  obtain ⟨s0, h1, h2⟩ := except_bind_ok _ _ _ h
  obtain ⟨rest, h3, h4⟩ := except_bind_ok _ _ _ h2
  cases h3
  cases h4
  obtain ⟨fs, hfs, hs0⟩ := foldlM_plus _ _ _ _ h1
  exact ⟨s0, fs, rfl, hfs, hs0⟩

/-- the sum form at the codes of any classes c: the sum of their values; sound; well formed -/
theorem sum0_facts (P : ProgB) (codes : ℕ → Codes) (fs : List Lin) (hfs : sumPlaces P codes = .ok fs)
    (hnd : ∀ q, 1 ≤ q → q ≤ P.W → (P.cls q).Nodup)
    (c : ℕ → String) (hc : ∀ q, 1 ≤ q → q ≤ P.W → c q ∈ P.cls q) (val : ℕ → ℤ)
    (hval : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, ∀ col, (codes q).cols.lookup nm = some col →
      val col = if nm = c q then 1 else 0) :
    (fs.foldl Lin.plus Lin.zero0).eval val = ((List.range P.W).map fun q => (P.val (q + 1) (c (q + 1))).getD 0 0).sum ∧
    Sound (fs.foldl Lin.plus Lin.zero0) val ∧ (fs.foldl Lin.plus Lin.zero0).WF := by
  have hev := foldl_plus_eval val fs Lin.zero0 wf_zero0
  refine ⟨?_, ?_, hev.2⟩
  · rw [hev.1, eval_zero0, zero_add]
    congr 1
    apply mapM_ok_map _ _ _ _ _ hfs
    intro q hq f hqf
    rw [List.mem_range] at hq
    exact placeForms_eval _ _ _ f hqf (hnd (q + 1) (by omega) (by omega)) (c (q + 1)) (hc (q + 1) (by omega) (by omega))
      val (hval (q + 1) (by omega) (by omega))
  · apply foldl_plus_sound val fs Lin.zero0 wf_zero0 (zero0_sound val)
    intro f hf
    obtain ⟨q, hq, hqf⟩ := mapM_ok_mem _ _ _ hfs f hf
    rw [List.mem_range] at hq
    exact placeForms_sound' _ _ _ f hqf (hnd (q + 1) (by omega) (by omega)) (c (q + 1)) (hc (q + 1) (by omega) (by omega))
      val (hval (q + 1) (by omega) (by omega))

theorem sum0_terms (C : Ctx) (P : ProgB) (codes : ℕ → Codes) (fs : List Lin) (hfs : sumPlaces P codes = .ok fs)
    (hcodes : ∀ q, 1 ≤ q → q ≤ P.W → (codes q).exp = CODE_EXP ∧
      ∀ e ∈ (codes q).cols, e.2 ≠ C.anchor ∧ e.2 ≠ C.nameCol ∧ e.2 ≠ C.constCol ∧ e.2 ∉ C.pool) :
    ∀ e ∈ (fs.foldl Lin.plus Lin.zero0).terms, TermOK C e := by
  apply termOK_foldl C fs Lin.zero0 (by rw [terms_zero0]; simp)
  intro f hf e he
  obtain ⟨q, hq, hqf⟩ := mapM_ok_mem _ _ _ hfs f hf
  rw [List.mem_range] at hq
  obtain ⟨hexp, hcol⟩ := placeForms_terms _ _ _ f hqf e he
  obtain ⟨hcx, hcc⟩ := hcodes (q + 1) (by omega) (by omega)
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hcol
  obtain ⟨a1, a2, a3, _⟩ := hcc p hp
  rw [hpe] at a1 a2 a3
  exact ⟨hexp.trans hcx, a1, a2, a3⟩

/-! ## The codes of any classes -/

open Classical in
/-- the reading's codes when place q holds the class c q: 1 at the column of c q, 0 elsewhere -/
noncomputable def valOf (codes : ℕ → Codes) (W : ℕ) (c : ℕ → String) : ℕ → ℤ :=
  fun col => if ∃ q, 1 ≤ q ∧ q ≤ W ∧ (codes q).cols.lookup (c q) = some col then 1 else 0

theorem valOf_spec (P : ProgB) (codes : ℕ → Codes) (c : ℕ → String)
    (hcodes2 : ∀ q, 1 ≤ q → q ≤ P.W → ((codes q).cols.map (·.2)).Nodup)
    (hdisj : ∀ q q', 1 ≤ q → q ≤ P.W → 1 ≤ q' → q' ≤ P.W → q ≠ q' →
      ∀ e ∈ (codes q).cols, ∀ e' ∈ (codes q').cols, e.2 ≠ e'.2) :
    ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, ∀ col, (codes q).cols.lookup nm = some col →
      valOf codes P.W c col = if nm = c q then 1 else 0 := by
  intro q hq1 hq2 nm _ col hl
  unfold valOf
  by_cases hnm : nm = c q
  · rw [if_pos ⟨q, hq1, hq2, hnm ▸ hl⟩, if_pos hnm]
  · rw [if_neg hnm, if_neg]
    rintro ⟨q', h1, h2, hl'⟩
    have m1 := lookup_mem' _ _ _ hl
    have m2 := lookup_mem' _ _ _ hl'
    by_cases hqq : q = q'
    · subst hqq
      have := List.inj_on_of_nodup_map (hcodes2 q hq1 hq2) m1 m2 rfl
      exact hnm (congrArg Prod.fst this)
    · exact hdisj q q' hq1 hq2 h1 h2 hqq _ m1 _ m2 rfl

/-- the sum form's range contains the static range of lookup_plan.py (the sum form is sound at the classes of least, and of
largest, value at every place) -/
theorem staticRange_within (P : ProgB) (codes : ℕ → Codes) (fs : List Lin) (hfs : sumPlaces P codes = .ok fs)
    (hnd : ∀ q, 1 ≤ q → q ≤ P.W → (P.cls q).Nodup) (hne : ∀ q, 1 ≤ q → q ≤ P.W → P.cls q ≠ [])
    (hcodes2 : ∀ q, 1 ≤ q → q ≤ P.W → ((codes q).cols.map (·.2)).Nodup)
    (hdisj : ∀ q q', 1 ≤ q → q ≤ P.W → 1 ≤ q' → q' ≤ P.W → q ≠ q' →
      ∀ e ∈ (codes q).cols, ∀ e' ∈ (codes q').cols, e.2 ≠ e'.2)
    (lo hi : ℤ) (hlo : (fs.foldl Lin.plus Lin.zero0).lo = some lo) (hhi : (fs.foldl Lin.plus Lin.zero0).hi = some hi) :
    lo ≤ (P.staticRange 0).1 ∧ (P.staticRange 0).2 ≤ hi := by
  have hexmin : ∀ q, ∃ nm : String, 1 ≤ q → q ≤ P.W →
      nm ∈ P.cls q ∧ (P.val q nm).getD 0 0 = minL ((P.cls q).map fun nm => (P.val q nm).getD 0 0) := by
    intro q
    by_cases hq : 1 ≤ q ∧ q ≤ P.W
    · obtain ⟨nm, hnm, he⟩ := List.mem_map.mp (minL_mem' _ (by
        intro h0
        exact hne q hq.1 hq.2 (List.map_eq_nil_iff.mp h0)))
      exact ⟨nm, fun _ _ => ⟨hnm, he⟩⟩
    · exact ⟨"", fun h1 h2 => absurd ⟨h1, h2⟩ hq⟩
  have hexmax : ∀ q, ∃ nm : String, 1 ≤ q → q ≤ P.W →
      nm ∈ P.cls q ∧ (P.val q nm).getD 0 0 = maxL ((P.cls q).map fun nm => (P.val q nm).getD 0 0) := by
    intro q
    by_cases hq : 1 ≤ q ∧ q ≤ P.W
    · obtain ⟨nm, hnm, he⟩ := List.mem_map.mp (maxL_mem' _ (by
        intro h0
        exact hne q hq.1 hq.2 (List.map_eq_nil_iff.mp h0)))
      exact ⟨nm, fun _ _ => ⟨hnm, he⟩⟩
    · exact ⟨"", fun h1 h2 => absurd ⟨h1, h2⟩ hq⟩
  choose cmin hcmin using hexmin
  choose cmax hcmax using hexmax
  obtain ⟨evmin, Smin, _⟩ := sum0_facts P codes fs hfs hnd cmin (fun q h1 h2 => (hcmin q h1 h2).1) _
    (valOf_spec P codes cmin hcodes2 hdisj)
  obtain ⟨evmax, Smax, _⟩ := sum0_facts P codes fs hfs hnd cmax (fun q h1 h2 => (hcmax q h1 h2).1) _
    (valOf_spec P codes cmax hcodes2 hdisj)
  have e1 : ((List.range P.W).map fun q => (P.val (q + 1) (cmin (q + 1))).getD 0 0) =
      (List.range P.W).map fun q => minL ((P.cls (q + 1)).map fun nm => (P.val (q + 1) nm).getD 0 0) := by
    apply List.map_congr_left
    intro q hq
    rw [List.mem_range] at hq
    exact (hcmin (q + 1) (by omega) (by omega)).2
  have e2 : ((List.range P.W).map fun q => (P.val (q + 1) (cmax (q + 1))).getD 0 0) =
      (List.range P.W).map fun q => maxL ((P.cls (q + 1)).map fun nm => (P.val (q + 1) nm).getD 0 0) := by
    apply List.map_congr_left
    intro q hq
    rw [List.mem_range] at hq
    exact (hcmax (q + 1) (by omega) (by omega)).2
  have h1 := Smin.2.1 lo hlo
  have h2 := Smax.2.2.1 hi hhi
  rw [evmin, e1] at h1
  rw [evmax, e2] at h2
  exact ⟨h1, h2⟩

/-! ## The reachable tuples -/

/-- the tuple of the sums over the places pre (as positions q, place q + 1) -/
def psum (P : ProgB) (c : ℕ → String) (pre : List ℕ) : List ℤ :=
  (List.range P.m).map fun i => (pre.map fun q => (P.val (q + 1) (c (q + 1))).getD i 0).sum

theorem psum_nil (P : ProgB) (c : ℕ → String) : psum P c [] = List.replicate P.m 0 := by
  apply List.ext_getElem
  · simp [psum]
  · intro n _ _
    simp [psum]

theorem psum_snoc (P : ProgB) (c : ℕ → String) (pre : List ℕ) (q : ℕ)
    (hlen : (P.val (q + 1) (c (q + 1))).length = P.m) :
    psum P c (pre ++ [q]) = addV (psum P c pre) (P.val (q + 1) (c (q + 1))) := by
  unfold addV
  apply List.ext_getElem
  · simp [psum, hlen]
  · intro n h1 h2
    have hn : n < P.m := by simpa [psum] using h1
    simp only [psum, List.getElem_map, List.getElem_zipWith, List.getElem_range, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [List.getD_eq_getElem _ _ (by omega)]

theorem reachable_inv (P : ProgB) (c : ℕ → String) (hc : ∀ q, 1 ≤ q → q ≤ P.W → c q ∈ P.cls q)
    (hlen : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, (P.val q nm).length = P.m)
    (step : List (List ℤ) → ℕ → Except String (List (List ℤ)))
    (hstep : ∀ reach q r1, step reach q = .ok r1 → r1 = P.reachStep reach (q + 1)) :
    ∀ (qs pre : List ℕ) (reach r : List (List ℤ)), (∀ q ∈ qs, q < P.W) → psum P c pre ∈ reach →
      qs.foldlM step reach = .ok r → psum P c (pre ++ qs) ∈ r
  | [], pre, reach, r, _, hm, h => by
    rw [List.foldlM_nil] at h
    cases h
    simpa using hm
  | q :: qs, pre, reach, r, hq, hm, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨r1, h1, h2⟩ := except_bind_ok _ _ _ h
    have hr1 := hstep reach q r1 h1
    subst hr1
    have hq' : q < P.W := hq q (List.mem_cons.mpr (Or.inl rfl))
    have hmem' : psum P c (pre ++ [q]) ∈ P.reachStep reach (q + 1) := by
      unfold ProgB.reachStep
      rw [mem_dedupAdj, mem_msort, List.mem_flatMap]
      refine ⟨psum P c pre, hm, ?_⟩
      rw [List.mem_map]
      refine ⟨c (q + 1), hc (q + 1) (by omega) (by omega), ?_⟩
      rw [psum_snoc P c pre q (hlen (q + 1) (by omega) (by omega) (c (q + 1)) (hc (q + 1) (by omega) (by omega)))]
    have := reachable_inv P c hc hlen step hstep qs (pre ++ [q]) (P.reachStep reach (q + 1)) r
      (fun q' hq'' => hq q' (List.mem_cons.mpr (Or.inr hq''))) hmem' h2
    simpa using this

/-- **the tuple of the sums of any classes is reachable** -/
theorem sums_mem_reachable (P : ProgB) (reach : List (List ℤ)) (h : P.reachable = .ok reach) (c : ℕ → String)
    (hc : ∀ q, 1 ≤ q → q ≤ P.W → c q ∈ P.cls q)
    (hlen : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, (P.val q nm).length = P.m) : P.sums c ∈ reach := by
  unfold ProgB.reachable at h
  have := reachable_inv P c hc hlen _ ?_ (List.range P.W) [] [List.replicate P.m 0] reach
    (fun q hq => List.mem_range.mp hq) (by rw [psum_nil]; simp) h
  · rw [List.nil_append] at this
    exact this
  · intro reach' q r1 h1
    dsimp only at h1
    split at h1
    · cases h1
    · cases h1
      rfl

theorem bnot_ne {b : Bool} (h : ¬ ((!b) = true)) : b = true := by
  cases b <;> simp_all

theorem mem_zip_map2 {α β γ δ : Type} (f : α → β) (g : β → γ) (k : α → δ) (l : List α) (x : α) (hx : x ∈ l) :
    (g (f x), k x) ∈ ((l.map f).map g).zip (l.map k) := by
  rw [List.map_map]
  exact mem_zip_map (g ∘ f) k l x hx

theorem mem_zip_self_map {α β : Type} (f : α → β) : ∀ (l : List α) (x : α), x ∈ l → (x, f x) ∈ l.zip (l.map f)
  | [], x, h => by simp at h
  | a :: l, x, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h
      simp
    · simp only [List.map_cons, List.zip_cons_cons]
      exact List.mem_cons.mpr (Or.inr (mem_zip_self_map f l x h))

/-! ## The plan of one narrow sum -/

/-- **(B4, kept check) the plan of one sum of at most 256 values**: the class map of the sum over the reachable tuples, and the label
of the class of every reachable tuple is the lookup there -/
theorem lookupPlan_one_narrow (P : ProgB) (pl : PlanB) (h : lookupPlan P = .ok pl) (hm : P.m = 1)
    (hnarrow : (P.staticRange 0).2 - (P.staticRange 0).1 + 1 ≤ 256) :
    ∃ reach, P.reachable = .ok reach ∧
      pl.sumMaps.getD 0 [] =
        (classMap ((reach.zip (reach.map P.lookup)).map fun e => (e.1.getD 0 0, e.1.eraseIdx 0, e.2))).1 ∧
      ∀ r ∈ reach, pl.final.lookup (((pl.sumMaps.getD 0 []).lookup (r.getD 0 0)).getD 0) = some (P.lookup r) := by
  unfold lookupPlan at h
  rw [hm] at h
  dsimp only at h
  by_cases hW : P.W = 0
  · rw [if_pos hW] at h
    cases h
  rw [if_neg hW] at h
  try rw [if_neg (by decide : ¬ ((1 : ℕ) = 0))] at h
  split at h
  · next i tail heq =>
    exfalso
    have hi : i ∈ i :: tail := List.mem_cons.mpr (Or.inl rfl)
    rw [← heq, List.mem_filter, List.mem_range] at hi
    obtain ⟨hi1, hi2⟩ := hi
    have hi0 : i = 0 := by omega
    subst hi0
    have h5 : (P.staticRange 0).2 - (P.staticRange 0).1 + 1 > 256 := of_decide_eq_true hi2
    omega
  · obtain ⟨reach, hreach, h5⟩ := except_bind_ok _ _ _ h
    try dsimp only at h5
    obtain ⟨st, hst, h6⟩ := except_bind_ok _ _ _ h5
    simp only [planStages] at hst
    try rw [if_pos (le_refl 1)] at hst
    cases hst
    dsimp only at h6
    split at h6
    · cases h6
    · next hchk =>
      split at h6
      · cases h6
      · cases h6
        refine ⟨reach, hreach, rfl, ?_⟩
        intro r hr
        have hX := bnot_ne hchk
        have hm2 := List.all_eq_true.mp hX _ (mem_zip_map2 _ _ _ reach r hr)
        exact of_decide_eq_true hm2

/-! ## Template B with one sum -/

/-- **(Template B, one sum) the stages that `sumsUnits` builds are right in whole numbers.**  For a program with one sum, at a mark
where place q holds the class c q (the reading's codes: column 1 for c q, 0 for every other class of the place; the columns of the
places distinct): after the stages, the value that the writer reads lies in the range of its labels, and its label is the lookup at
the sum (none included: then the writer writes nothing); the writer's form reads code columns only. -/
theorem sums_right1 (C : Ctx) (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (P : ProgB) (codes : ℕ → Codes) (first : ℕ) (z : Lin) (labels : List (Option String)) (layer : ℕ) (s : BState)
    (hrun : (sumsUnits C P codes first).run BState.empty = .ok ((z, labels, layer), s))
    (hm : P.m = 1)
    (hnd : ∀ q, 1 ≤ q → q ≤ P.W → (P.cls q).Nodup)
    (hlen : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, (P.val q nm).length = P.m)
    (hcodes : ∀ q, 1 ≤ q → q ≤ P.W → (codes q).exp = CODE_EXP ∧ ((codes q).cols.map (·.2)).Nodup ∧
      ∀ e ∈ (codes q).cols, e.2 ≠ C.anchor ∧ e.2 ≠ C.nameCol ∧ e.2 ≠ C.constCol ∧ e.2 ∉ C.pool)
    (hdisj : ∀ q q', 1 ≤ q → q ≤ P.W → 1 ≤ q' → q' ≤ P.W → q ≠ q' →
      ∀ e ∈ (codes q).cols, ∀ e' ∈ (codes q').cols, e.2 ≠ e'.2)
    (hpoolOK : ∀ c ∈ C.pool, TermOK C (c, 1, CODE_EXP))
    (c : ℕ → String) (hc : ∀ q, 1 ≤ q → q ≤ P.W → c q ∈ P.cls q) (val : ℕ → ℤ)
    (hval : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, ∀ col, (codes q).cols.lookup nm = some col →
      val col = if nm = c q then 1 else 0)
    (hpool0 : ∀ c ∈ C.pool, val c = 0) (hname1 : val C.nameCol = 1) (hconst1 : val C.constCol = 1)
    (hnn : C.nameCol ∉ C.pool) (hcn : C.constCol ∉ C.pool) :
    0 ≤ z.eval (runStages C.sig C.anchor s first val (layer - first)) ∧
    z.eval (runStages C.sig C.anchor s first val (layer - first)) < labels.length ∧
    z.eval (runStages C.sig C.anchor s first val (layer - first)) ≤ z.hi.getD ((labels.length : ℤ) - 1) ∧
    labels.getD (z.eval (runStages C.sig C.anchor s first val (layer - first))).toNat none = P.lookup (P.sums c) ∧
    (∀ e ∈ z.terms, TermOK C e) := by
  -- the sums and the plan
  unfold sumsUnits at hrun
  obtain ⟨sums, s1, h1, h2⟩ := bind_run_ok _ _ _ _ _ hrun
  obtain ⟨hsums, rfl⟩ := liftE_run_ok _ _ _ _ h1
  obtain ⟨pl, s2, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
  obtain ⟨hpl, rfl⟩ := liftE_run_ok _ _ _ _ h3
  obtain ⟨s0, fs, rfl, hfs, hs0⟩ := sumForms_one P codes sums hsums hm
  subst hs0
  obtain ⟨sum0, hsum0⟩ : ∃ x : ℤ, x = ((List.range P.W).map fun q => (P.val (q + 1) (c (q + 1))).getD 0 0).sum :=
    ⟨_, rfl⟩
  have hsums_c : P.sums c = [sum0] := by
    unfold ProgB.sums
    rw [hm, hsum0]
    rfl
  rw [hsums_c]
  obtain ⟨hev, hS, hWF⟩ := sum0_facts P codes fs hfs hnd c hc val hval
  rw [← hsum0] at hev
  have hT := sum0_terms C P codes fs hfs (fun q h1 h2 => ⟨(hcodes q h1 h2).1, (hcodes q h1 h2).2.2⟩)
  obtain ⟨lo, hlo⟩ := Option.isSome_iff_exists.mp hS.2.2.2.1
  obtain ⟨hi, hhi⟩ := Option.isSome_iff_exists.mp hS.2.2.2.2
  have hlo_le : lo ≤ sum0 := by rw [← hev]; exact hS.2.1 lo hlo
  have hle_hi : sum0 ≤ hi := by rw [← hev]; exact hS.2.2.1 hi hhi
  have hm1 : ¬ (P.m > 1) := by omega
  rw [if_neg hm1] at h4
  dsimp only at h4
  simp only [List.getD_cons_zero, hlo, hhi, Option.getD_some] at h4
  by_cases hnar : hi - lo + 1 ≤ 256
  · -- one sum of at most 256 values: the writer reads the shifted sum, with the labels of its classes
    rw [if_pos hnar] at h4
    cases h4
    have hv0 : runStages C.sig C.anchor BState.empty first val (first - first) = val := by
      rw [Nat.sub_self]
      rfl
    rw [hv0]
    have hzev : ((fs.foldl Lin.plus Lin.zero0).shiftTo0 lo hi).eval val = sum0 - lo := by
      rw [eval_shiftTo0 _ _ _ _ hWF, hev]
    rw [hzev, fillR_length, List.length_map, rangeZ_length, shiftTo0_hi]
    have hk : (((hi - lo + 1).toNat : ℕ) : ℤ) = hi - lo + 1 := Int.toNat_of_nonneg (by omega)
    refine ⟨by omega, by rw [hk]; omega, by simp only [Option.getD_some]; omega, ?_, ?_⟩
    · -- the label
      have hstat := staticRange_within P codes fs hfs hnd (fun q h1 h2 => List.ne_nil_of_mem (hc q h1 h2))
        (fun q h1 h2 => (hcodes q h1 h2).2.1) hdisj lo hi hlo hhi
      obtain ⟨reach, hreach, hmap, hfin⟩ := lookupPlan_one_narrow P pl hpl hm (by omega)
      have hr : [sum0] ∈ reach := hsums_c ▸ sums_mem_reachable P reach hreach c hc hlen
      have hrow : sum0 ∈ ((reach.zip (reach.map P.lookup)).map
          fun e => (e.1.getD 0 0, e.1.eraseIdx 0, e.2)).map (·.1) :=
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨([sum0], P.lookup [sum0]), mem_zip_self_map P.lookup reach [sum0] hr, rfl⟩,
          rfl⟩
      obtain ⟨cl, hcl⟩ := classMap_lookup _ sum0 hrow
      rw [← hmap] at hcl
      have hfl := hfin [sum0] hr
      rw [List.getD_cons_zero, hcl, Option.getD_some] at hfl
      have hk' : (sum0 - lo).toNat < (hi - lo + 1).toNat := by omega
      rw [List.getD_eq_getElem?_getD, fillR_some _ _ (P.lookup [sum0]) ?_]
      · rfl
      · rw [List.getElem?_map, rangeZ_getElem? lo hi _ hk']
        have e : lo + (((sum0 - lo).toNat : ℕ) : ℤ) = sum0 := by omega
        rw [e]
        simp only [Option.map, hcl, hfl]
        try rfl
    · -- the terms
      intro e he
      have he' : e ∈ ((fs.foldl Lin.plus Lin.zero0).plus (Lin.make (-lo) [] (some (-lo)) (some (-lo)) none)).terms := he
      obtain ⟨e', he'', h1', h2'⟩ := terms_plus_from _ _ e he'
      rcases List.mem_append.mp he'' with h5 | h5
      · obtain ⟨a1, a2, a3, a4⟩ := hT e' h5
        exact ⟨h2' ▸ a1, h1' ▸ a2, h1' ▸ a3, h1' ▸ a4⟩
      · rw [(make_const_terms _ _ _ _ _).2] at h5
        simp at h5
  · -- a wider sum: the period rule
    rw [if_neg hnar] at h4
    split at h4
    · next M hM =>
      by_cases hMb : 2 * ((M : ℤ) - 1) + 1 > 256
      · rw [if_pos hMb] at h4
        cases h4
      · rw [if_neg hMb] at h4
        obtain ⟨hM1, hper⟩ := periodOf_spec _ lo hi M hM
        have := period_right C (evalSumProp_holds C hna hca hnexp) P codes first lo hi M z labels layer s h4 hM1
          (fun x h1 h2 => hper x h1 h2) c hc hnd val hval
          (fun q h1 h2 => ⟨(hcodes q h1 h2).1, (hcodes q h1 h2).2.2⟩) hpoolOK hpool0 hname1 hconst1 hnn hcn
          ⟨by rw [← hsum0]; exact hlo_le, by rw [← hsum0]; exact hle_hi⟩
        rw [← hsum0] at this
        exact this
    · cases h4

end VC.TB
