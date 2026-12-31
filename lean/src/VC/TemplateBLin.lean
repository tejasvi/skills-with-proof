/-
VC.TemplateBLin: the whole-number meaning of the linear forms (`Lin`) as Template B builds them; lemma B1 of the plan (each sum is a
sum over the places of a place form, and the forms' recorded values and ranges hold every value they take).  On top of VC.LinFacts
(values of make, plus, scaled, stored; distinct columns):
* values: `eval_plusR`, `eval_shiftTo0`, `eval_zero0`, a sum over a list of forms `foldl_plus_eval`, and the value of a place form at
  the reading's codes of one class, `placeForms_eval`;
* soundness: `Sound L val` (the value lies in the recorded set of values and between the recorded least and largest value, both
  present): `make_sound`, `plus_sound`, `placeForms_sound'`, `foldl_plus_sound`, `zero0_sound`.
-/
import VC.LinFacts
import VC.TemplateBCompile

namespace VC.TB

open VC

/-! ## Values -/

theorem eval_eq (L : Lin) (val : ℕ → ℤ) : L.eval val = L.const + evalTerms L.terms val := rfl

/-- the constant and the terms of a form that `make` builds -/
theorem make_const_terms (c : ℤ) (t : List (ℕ × ℤ × ℤ)) (lo hi : Option ℤ) (vs : Option (List ℤ)) :
    (Lin.make c t lo hi vs).const = c ∧ (Lin.make c t lo hi vs).terms = t.filter (fun e => e.2.1 ≠ 0) := by
  unfold Lin.make
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem terms_stored (col : ℕ) (e lo hi : ℤ) : (Lin.stored col e lo hi).terms = [(col, 1, e)] := by
  unfold Lin.stored
  rw [(make_const_terms _ _ _ _ _).2]
  simp

/-- the value of a sum with a given range (`plusR`) -/
theorem eval_plusR (L M : Lin) (lo hi : ℤ) (val : ℕ → ℤ) (hL : L.WF) :
    (L.plusR M lo hi).eval val = L.eval val + M.eval val := by
  obtain ⟨_, h1⟩ := mergeTerms_spec val M.terms L.terms hL
  unfold Lin.plusR
  dsimp only
  split
  · rename_i hemp
    have h0 : evalTerms ((Lin.mergeTerms L.terms M.terms).filter fun e => e.2.1 ≠ 0) val = 0 := by
      rw [List.isEmpty_iff.mp hemp]; rfl
    rw [evalTerms_filter, h1] at h0
    rw [Lin.eval_make, evalTerms_nil, eval_eq, eval_eq]
    linarith
  · rw [Lin.eval_make, evalTerms_filter, h1, eval_eq, eval_eq]
    ring

theorem wf_plusR (L M : Lin) (lo hi : ℤ) (hL : L.WF) : (L.plusR M lo hi).WF := by
  have h := (mergeTerms_spec (fun _ => 0) M.terms L.terms hL).1
  unfold Lin.plusR
  dsimp only
  split
  · exact Lin.wf_make _ _ _ _ _ (by simp)
  · exact Lin.wf_make _ _ _ _ _ (List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h)

/-- the shifted form of gates.py (`z = s - lo` with the range 0 .. hi - lo) -/
theorem eval_shiftTo0 (s : Lin) (lo hi : ℤ) (val : ℕ → ℤ) (hs : s.WF) : (s.shiftTo0 lo hi).eval val = s.eval val - lo := by
  have e : (s.shiftTo0 lo hi).eval val = (s.plus (Lin.make (-lo) [] (some (-lo)) (some (-lo)) none)).eval val := rfl
  rw [e, Lin.eval_plus _ _ hs, Lin.eval_make, evalTerms_nil]
  ring

theorem wf_shiftTo0 (s : Lin) (lo hi : ℤ) (hs : s.WF) : (s.shiftTo0 lo hi).WF := Lin.wf_plus _ _ hs

theorem shiftTo0_hi (s : Lin) (lo hi : ℤ) : (s.shiftTo0 lo hi).hi = some (hi - lo) := rfl
theorem shiftTo0_lo (s : Lin) (lo hi : ℤ) : (s.shiftTo0 lo hi).lo = some 0 := rfl

theorem eval_zero0 (val : ℕ → ℤ) : Lin.zero0.eval val = 0 := by
  unfold Lin.zero0
  rw [Lin.eval_make, evalTerms_nil, add_zero]

theorem wf_zero0 : Lin.zero0.WF := Lin.wf_make _ _ _ _ _ (by simp)

/-- **(B1) the value of a sum of forms over a list** (the places of a sum, or of a group): the sum of their values -/
theorem foldl_plus_eval (val : ℕ → ℤ) : ∀ (fs : List Lin) (L : Lin), L.WF →
    (fs.foldl Lin.plus L).eval val = L.eval val + (fs.map fun f => f.eval val).sum ∧ (fs.foldl Lin.plus L).WF
  | [], L, h => ⟨by simp, h⟩
  | f :: fs, L, h => by
    obtain ⟨h3, h4⟩ := foldl_plus_eval val fs (L.plus f) (Lin.wf_plus L f h)
    refine ⟨?_, h4⟩
    rw [List.foldl_cons, h3, Lin.eval_plus L f h, List.map_cons, List.sum_cons]
    ring

/-! ## The value of a place form at the reading's codes -/

/-- the value of the terms that a partial map of a list gives -/
theorem evalTerms_filterMap {β : Type} (F : β → Option (ℕ × ℤ × ℤ)) (val : ℕ → ℤ) : ∀ l : List β,
    evalTerms (l.filterMap F) val = (l.map fun x => evalTerms (F x).toList val).sum
  | [] => rfl
  | x :: l => by
    rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← evalTerms_filterMap F val l]
    cases F x <;> simp [evalTerms]

/-- the terms of a place form: every class with a column contributes (value - base) times its column -/
theorem evalTerms_placeTerms (cp : Codes) (tbl : String → ℤ) (base : ℤ) (val : ℕ → ℤ) (classes : List String) :
    evalTerms (classes.filterMap fun nm => match cp.cols.lookup nm with
      | some col => if tbl nm - base ≠ 0 then some (col, tbl nm - base, cp.exp) else none
      | none => none) val =
    (classes.map fun nm => match cp.cols.lookup nm with
      | some col => (tbl nm - base) * val col
      | none => 0).sum := by
  rw [evalTerms_filterMap]
  congr 1
  apply List.map_congr_left
  intro nm _
  cases cp.cols.lookup nm with
  | none => simp [evalTerms]
  | some col =>
    by_cases h0 : tbl nm - base = 0
    · simp [h0, evalTerms]
    · simp [h0, evalTerms]

/-- with the codes of the class nm0 (column 1 for nm0, 0 for the other classes of the place), the sum over the classes is
tbl nm0 - base if nm0 has a column, 0 otherwise -/
theorem sum_placeTerms (cp : Codes) (tbl : String → ℤ) (base : ℤ) (val : ℕ → ℤ) (nm0 : String) : ∀ classes : List String,
    classes.Nodup → (∀ nm ∈ classes, ∀ col, cp.cols.lookup nm = some col → val col = if nm = nm0 then 1 else 0) →
    (classes.map fun nm => match cp.cols.lookup nm with
      | some col => (tbl nm - base) * val col
      | none => 0).sum = if nm0 ∈ classes ∧ (cp.cols.lookup nm0).isSome then tbl nm0 - base else 0
  | [], _, _ => by simp
  | nm :: rest, hnd, hval => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons]
    have ih := sum_placeTerms cp tbl base val nm0 rest hnd.2
      (fun n hn col hc => hval n (List.mem_cons.mpr (Or.inr hn)) col hc)
    rw [ih]
    by_cases hnm : nm = nm0
    · subst hnm
      have hnot : nm ∉ rest := hnd.1
      cases hl : cp.cols.lookup nm with
      | none => simp [hnot]
      | some col =>
        have hv : val col = 1 := by simpa using hval nm (by simp) col hl
        simp [hnot, hv]
    · have hmem : (nm0 ∈ nm :: rest) ↔ nm0 ∈ rest :=
        ⟨fun h => (List.mem_cons.mp h).resolve_left (Ne.symm hnm), fun h => List.mem_cons.mpr (Or.inr h)⟩
      have hterm : (match cp.cols.lookup nm with
          | some col => (tbl nm - base) * val col
          | none => 0) = 0 := by
        cases hl : cp.cols.lookup nm with
        | none => rfl
        | some col =>
          have hv : val col = 0 := by simpa [hnm] using hval nm (by simp) col hl
          simp [hv]
      rw [hterm, zero_add]
      simp only [hmem]

theorem eq_singleton_of_mem_of_length_le_one {α : Type} (l : List α) (a : α) (hm : a ∈ l) (hl : l.length ≤ 1) : l = [a] := by
  match l, hm, hl with
  | [x], hm, _ =>
    simp only [List.mem_singleton] at hm
    rw [hm]
  | [], hm, _ => simp at hm
  | _ :: _ :: _, _, hl =>
    simp only [List.length_cons] at hl
    omega

/-- what `placeForms` returns: at most one implicit class, and the form `make base terms` with the set of the table's values -/
theorem placeForms_ok (cp : Codes) (classes : List String) (tbl : String → ℤ) (L : Lin)
    (h : placeForms cp classes tbl = .ok L) :
    (classes.filter fun nm => (cp.cols.lookup nm).isNone).length ≤ 1 ∧
    L = Lin.make (match (classes.filter fun nm => (cp.cols.lookup nm).isNone).head? with | some nm => tbl nm | none => 0)
      (classes.filterMap fun nm => match cp.cols.lookup nm with
        | some col => if tbl nm - (match (classes.filter fun nm => (cp.cols.lookup nm).isNone).head? with
            | some nm => tbl nm | none => 0) ≠ 0
          then some (col, tbl nm - (match (classes.filter fun nm => (cp.cols.lookup nm).isNone).head? with
            | some nm => tbl nm | none => 0), cp.exp) else none
        | none => none) none none (some (classes.map tbl)) := by
  unfold placeForms at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hle
    cases h
    exact ⟨by simpa using hle, rfl⟩

/-- **(B1) the value of a place form**: at the reading's codes of a class nm0 of the place (column 1 for nm0, 0 for every other
class of the place that has a column), the form that `placeForms` makes of the table tbl takes the value tbl nm0 -/
theorem placeForms_eval (cp : Codes) (classes : List String) (tbl : String → ℤ) (L : Lin)
    (h : placeForms cp classes tbl = .ok L) (hnd : classes.Nodup) (nm0 : String) (hnm0 : nm0 ∈ classes) (val : ℕ → ℤ)
    (hval : ∀ nm ∈ classes, ∀ col, cp.cols.lookup nm = some col → val col = if nm = nm0 then 1 else 0) :
    L.eval val = tbl nm0 := by
  obtain ⟨hlen, hL⟩ := placeForms_ok cp classes tbl L h
  rw [hL, Lin.eval_make, evalTerms_placeTerms, sum_placeTerms cp tbl _ val nm0 classes hnd hval]
  by_cases hc : (cp.cols.lookup nm0).isSome
  · rw [if_pos ⟨hnm0, hc⟩]; ring
  · rw [if_neg (fun h => hc h.2), add_zero]
    -- nm0 is the implicit class, the only class without a column
    have hnone : (cp.cols.lookup nm0).isNone = true := by
      cases h : cp.cols.lookup nm0 with
      | none => rfl
      | some x => rw [h] at hc; exact absurd rfl hc
    have hmem : nm0 ∈ classes.filter fun nm => (cp.cols.lookup nm).isNone := by
      rw [List.mem_filter]
      exact ⟨hnm0, hnone⟩
    rw [eq_singleton_of_mem_of_length_le_one _ nm0 hmem hlen]
    rfl

/-! ## Soundness of the recorded values and ranges -/

theorem mem_insU (x : ℤ) : ∀ (l : List ℤ) (y : ℤ), y ∈ insU x l ↔ y = x ∨ y ∈ l
  | [], y => by simp [insU]
  | z :: zs, y => by
    unfold insU
    by_cases h1 : x < z
    · rw [if_pos h1]
      simp only [List.mem_cons]
    · rw [if_neg h1]
      by_cases h2 : x = z
      · rw [if_pos h2]
        subst h2
        simp only [List.mem_cons]
        tauto
      · rw [if_neg h2]
        simp only [List.mem_cons, mem_insU x zs y]
        tauto

theorem insU_sorted (x : ℤ) : ∀ l : List ℤ, l.Pairwise (· < ·) → (insU x l).Pairwise (· < ·)
  | [], _ => by simp [insU]
  | z :: zs, h => by
    rw [List.pairwise_cons] at h
    unfold insU
    by_cases h1 : x < z
    · rw [if_pos h1, List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr h⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact h1
      · exact lt_trans h1 (h.1 y hy)
    · rw [if_neg h1]
      by_cases h2 : x = z
      · rw [if_pos h2]
        exact List.pairwise_cons.mpr h
      · rw [if_neg h2, List.pairwise_cons]
        refine ⟨?_, insU_sorted x zs h.2⟩
        intro y hy
        rw [mem_insU] at hy
        rcases hy with rfl | hy
        · exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        · exact h.1 y hy

/-- `setU` gives a strictly increasing list of the same elements -/
theorem setU_spec (l : List ℤ) : (setU l).Pairwise (· < ·) ∧ ∀ y, y ∈ setU l ↔ y ∈ l := by
  have key : ∀ (l acc : List ℤ), acc.Pairwise (· < ·) → (l.foldl (fun acc x => insU x acc) acc).Pairwise (· < ·) ∧
      ∀ y, y ∈ l.foldl (fun acc x => insU x acc) acc ↔ y ∈ acc ∨ y ∈ l := by
    intro l
    induction l with
    | nil => intro acc h; simp [h]
    | cons x xs ih =>
      intro acc h
      obtain ⟨h1, h2⟩ := ih (insU x acc) (insU_sorted x acc h)
      refine ⟨by simpa only [List.foldl_cons] using h1, fun y => ?_⟩
      simp only [List.foldl_cons]
      rw [h2, mem_insU]
      simp only [List.mem_cons]
      tauto
  obtain ⟨h1, h2⟩ := key l [] List.Pairwise.nil
  exact ⟨h1, fun y => by unfold setU; rw [h2]; simp⟩

theorem head_rel {R : ℤ → ℤ → Prop} : ∀ (s : List ℤ), s.Pairwise R → ∀ a, s.head? = some a → ∀ y ∈ s, a = y ∨ R a y
  | [], _, a, ha, _, _ => by simp at ha
  | b :: t, hs, a, ha, y, hy => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rw [List.pairwise_cons] at hs
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · left; rfl
    · right; exact hs.1 y hy

/-- an element of a list lies in its `setU`, between its least and largest element -/
theorem setU_bounds (l : List ℤ) (x : ℤ) (hx : x ∈ l) :
    x ∈ setU l ∧ (∀ a, (setU l).head? = some a → a ≤ x) ∧ (∀ b, (setU l).getLast? = some b → x ≤ b) := by
  obtain ⟨hs, hm⟩ := setU_spec l
  have hx' : x ∈ setU l := (hm x).mpr hx
  refine ⟨hx', fun a ha => ?_, fun b hb => ?_⟩
  · rcases head_rel (setU l) hs a ha x hx' with h | h
    · exact le_of_eq h
    · exact le_of_lt h
  · have hs' : (setU l).reverse.Pairwise (fun a b => b < a) := List.pairwise_reverse.mpr hs
    have hb' : (setU l).reverse.head? = some b := by rw [List.head?_reverse]; exact hb
    rcases head_rel _ hs' b hb' x (List.mem_reverse.mpr hx') with h | h
    · exact le_of_eq h.symm
    · exact le_of_lt h

/-- the head and the last element of `setU l` exist when l is not empty -/
theorem setU_ends (l : List ℤ) (x : ℤ) (hx : x ∈ l) : ((setU l).head?).isSome ∧ ((setU l).getLast?).isSome := by
  have hx' : x ∈ setU l := ((setU_spec l).2 x).mpr hx
  have hne : setU l ≠ [] := List.ne_nil_of_mem hx'
  constructor
  · cases h : setU l with
    | nil => exact absurd h hne
    | cons a t => simp
  · rw [← List.head?_reverse]
    cases h : (setU l).reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp h) hne
    | cons a t => simp

/-- **a sound form**: its value lies in its recorded set of values and between its recorded least and largest values, both of
which it has -/
def Sound (L : Lin) (val : ℕ → ℤ) : Prop :=
  (∀ vs, L.vals = some vs → L.eval val ∈ vs) ∧ (∀ a, L.lo = some a → a ≤ L.eval val) ∧
    (∀ b, L.hi = some b → L.eval val ≤ b) ∧ L.lo.isSome ∧ L.hi.isSome

/-- `make` with its discriminant written out -/
theorem make_def (c : ℤ) (t : List (ℕ × ℤ × ℤ)) (lo hi : Option ℤ) (vs : Option (List ℤ)) : Lin.make c t lo hi vs =
    match (if ((t.filter fun e => e.2.1 ≠ 0).isEmpty && vs.isNone && lo.isNone) = true then some [c] else vs) with
    | some l => ⟨c, t.filter (fun e => e.2.1 ≠ 0), some (setU l), (setU l).head?, (setU l).getLast?⟩
    | none => ⟨c, t.filter (fun e => e.2.1 ≠ 0), none, lo, hi⟩ := rfl

/-- a form with a set of values (and its least and largest) is sound when its value lies in the set -/
theorem sound_of_vals (c : ℤ) (t : List (ℕ × ℤ × ℤ)) (l : List ℤ) (val : ℕ → ℤ)
    (hx : c + evalTerms (t.filter fun e => e.2.1 ≠ 0) val ∈ l) :
    Sound ⟨c, t.filter (fun e => e.2.1 ≠ 0), some (setU l), (setU l).head?, (setU l).getLast?⟩ val := by
  obtain ⟨h1, h2, h3⟩ := setU_bounds l _ hx
  obtain ⟨e1, e2⟩ := setU_ends l _ hx
  refine ⟨?_, h2, h3, e1, e2⟩
  intro vs' hvs'
  have hv : setU l = vs' := Option.some.inj hvs'
  rw [← hv]
  exact h1

theorem make_sound (c : ℤ) (t : List (ℕ × ℤ × ℤ)) (lo hi : Option ℤ) (vs : Option (List ℤ)) (val : ℕ → ℤ)
    (hvs : ∀ l, vs = some l → c + evalTerms t val ∈ l)
    (hlo : vs = none → ¬ ((t.filter fun e => e.2.1 ≠ 0) = [] ∧ lo = none) → ∃ a, lo = some a ∧ a ≤ c + evalTerms t val)
    (hhi : vs = none → ¬ ((t.filter fun e => e.2.1 ≠ 0) = [] ∧ lo = none) → ∃ b, hi = some b ∧ c + evalTerms t val ≤ b) :
    Sound (Lin.make c t lo hi vs) val := by
  have hf : evalTerms (t.filter fun e => e.2.1 ≠ 0) val = evalTerms t val := evalTerms_filter t val
  rw [make_def]
  by_cases hc : ((t.filter fun e => e.2.1 ≠ 0).isEmpty && vs.isNone && lo.isNone) = true
  · rw [if_pos hc]
    have hx : c + evalTerms (t.filter fun e => e.2.1 ≠ 0) val ∈ [c] := by
      simp only [Bool.and_eq_true] at hc
      rw [List.isEmpty_iff.mp hc.1.1]
      simp [evalTerms]
    exact sound_of_vals c t [c] val hx
  · rw [if_neg hc]
    cases vs with
    | some l =>
      exact sound_of_vals c t l val (by rw [hf]; exact hvs l rfl)
    | none =>
      have hc' : ¬ ((t.filter fun e => e.2.1 ≠ 0) = [] ∧ lo = none) := by
        rintro ⟨h1, h2⟩
        apply hc
        rw [h1, h2]
        rfl
      obtain ⟨a, ha, ha'⟩ := hlo rfl hc'
      obtain ⟨b, hb, hb'⟩ := hhi rfl hc'
      show Sound ⟨c, t.filter (fun e => e.2.1 ≠ 0), none, lo, hi⟩ val
      refine ⟨fun vs' h => absurd h (by simp), fun a' h => ?_, fun b' h => ?_, ?_, ?_⟩
      · have h' : lo = some a' := h
        rw [ha] at h'
        have : a = a' := Option.some.inj h'
        show a' ≤ c + evalTerms (t.filter fun e => e.2.1 ≠ 0) val
        rw [hf, ← this]
        exact ha'
      · have h' : hi = some b' := h
        rw [hb] at h'
        have : b = b' := Option.some.inj h'
        show c + evalTerms (t.filter fun e => e.2.1 ≠ 0) val ≤ b'
        rw [hf, ← this]
        exact hb'
      · show lo.isSome = true
        rw [ha]; rfl
      · show hi.isSome = true
        rw [hb]; rfl

/-- the recorded values and range of a sum of forms, as `plus` makes them -/
def plusRec (L M : Lin) : Option (List ℤ) × Option ℤ × Option ℤ :=
  let t := (Lin.mergeTerms L.terms M.terms).filter fun e => e.2.1 ≠ 0
  let disjoint := L.terms.all fun e => !(M.terms.any (·.1 == e.1))
  let lo : Option ℤ := do let a ← L.lo; let b ← M.lo; pure (a + b)
  let hi : Option ℤ := do let a ← L.hi; let b ← M.hi; pure (a + b)
  if t.isEmpty then (none, none, none)
  else if L.lo.isSome && M.lo.isSome then
    match L.vals, M.vals with
    | some a, some b =>
      if decide (a.length * b.length ≤ 4096) && disjoint then (some (a.flatMap fun x => b.map (x + ·)), none, none)
      else (none, lo, hi)
    | _, _ => (none, lo, hi)
  else (none, none, none)

theorem plus_eq (L M : Lin) : L.plus M = Lin.make (L.const + M.const)
    ((Lin.mergeTerms L.terms M.terms).filter fun e => e.2.1 ≠ 0) (plusRec L M).2.1 (plusRec L M).2.2 (plusRec L M).1 := rfl

theorem optAdd_some (x y : Option ℤ) (r : ℤ) (h : (do let a ← x; let b ← y; pure (a + b) : Option ℤ) = some r) :
    ∃ a b, x = some a ∧ y = some b ∧ r = a + b := by
  cases x with
  | none => cases h
  | some a =>
    cases y with
    | none => cases h
    | some b =>
      change some (a + b) = some r at h
      exact ⟨a, b, rfl, rfl, (Option.some.inj h).symm⟩

theorem optAdd_isSome (x y : Option ℤ) (hx : x.isSome) (hy : y.isSome) :
    ∃ r, (do let a ← x; let b ← y; pure (a + b) : Option ℤ) = some r := by
  cases x with
  | none => simp at hx
  | some a =>
    cases y with
    | none => simp at hy
    | some b => exact ⟨a + b, rfl⟩


/-- the three cases of `plus`'s recorded values and range, for forms that have a least value: no term left (a constant); both forms
with recorded values (their sum set); otherwise the sums of the least and of the largest values -/
theorem plusRec_cases (L M : Lin) (sL : L.lo.isSome) (sM : M.lo.isSome) :
    ((Lin.mergeTerms L.terms M.terms).filter (fun e => e.2.1 ≠ 0) = [] ∧ plusRec L M = (none, none, none)) ∨
    (∃ a b, L.vals = some a ∧ M.vals = some b ∧ plusRec L M = (some (a.flatMap fun x => b.map (x + ·)), none, none)) ∨
    plusRec L M = (none, (do let a ← L.lo; let b ← M.lo; pure (a + b)), (do let a ← L.hi; let b ← M.hi; pure (a + b))) := by
  have hlm : (L.lo.isSome && M.lo.isSome) = true := by simp [sL, sM]
  by_cases ht : ((Lin.mergeTerms L.terms M.terms).filter (fun e => e.2.1 ≠ 0)).isEmpty = true
  · left
    refine ⟨List.isEmpty_iff.mp ht, ?_⟩
    unfold plusRec
    dsimp only
    rw [if_pos ht]
  · right
    cases hva : L.vals with
    | none =>
      right
      unfold plusRec
      dsimp only
      rw [if_neg ht, if_pos hlm, hva]
    | some a =>
      cases hvb : M.vals with
      | none =>
        right
        unfold plusRec
        dsimp only
        rw [if_neg ht, if_pos hlm, hva, hvb]
      | some b =>
        by_cases hc : (decide (a.length * b.length ≤ 4096) && (L.terms.all fun e => !(M.terms.any (·.1 == e.1)))) = true
        · left
          refine ⟨a, b, rfl, rfl, ?_⟩
          unfold plusRec
          dsimp only
          rw [if_neg ht, if_pos hlm, hva, hvb]
          dsimp only
          rw [if_pos hc]
        · right
          unfold plusRec
          dsimp only
          rw [if_neg ht, if_pos hlm, hva, hvb]
          dsimp only
          rw [if_neg hc]

/-- **(B1) sums of sound forms are sound** (when the first form's columns are distinct) -/
theorem plus_sound (L M : Lin) (val : ℕ → ℤ) (hL : L.WF) (sL : Sound L val) (sM : Sound M val) : Sound (L.plus M) val := by
  have hxv : L.const + M.const + evalTerms ((Lin.mergeTerms L.terms M.terms).filter (fun e => e.2.1 ≠ 0)) val =
      L.eval val + M.eval val := by
    rw [evalTerms_filter, (mergeTerms_spec val M.terms L.terms hL).2, eval_eq, eval_eq]
    ring
  rw [plus_eq]
  rcases plusRec_cases L M sL.2.2.2.1 sM.2.2.2.1 with ⟨ht, hr⟩ | ⟨a, b, ha, hb, hr⟩ | hr
  · rw [hr]
    apply make_sound
    · intro l hl; cases hl
    · intro _ hne
      exact absurd ⟨by rw [ht]; rfl, rfl⟩ hne
    · intro _ hne
      exact absurd ⟨by rw [ht]; rfl, rfl⟩ hne
  · rw [hr]
    apply make_sound
    · intro l hl
      simp only [Option.some.injEq] at hl
      subst hl
      rw [hxv, List.mem_flatMap]
      exact ⟨L.eval val, sL.1 a ha, List.mem_map.mpr ⟨M.eval val, sM.1 b hb, rfl⟩⟩
    · intro h; cases h
    · intro h; cases h
  · rw [hr]
    apply make_sound
    · intro l hl; cases hl
    · intro _ _
      obtain ⟨r, hr'⟩ := optAdd_isSome L.lo M.lo sL.2.2.2.1 sM.2.2.2.1
      refine ⟨r, hr', ?_⟩
      obtain ⟨u, v, hu, hv, he⟩ := optAdd_some _ _ _ hr'
      rw [hxv, he]
      exact add_le_add (sL.2.1 u hu) (sM.2.1 v hv)
    · intro _ _
      obtain ⟨r, hr'⟩ := optAdd_isSome L.hi M.hi sL.2.2.2.2 sM.2.2.2.2
      refine ⟨r, hr', ?_⟩
      obtain ⟨u, v, hu, hv, he⟩ := optAdd_some _ _ _ hr'
      rw [hxv, he]
      exact add_le_add (sL.2.2.1 u hu) (sM.2.2.1 v hv)

theorem zero0_sound (val : ℕ → ℤ) : Sound Lin.zero0 val := by
  unfold Lin.zero0
  apply make_sound
  · intro l hl; cases hl
  · intro _ _; exact ⟨0, rfl, by simp [evalTerms_nil]⟩
  · intro _ _; exact ⟨0, rfl, by simp [evalTerms_nil]⟩

/-- **(B1) a sum of sound forms over a list is sound** -/
theorem foldl_plus_sound (val : ℕ → ℤ) : ∀ (fs : List Lin) (L : Lin), L.WF → Sound L val →
    (∀ f ∈ fs, Sound f val) → Sound (fs.foldl Lin.plus L) val
  | [], L, _, sL, _ => sL
  | f :: fs, L, hL, sL, hfs => by
    rw [List.foldl_cons]
    exact foldl_plus_sound val fs (L.plus f) (Lin.wf_plus L f hL) (plus_sound L f val hL sL (hfs f (by simp)))
      (fun g hg => hfs g (List.mem_cons.mpr (Or.inr hg)))

/-- **(B1) a place form is sound** at the reading's codes of a class of the place -/
theorem placeForms_sound' (cp : Codes) (classes : List String) (tbl : String → ℤ) (L : Lin)
    (h : placeForms cp classes tbl = .ok L) (hnd : classes.Nodup) (nm0 : String) (hnm0 : nm0 ∈ classes) (val : ℕ → ℤ)
    (hval : ∀ nm ∈ classes, ∀ col, cp.cols.lookup nm = some col → val col = if nm = nm0 then 1 else 0) :
    Sound L val := by
  have he := placeForms_eval cp classes tbl L h hnd nm0 hnm0 val hval
  obtain ⟨_, hL⟩ := placeForms_ok cp classes tbl L h
  rw [hL] at he ⊢
  rw [Lin.eval_make] at he
  apply make_sound
  · intro l hl
    simp only [Option.some.injEq] at hl
    subst hl
    rw [he]
    exact List.mem_map.mpr ⟨nm0, hnm0, rfl⟩
  · intro h; cases h
  · intro h; cases h

/-- a stored column is sound when it holds a whole number of its range -/
theorem stored_sound (col : ℕ) (e lo hi : ℤ) (val : ℕ → ℤ) (h1 : lo ≤ val col) (h2 : val col ≤ hi) :
    Sound (Lin.stored col e lo hi) val := by
  unfold Lin.stored
  apply make_sound
  · intro l hl; cases hl
  · intro _ _; exact ⟨lo, rfl, by simpa [evalTerms] using h1⟩
  · intro _ _; exact ⟨hi, rfl, by simpa [evalTerms] using h2⟩

end VC.TB
