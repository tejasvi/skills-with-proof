/-
VC.FileSlots: the bookkeeping of a file's gate layers.  The units of gate layer L with their slots (`File.slotsAt`) are, program
after program, the units of the program's stages placed in L (`unitsAtL`); a sum over the slots is the sum over the programs of the
sums over their units in L (`slotsAt_sum`); a sum over programs with distinct names whose terms vanish for every program but one is
that program's term (`sum_single_name`).  The integer state of a mark along the layers (`stateL`): the units of the called program in
each layer applied in turn.
-/
import VC.MarkStep

open B16 NetSem NetSem2

namespace VC

theorem withIdx_snd {α : Type} (l : List α) : (withIdx l).map (·.2) = l := by
  unfold withIdx
  exact List.map_snd_zip (by simp)

theorem sum_flatMap_map {α β : Type} (l : List α) (h : α → List β) (f : β → ℚ) :
    ((l.flatMap h).map f).sum = (l.map fun a => ((h a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

/-- the units of one program (stages st placed at pl) in gate layer L -/
def unitsAtL (st : List (List SUnit)) (pl : List (ℕ × ℕ)) (L : ℕ) : List SUnit :=
  (st.zip pl).flatMap fun e => if e.2.1 == L then e.1 else []

/-- **a sum over the slots of gate layer L is the sum over the programs of the sums over their units in L** -/
theorem slotsAt_sum (Fl : File) (L : ℕ) (g : SUnit → ℚ) :
    ((Fl.slotsAt L).map fun ju => g ju.2).sum =
      ((Fl.stages.zip Fl.place).map fun sp => ((unitsAtL sp.1 sp.2 L).map g).sum).sum := by
  unfold File.slotsAt
  rw [sum_flatMap_map]
  congr 1
  apply List.map_congr_left
  intro sp _
  rw [sum_flatMap_map]
  unfold unitsAtL
  rw [sum_flatMap_map]
  congr 1
  apply List.map_congr_left
  intro e _
  by_cases h : e.2.1 = L
  · rw [if_pos (show (e.2.1 == L) = true by simp [h]), if_pos (show (e.2.1 == L) = true by simp [h]), List.map_map]
    have e1 : ((fun ju : ℕ × SUnit => g ju.2) ∘ fun ju : ℕ × SUnit => (e.2.2 + ju.1, ju.2)) = fun ju => g ju.2 := by
      funext ju
      rfl
    rw [e1]
    have e2 : (withIdx e.1).map (fun ju : ℕ × SUnit => g ju.2) = ((withIdx e.1).map (·.2)).map g := by
      rw [List.map_map]
      rfl
    rw [e2, withIdx_snd]
  · rw [if_neg (show ¬((e.2.1 == L) = true) by simp [h]), if_neg (show ¬((e.2.1 == L) = true) by simp [h])]
    rfl

/-- the membership in the slots of gate layer L: a unit of a stage of a program placed in L -/
theorem mem_slotsAt (Fl : File) (L : ℕ) (ju : ℕ × SUnit) (h : ju ∈ Fl.slotsAt L) :
    ∃ sp ∈ Fl.stages.zip Fl.place, ju.2 ∈ unitsAtL sp.1 sp.2 L := by
  unfold File.slotsAt at h
  rw [List.mem_flatMap] at h
  obtain ⟨sp, hsp, h2⟩ := h
  refine ⟨sp, hsp, ?_⟩
  rw [List.mem_flatMap] at h2
  obtain ⟨e, he, h3⟩ := h2
  unfold unitsAtL
  rw [List.mem_flatMap]
  refine ⟨e, he, ?_⟩
  by_cases hL : e.2.1 = L
  · rw [if_pos (show (e.2.1 == L) = true by simp [hL])] at h3 ⊢
    rw [List.mem_map] at h3
    obtain ⟨ju', hju', rfl⟩ := h3
    have : ju'.2 ∈ (withIdx e.1).map (·.2) := List.mem_map.mpr ⟨ju', hju', rfl⟩
    rwa [withIdx_snd] at this
  · rw [if_neg (show ¬((e.2.1 == L) = true) by simp [hL])] at h3
    exact absurd h3 List.not_mem_nil

/-- a sum over a list whose keys are distinct, with terms 0 off the key k0: the term of the entry with key k0 (0 if none) -/
theorem sum_single_key {α : Type} (key : α → String) (f : α → ℚ) (k0 : String) :
    ∀ (l : List α), (l.map key).Nodup → (∀ a ∈ l, key a ≠ k0 → f a = 0) →
      (l.map f).sum = ((l.find? fun a => key a == k0).map f).getD 0
  | [], _, _ => by simp
  | a :: l, hnd, hf => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := sum_single_key key f k0 l hnd.2 (fun b hb => hf b (List.mem_cons_of_mem _ hb))
    by_cases ha : key a = k0
    · have hfind : (a :: l).find? (fun b => key b == k0) = some a := by
        simp [List.find?, ha]
      rw [hfind]
      have hrest : (l.map f).sum = 0 := by
        rw [ih]
        have hnone : l.find? (fun b => key b == k0) = none := by
          rw [List.find?_eq_none]
          intro b hb hb2
          apply hnd.1
          rw [List.mem_map]
          refine ⟨b, hb, ?_⟩
          have : key b = k0 := by simpa using hb2
          rw [this, ha]
        rw [hnone]
        rfl
      rw [List.map_cons, List.sum_cons, hrest, add_zero]
      rfl
    · have hb : (key a == k0) = false := by simp [ha]
      have hfind : (a :: l).find? (fun b => key b == k0) = l.find? (fun b => key b == k0) := by
        simp only [List.find?, hb]
      rw [hfind, List.map_cons, List.sum_cons, hf a List.mem_cons_self ha, zero_add, ih]

/-- the integer state of a mark along the gate layers first, first + 1, ...: in each layer the units of the called program (stages
st placed at pl) applied to the state before (exact when they are) -/
def stateL (sig anchor : ℕ) (st : List (List SUnit)) (pl : List (ℕ × ℕ)) (first : ℕ) (val0 : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => val0
  | i + 1 => fun c => (stageVal sig anchor (unitsAtL st pl (first + i)) (stateL sig anchor st pl first val0 i) c).floor

end VC
