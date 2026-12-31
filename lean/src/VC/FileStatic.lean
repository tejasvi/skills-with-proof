/-
VC.FileStatic: the slots of a valid file.
* `validB_spec`: what `File.validB` checks, as propositions over the programs' indices;
* the layers of a program's stages are strictly increasing (`incr`), so a layer holds at most one of its stages: the one counted by
  the layers below it (`cntL`; `flatMap_layer`, `slotsOf_eq`, `unitsAtL_eq`);
* the slots of a layer are distinct (from `disjointRanges`, `slotsAt_nodup`) and below the number of slots (`slotsAt_lt`), and
  every unit in them is a unit of a stage of a program of the file placed in that layer (`mem_slotsAt_idx`);
* a sum over the slots of a layer is the sum over the programs of the sums over their units in the layer (`slotsAt_sum_idx`).
-/
import VC.ProgFacts
import VC.FileSlots

namespace VC

/-! ## Strictly increasing layers -/

/-- the number of layers of the list below x -/
def cntL (ls : List ℕ) (x : ℕ) : ℕ := ls.countP (fun a => decide (a < x))

theorem incr_cons {a : ℕ} {l : List ℕ} (h : incr (a :: l) = true) : incr l = true ∧ ∀ b ∈ l, a < b := by
  induction l generalizing a with
  | nil => exact ⟨rfl, fun b hb => by simp at hb⟩
  | cons b rest ih =>
    simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, hrest⟩ := h
    refine ⟨hrest, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with hc | hc
    · rw [hc]; exact hab
    · exact lt_trans hab ((ih hrest).2 c hc)

theorem incr_nodup : ∀ (l : List ℕ), incr l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := incr_cons h
    exact List.nodup_cons.mpr ⟨fun ha => lt_irrefl a (h2 a ha), incr_nodup l h1⟩

theorem cntL_cons (a : ℕ) (l : List ℕ) (x : ℕ) : cntL (a :: l) x = cntL l x + if a < x then 1 else 0 := by
  unfold cntL
  rw [List.countP_cons]
  simp

theorem cntL_zero (l : List ℕ) (x : ℕ) (h : ∀ b ∈ l, x ≤ b) : cntL l x = 0 := by
  unfold cntL
  rw [List.countP_eq_zero]
  intro b hb
  simp only [decide_eq_true_eq, not_lt]
  exact h b hb

/-- the count below x + 1 is the count below x, plus one when x is a layer of the list -/
theorem cntL_succ (l : List ℕ) (hnd : l.Nodup) (x : ℕ) : cntL l (x + 1) = cntL l x + if x ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [cntL]
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rw [cntL_cons, cntL_cons, ih hnd.2]
    by_cases hax : a = x
    · subst hax
      rw [if_neg hnd.1, if_pos (Nat.lt_succ_self a), if_neg (lt_irrefl a), if_pos (List.mem_cons.mpr (Or.inl rfl))]
    · have h1 : (x ∈ a :: l) ↔ x ∈ l := by
        rw [List.mem_cons]
        exact ⟨fun h => h.resolve_left (Ne.symm hax), Or.inr⟩
      by_cases hxl : x ∈ l
      · rw [if_pos hxl, if_pos (h1.mpr hxl)]
        by_cases hal : a < x
        · rw [if_pos hal, if_pos (by omega)]
        · rw [if_neg hal, if_neg (by omega)]
      · rw [if_neg hxl, if_neg (fun h => hxl (h1.mp h))]
        by_cases hal : a < x
        · rw [if_pos hal, if_pos (by omega)]
        · rw [if_neg hal, if_neg (by omega)]

/-- at the k-th layer of a strictly increasing list, k layers lie below -/
theorem cntL_getElem : ∀ (l : List ℕ), incr l = true → ∀ k (hk : k < l.length), cntL l l[k] = k
  | [], _, k, hk => absurd hk (by simp)
  | a :: l, h, k, hk => by
    obtain ⟨h1, h2⟩ := incr_cons h
    cases k with
    | zero =>
      show cntL (a :: l) a = 0
      rw [cntL_cons, if_neg (lt_irrefl a), cntL_zero l a (fun b hb => (h2 b hb).le)]
    | succ k =>
      have hk' : k < l.length := by simp at hk; omega
      show cntL (a :: l) l[k] = k + 1
      rw [cntL_cons, cntL_getElem l h1 k hk', if_pos (h2 _ (List.getElem_mem hk'))]

/-- **the stage of a program in layer x**: a list made of its stages, by layer, holds in layer x the stage counted by the layers
below x, or nothing -/
theorem flatMap_layer {β : Type} (f : List SUnit × (ℕ × ℕ) → List β) :
    ∀ (st : List (List SUnit)) (pl : List (ℕ × ℕ)), st.length = pl.length → incr (pl.map (·.1)) = true → ∀ x,
      ((st.zip pl).flatMap fun e => if e.2.1 == x then f e else []) =
        if x ∈ pl.map (·.1) then f (st.getD (cntL (pl.map (·.1)) x) [], pl.getD (cntL (pl.map (·.1)) x) (0, 0)) else []
  | [], [], _, _, x => by simp
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | s :: st, p :: pl, h, hinc, x => by
    have hlen : st.length = pl.length := by simpa using h
    rw [List.map_cons] at hinc
    obtain ⟨h1, h2⟩ := incr_cons hinc
    have ih := flatMap_layer f st pl hlen h1 x
    show (if p.1 == x then f (s, p) else []) ++ ((st.zip pl).flatMap fun e => if e.2.1 == x then f e else []) = _
    rw [ih, List.map_cons]
    by_cases hx : p.1 = x
    · have hnot : x ∉ pl.map (·.1) := fun hm => lt_irrefl x (hx ▸ h2 x hm)
      have h0 : cntL (p.1 :: pl.map (·.1)) x = 0 := by
        rw [cntL_cons, if_neg (by omega), cntL_zero _ x (fun b hb => (hx ▸ h2 b hb).le)]
      rw [if_pos (show (p.1 == x) = true by simp [hx]), if_neg hnot, List.append_nil,
        if_pos (List.mem_cons.mpr (Or.inl hx.symm)), h0]
      rfl
    · rw [if_neg (show ¬ ((p.1 == x) = true) by simp [hx]), List.nil_append]
      by_cases hm : x ∈ pl.map (·.1)
      · have hlt : p.1 < x := h2 x hm
        rw [if_pos hm, if_pos (List.mem_cons_of_mem _ hm), cntL_cons, if_pos hlt]
        rfl
      · rw [if_neg hm, if_neg (fun h => by rcases List.mem_cons.mp h with h | h; exact hx h.symm; exact hm h)]

/-- the slots of the stages of one program in layer L -/
def slotsOf (st : List (List SUnit)) (pl : List (ℕ × ℕ)) (L : ℕ) : List (ℕ × SUnit) :=
  (st.zip pl).flatMap fun e => if e.2.1 == L then (withIdx e.1).map fun ju => (e.2.2 + ju.1, ju.2) else []

theorem slotsAt_eq (Fl : File) (L : ℕ) : Fl.slotsAt L = (Fl.stages.zip Fl.place).flatMap fun sp => slotsOf sp.1 sp.2 L :=
  rfl

theorem slotsOf_eq (st : List (List SUnit)) (pl : List (ℕ × ℕ)) (hlen : st.length = pl.length)
    (hinc : incr (pl.map (·.1)) = true) (x : ℕ) :
    slotsOf st pl x = if x ∈ pl.map (·.1) then
      (withIdx (st.getD (cntL (pl.map (·.1)) x) [])).map
        (fun ju => ((pl.getD (cntL (pl.map (·.1)) x) (0, 0)).2 + ju.1, ju.2)) else [] :=
  by
    have h := flatMap_layer (fun e : List SUnit × (ℕ × ℕ) => (withIdx e.1).map fun ju : ℕ × SUnit => (e.2.2 + ju.1, ju.2))
      st pl hlen hinc x
    exact h

theorem unitsAtL_eq (st : List (List SUnit)) (pl : List (ℕ × ℕ)) (hlen : st.length = pl.length)
    (hinc : incr (pl.map (·.1)) = true) (x : ℕ) :
    unitsAtL st pl x = if x ∈ pl.map (·.1) then st.getD (cntL (pl.map (·.1)) x) [] else [] :=
  flatMap_layer (fun e => e.1) st pl hlen hinc x

theorem unitsAtL_slotsOf (st : List (List SUnit)) (pl : List (ℕ × ℕ)) (hlen : st.length = pl.length)
    (hinc : incr (pl.map (·.1)) = true) (x : ℕ) : (slotsOf st pl x).map (·.2) = unitsAtL st pl x := by
  rw [slotsOf_eq st pl hlen hinc x, unitsAtL_eq st pl hlen hinc x]
  split_ifs
  · rw [List.map_map]
    exact withIdx_snd _
  · rfl

/-! ## The slots of a layer -/

/-- the blocks of a file: every stage of every program with its (layer, first slot) -/
def File.blocks (Fl : File) : List (List SUnit × (ℕ × ℕ)) := (Fl.stages.zip Fl.place).flatMap fun sp => sp.1.zip sp.2

/-- the slots of a block in layer L -/
def contL (L : ℕ) (e : List SUnit × (ℕ × ℕ)) : List (ℕ × SUnit) :=
  if e.2.1 == L then (withIdx e.1).map fun ju => (e.2.2 + ju.1, ju.2) else []

theorem slotsAt_blocks (Fl : File) (L : ℕ) : Fl.slotsAt L = Fl.blocks.flatMap (contL L) := by
  unfold File.slotsAt File.blocks contL
  rw [List.flatMap_assoc]

theorem ranges_blocks (Fl : File) : Fl.ranges = Fl.blocks.map fun e => (e.2.1, e.2.2, e.2.2 + e.1.length) := by
  unfold File.ranges File.blocks
  rw [List.map_flatMap]

theorem mem_contL (L : ℕ) (e : List SUnit × (ℕ × ℕ)) (ju : ℕ × SUnit) (h : ju ∈ contL L e) :
    e.2.1 = L ∧ e.2.2 ≤ ju.1 ∧ ju.1 < e.2.2 + e.1.length := by
  unfold contL at h
  split_ifs at h with hL
  · rw [List.mem_map] at h
    obtain ⟨jv, hjv, hs⟩ := h
    unfold withIdx at hjv
    have h1 := (List.of_mem_zip hjv).1
    rw [List.mem_range] at h1
    rw [← hs]
    exact ⟨by simpa using hL, by simp, by simp; omega⟩
  · simp at h

theorem nodup_contL (L : ℕ) (e : List SUnit × (ℕ × ℕ)) : ((contL L e).map (·.1)).Nodup := by
  unfold contL
  split_ifs
  · rw [List.map_map]
    unfold withIdx
    have h : ((List.range e.1.length).zip e.1).map ((·.1) ∘ fun ju : ℕ × SUnit => (e.2.2 + ju.1, ju.2)) =
        (List.range e.1.length).map (fun i => e.2.2 + i) := by
      rw [show ((·.1) ∘ fun ju : ℕ × SUnit => (e.2.2 + ju.1, ju.2)) = (fun i => e.2.2 + i) ∘ Prod.fst from rfl,
        ← List.map_map, List.map_fst_zip (by simp)]
    rw [h]
    exact List.Nodup.map (fun a b hab => Nat.add_left_cancel hab) List.nodup_range
  · simp

theorem nodup_blocks (L : ℕ) : ∀ (bs : List (List SUnit × (ℕ × ℕ))),
    disjointRanges (bs.map fun e => (e.2.1, e.2.2, e.2.2 + e.1.length)) = true →
    ((bs.flatMap (contL L)).map (·.1)).Nodup
  | [], _ => by simp
  | b :: bs, h => by
    rw [List.map_cons] at h
    unfold disjointRanges at h
    rw [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hall, hrest⟩ := h
    rw [List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨nodup_contL L b, nodup_blocks L bs hrest, ?_⟩
    intro s hs t ht hst
    rw [List.mem_map] at hs ht
    obtain ⟨ju, hju, rfl⟩ := hs
    obtain ⟨jv, hjv, rfl⟩ := ht
    rw [List.mem_flatMap] at hjv
    obtain ⟨q, hq, hjvq⟩ := hjv
    obtain ⟨hbL, hb1, hb2⟩ := mem_contL L b ju hju
    obtain ⟨hqL, hq1, hq2⟩ := mem_contL L q jv hjvq
    have hd := hall _ (List.mem_map_of_mem hq)
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hd
    omega

/-- **the slots of a layer of a valid file are distinct** -/
theorem slotsAt_nodup (Fl : File) (hd : disjointRanges Fl.ranges = true) (L : ℕ) : ((Fl.slotsAt L).map (·.1)).Nodup := by
  rw [slotsAt_blocks]
  rw [ranges_blocks] at hd
  exact nodup_blocks L Fl.blocks hd

/-- **the slots of a layer lie below the number of slots** -/
theorem slotsAt_lt (Fl : File) (upl : ℕ) (hb : ∀ e ∈ Fl.blocks, e.2.2 + e.1.length ≤ upl) (L : ℕ) :
    ∀ ju ∈ Fl.slotsAt L, ju.1 < upl := by
  intro ju hju
  rw [slotsAt_blocks, List.mem_flatMap] at hju
  obtain ⟨e, he, hju⟩ := hju
  have h1 := mem_contL L e ju hju
  have h2 := hb e he
  omega

/-- every slot of a layer belongs to a stage of a program of the file placed there -/
theorem mem_slotsAt_idx (Fl : File) (L : ℕ) (ju : ℕ × SUnit) (h : ju ∈ Fl.slotsAt L) :
    ∃ i, i < Fl.stages.length ∧ i < Fl.place.length ∧ ju ∈ slotsOf (Fl.stages.getD i []) (Fl.place.getD i []) L := by
  rw [slotsAt_eq, List.mem_flatMap] at h
  obtain ⟨sp, hsp, h2⟩ := h
  obtain ⟨i, hi, hspi⟩ := List.mem_iff_getElem.mp hsp
  rw [List.length_zip] at hi
  have hi1 : i < Fl.stages.length := lt_of_lt_of_le hi (min_le_left _ _)
  have hi2 : i < Fl.place.length := lt_of_lt_of_le hi (min_le_right _ _)
  refine ⟨i, hi1, hi2, ?_⟩
  have hsp' : sp = (Fl.stages[i], Fl.place[i]) := by rw [← hspi, List.getElem_zip]
  rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2]
  rw [hsp'] at h2
  exact h2

/-- a sum over the pairs of two lists of the same length, by index -/
theorem sum_zip_range {α β : Type} (g : α × β → ℚ) (a0 : α) (b0 : β) :
    ∀ (l : List α) (m : List β), l.length = m.length →
      ((l.zip m).map g).sum = ∑ i ∈ Finset.range l.length, g (l.getD i a0, m.getD i b0)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: m, h => by
    have hl : l.length = m.length := by simpa using h
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, sum_zip_range g a0 b0 l m hl, List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- **a sum over the slots of a layer, by program** -/
theorem slotsAt_sum_idx (Fl : File) (hlen : Fl.stages.length = Fl.place.length) (L : ℕ) (g : SUnit → ℚ) :
    ((Fl.slotsAt L).map fun ju => g ju.2).sum =
      ∑ i ∈ Finset.range Fl.stages.length, ((unitsAtL (Fl.stages.getD i []) (Fl.place.getD i []) L).map g).sum := by
  rw [slotsAt_sum, sum_zip_range (fun sp => ((unitsAtL sp.1 sp.2 L).map g).sum) [] [] _ _ hlen]

/-! ## What validity checks -/

theorem all_zip_getD {α β : Type} (p : α × β → Bool) (a0 : α) (b0 : β) :
    ∀ (l : List α) (m : List β), (l.zip m).all p = true → ∀ i, i < l.length → i < m.length →
      p (l.getD i a0, m.getD i b0) = true
  | [], _, _, i, hi, _ => absurd hi (by simp)
  | _ :: _, [], _, i, _, hi => absurd hi (by simp)
  | a :: l, b :: m, h, i, hi1, hi2 => by
    rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      simp only [List.getD_cons_succ]
      exact all_zip_getD p a0 b0 l m h.2 i (by simpa using hi1) (by simpa using hi2)

/-- **what `File.validB` checks**, by the programs' indices -/
theorem validB_spec {M : HostC} {Rd : Reading} {lib : AnsLib} {Fl : File} (h : Fl.validB M Rd lib = true) :
    Fl.first = Rd.first ∧ 1 ≤ Fl.first ∧ Fl.stages.length = Fl.progs.length ∧ Fl.place.length = Fl.progs.length ∧
    (Fl.progs.map (·.name)).Nodup ∧
    (∀ i < Fl.progs.length, progStages M Rd lib (Fl.progs.getD i default) = .ok (Fl.stages.getD i [])) ∧
    (∀ i < Fl.progs.length, (Fl.stages.getD i []).length = (Fl.place.getD i []).length ∧
      ((Fl.place.getD i []).getLast?.map (·.1)) = some Fl.depth ∧ incr ((Fl.place.getD i []).map (·.1)) = true ∧
      (∀ e ∈ Fl.place.getD i [], Fl.first ≤ e.1) ∧
      (∀ e ∈ (Fl.stages.getD i []).zip (Fl.place.getD i []), e.2.2 + e.1.length ≤ M.upl)) ∧
    disjointRanges Fl.ranges = true := by
  unfold File.validB at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun i hi => ?_, fun i hi => ?_, h8⟩
  · have hp := all_zip_getD _ default [] Fl.progs Fl.stages h6 i hi (by omega)
    simp only at hp
    cases hps : progStages M Rd lib (Fl.progs.getD i default) with
    | error e => rw [hps] at hp; simp at hp
    | ok st =>
      rw [hps] at hp
      simp only [beq_iff_eq] at hp
      rw [hp]
  · have hp := all_zip_getD _ [] [] Fl.stages Fl.place h7 i (by omega) (by omega)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hp
    obtain ⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩ := hp
    exact ⟨q1, q2, q3, q4, q5⟩

/-- every block of a valid file fits into its layer -/
theorem blocks_fit {M : HostC} {Rd : Reading} {lib : AnsLib} {Fl : File} (h : Fl.validB M Rd lib = true) :
    ∀ e ∈ Fl.blocks, e.2.2 + e.1.length ≤ M.upl := by
  obtain ⟨-, -, h3, h4, -, -, h7, -⟩ := validB_spec h
  intro e he
  unfold File.blocks at he
  rw [List.mem_flatMap] at he
  obtain ⟨sp, hsp, he⟩ := he
  obtain ⟨i, hi, hspi⟩ := List.mem_iff_getElem.mp hsp
  rw [List.length_zip] at hi
  have hi1 : i < Fl.stages.length := lt_of_lt_of_le hi (min_le_left _ _)
  have hi2 : i < Fl.place.length := lt_of_lt_of_le hi (min_le_right _ _)
  have hsp' : sp = (Fl.stages[i], Fl.place[i]) := by rw [← hspi, List.getElem_zip]
  have h7i := (h7 i (by omega)).2.2.2.2
  rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at h7i
  rw [hsp'] at he
  exact h7i e he

end VC
