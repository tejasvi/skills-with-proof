/-
VC.DownEntries: the down entries of a gate layer of a file (`Cert.layerOf (toBlock us)`).  For units with distinct slots, the down
entry of channel c and slot j is worth exactly the unit's down entry at c (its first entry for c, 0 if none) when the compiler's
check `SUnit.ok` holds (`layer_dn_val`); a slot without a unit has zero down entries (`dn_entryBits_none`).
-/
import VC.LayerEntries
import VC.TemplateBLin

open B16 NetSem NetSem2

namespace VC

/-- the entry of slot ju in the down row of channel c: its nonzero down entry at c, as bits -/
def dnOpt (c : ℕ) (ju : ℕ × SUnit) : Option (ℕ × ℕ) :=
  match ju.2.down.lookup c with
  | some x => if x ≠ 0 then some (ju.1, qBits x) else none
  | none => none

theorem toBlock_dn (us : List (ℕ × SUnit)) :
    (toBlock us).dn = (downCols us).map fun c => ⟨c, none, us.filterMap (dnOpt c)⟩ := rfl

theorem dnOpt_key (c : ℕ) (ju : ℕ × SUnit) (e : ℕ × ℕ) (h : dnOpt c ju = some e) : e.1 = ju.1 := by
  unfold dnOpt at h
  split at h
  · split_ifs at h
    cases h
    rfl
  · cases h

theorem dnOpt_val (c j : ℕ) (u : SUnit) :
    ((dnOpt c (j, u)).map (·.2)).getD 0 = qBits ((u.down.lookup c).getD 0) := by
  unfold dnOpt
  cases h : u.down.lookup c with
  | none => simp [qBits]
  | some x =>
    by_cases hx : x = 0
    · simp [hx, qBits]
    · simp [hx]

/-- the rest of a row whose entries carry the slot of their unit: at a slot without a unit, 0 -/
theorem restAt_filterMap_none (f : ℕ × SUnit → Option (ℕ × ℕ)) (hf : ∀ ju e, f ju = some e → e.1 = ju.1) (j : ℕ) :
    ∀ (us : List (ℕ × SUnit)), (∀ u, (j, u) ∉ us) → Cert.restAt (us.filterMap f) j = 0
  | [], _ => rfl
  | ju :: us, h => by
    have hne : ju.1 ≠ j := by
      intro e
      apply h ju.2
      have : ju = (j, ju.2) := by rw [← e]
      rw [← this]
      exact List.mem_cons_self
    have ih := restAt_filterMap_none f hf j us (fun u hu => h u (List.mem_cons_of_mem _ hu))
    cases hfj : f ju with
    | none =>
      simp only [List.filterMap, hfj]
      exact ih
    | some e =>
      have he := hf _ _ hfj
      simp only [List.filterMap, hfj]
      unfold Cert.restAt
      rw [if_neg (by rw [he]; exact hne)]
      exact ih

/-- the rest of a row whose entries carry the slot of their unit, units with distinct slots: at the slot of a unit, its entry -/
theorem restAt_filterMap (f : ℕ × SUnit → Option (ℕ × ℕ)) (hf : ∀ ju e, f ju = some e → e.1 = ju.1) (j : ℕ) (u : SUnit) :
    ∀ (us : List (ℕ × SUnit)), (us.map (·.1)).Nodup → (j, u) ∈ us →
      Cert.restAt (us.filterMap f) j = ((f (j, u)).map (·.2)).getD 0
  | [], _, hm => by simp at hm
  | ju :: us, hnd, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with h | h
    · subst h
      have hnone : ∀ u', (j, u') ∉ us := by
        intro u' hu'
        apply hnd.1
        exact List.mem_map.mpr ⟨(j, u'), hu', rfl⟩
      cases hfj : f (j, u) with
      | none =>
        simp only [List.filterMap, hfj, Option.map_none, Option.getD_none]
        exact restAt_filterMap_none f hf j us hnone
      | some e =>
        have he := hf _ _ hfj
        simp only [List.filterMap, hfj, Option.map_some, Option.getD_some]
        unfold Cert.restAt
        rw [if_pos he]
    · have hne : ju.1 ≠ j := by
        intro e
        apply hnd.1
        rw [List.mem_map]
        exact ⟨(j, u), h, e.symm⟩
      have ih := restAt_filterMap f hf j u us hnd.2 h
      cases hfj : f ju with
      | none =>
        simp only [List.filterMap, hfj]
        exact ih
      | some e =>
        have he := hf _ _ hfj
        simp only [List.filterMap, hfj]
        unfold Cert.restAt
        rw [if_neg (by rw [he]; exact hne)]
        exact ih

theorem find_beq_nat (a : ℕ) : ∀ (l : List ℕ), l.find? (fun x => x == a) = if a ∈ l then some a else none
  | [] => by simp
  | x :: l => by
    by_cases hx : x = a
    · subst hx
      simp
    · rw [List.find?_cons_of_neg (by simpa using hx), find_beq_nat a l]
      have hx' : a ≠ x := fun e => hx e.symm
      simp [List.mem_cons, hx']

/-- a channel where some unit has a nonzero down entry is a channel of the layer's down rows -/
theorem mem_downCols (us : List (ℕ × SUnit)) (j : ℕ) (u : SUnit) (hm : (j, u) ∈ us) (c : ℕ) (x : ℚ) (hx : (c, x) ∈ u.down)
    (hx0 : x ≠ 0) : c ∈ downCols us := by
  unfold downCols
  rw [List.mem_map]
  refine ⟨(c : ℤ), ?_, by simp⟩
  rw [(TB.setU_spec _).2, List.mem_flatMap]
  refine ⟨(j, u), hm, ?_⟩
  rw [List.mem_map]
  exact ⟨(c, x), List.mem_filter.mpr ⟨hx, by simpa using hx0⟩, rfl⟩

/-- the bits of the down entry of channel c and the slot of a unit: the bits of its down entry at c -/
theorem dn_entryBits (us : List (ℕ × SUnit)) (hnd : (us.map (·.1)).Nodup) (vq j : ℕ) (u : SUnit) (hm : (j, u) ∈ us)
    (c : ℕ) : Cert.entryBits (toBlock us).dn vq c j = qBits ((u.down.lookup c).getD 0) := by
  unfold Cert.entryBits
  rw [toBlock_dn, List.find?_map]
  have e : ((fun r : Cert.RowSpec => r.i == c) ∘ fun c' => (⟨c', none, us.filterMap (dnOpt c')⟩ : Cert.RowSpec)) =
      (fun x => x == c) := by
    funext x
    rfl
  rw [e, find_beq_nat]
  by_cases hc : c ∈ downCols us
  · rw [if_pos hc]
    show Cert.restAt (us.filterMap (dnOpt c)) j = _
    rw [restAt_filterMap (dnOpt c) (dnOpt_key c) j u us hnd hm, dnOpt_val]
  · rw [if_neg hc]
    show 0 = _
    cases hl : u.down.lookup c with
    | none => simp [qBits]
    | some x =>
      by_cases hx : x = 0
      · simp [hx, qBits]
      · exact absurd (mem_downCols us j u hm c x (lookup_mem_nat _ _ _ hl) hx) hc

/-- a slot without a unit has zero down entries -/
theorem dn_entryBits_none (us : List (ℕ × SUnit)) (vq j : ℕ) (h : ∀ u, (j, u) ∉ us) (c : ℕ) :
    Cert.entryBits (toBlock us).dn vq c j = 0 := by
  unfold Cert.entryBits
  rw [toBlock_dn, List.find?_map]
  have e : ((fun r : Cert.RowSpec => r.i == c) ∘ fun c' => (⟨c', none, us.filterMap (dnOpt c')⟩ : Cert.RowSpec)) =
      (fun x => x == c) := by
    funext x
    rfl
  rw [e, find_beq_nat]
  by_cases hc : c ∈ downCols us
  · rw [if_pos hc]
    exact restAt_filterMap_none (dnOpt c) (dnOpt_key c) j us h
  · rw [if_neg hc]
    rfl

/-- **the down entry of channel c and slot j**: exactly the down entry at c of the unit in slot j -/
theorem layer_dn_val (us : List (ℕ × SUnit)) (hnd : (us.map (·.1)).Nodup) (vq : ℕ) {d H G m F : ℕ}
    (c : Fin d) (j : Fin F) (u : SUnit) (hm : (j.val, u) ∈ us) (hok : u.ok = true) :
    ((Cert.layerOf (toBlock us) vq d H G m F).dn c j).fin ∧
      ((Cert.layerOf (toBlock us) vq d H G m F).dn c j).val = (((u.down.lookup c.val).getD 0 : ℚ) : ℝ) := by
  show (Cert.bv (Cert.entryBits (toBlock us).dn vq c.val j.val)).fin ∧
    (Cert.bv (Cert.entryBits (toBlock us).dn vq c.val j.val)).val = _
  rw [dn_entryBits us hnd vq j.val u hm c.val]
  exact qBits_val _ (qOk_lookup u.down (SUnit.ok_down hok) c.val)

/-- the entries of a slot without a unit are +0 -/
theorem layer_empty (us : List (ℕ × SUnit)) (vq : ℕ) {d H G m F : ℕ} (j : Fin F) (h : ∀ u, (j.val, u) ∉ us) :
    (∀ c : Fin d, (Cert.layerOf (toBlock us) vq d H G m F).g j c = 0#16) ∧
    (∀ c : Fin d, (Cert.layerOf (toBlock us) vq d H G m F).u j c = 0#16) ∧
    (∀ c : Fin d, (Cert.layerOf (toBlock us) vq d H G m F).dn c j = 0#16) := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩
  · show Cert.bv (Cert.entryBits (toBlock us).g vq j.val c.val) = 0#16
    rw [(gate_entryBits_none us vq j.val h c.val).1]
    rfl
  · show Cert.bv (Cert.entryBits (toBlock us).u vq j.val c.val) = 0#16
    rw [(gate_entryBits_none us vq j.val h c.val).2]
    rfl
  · show Cert.bv (Cert.entryBits (toBlock us).dn vq c.val j.val) = 0#16
    rw [dn_entryBits_none us vq j.val h c.val]
    rfl

end VC
