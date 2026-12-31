/-
VC.LayerEntries: the entries of a gate layer of a file (`Cert.layerOf (toBlock us)`), slot by slot.  For units with distinct slots,
the gate row of slot j is the gate row of its unit (its rest on the columns where the veto is 0, 2^k times the veto elsewhere), its up
row is the unit's up row, and the down entry of channel c and slot j is the unit's down entry at c; a slot without a unit has zero
rows.  With the compiler's checks (`SUnit.ok`: every entry a bf16 number) the entries are worth exactly the rational entries.
-/
import VC.BlockVals

open B16 NetSem NetSem2

namespace VC

/-- the row spec of slot j among the row specs of units with distinct slots -/
theorem find_map_slot (us : List (ℕ × SUnit)) (f : ℕ × SUnit → Cert.RowSpec) (hf : ∀ ju, (f ju).i = ju.1) (j : ℕ) :
    (us.map f).find? (fun r => r.i == j) = (us.find? (fun ju => ju.1 == j)).map f := by
  rw [List.find?_map]
  have e : ((fun r : Cert.RowSpec => r.i == j) ∘ f) = (fun ju => ju.1 == j) := by
    funext ju
    simp [Function.comp, hf]
  rw [e]

theorem find_slot (j : ℕ) (u : SUnit) : ∀ (us : List (ℕ × SUnit)), (us.map (·.1)).Nodup → (j, u) ∈ us →
    us.find? (fun ju => ju.1 == j) = some (j, u)
  | [], _, hm => by simp at hm
  | ju :: us, hnd, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with h | h
    · subst h
      simp
    · have hne : ju.1 ≠ j := by
        intro e
        apply hnd.1
        rw [List.mem_map]
        exact ⟨(j, u), h, e.symm⟩
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact find_slot j u us hnd.2 h

theorem find_slot_none (j : ℕ) (us : List (ℕ × SUnit)) (h : ∀ u, (j, u) ∉ us) :
    us.find? (fun ju => ju.1 == j) = none := by
  rw [List.find?_eq_none]
  intro ju hju hb
  have e : ju.1 = j := by simpa using hb
  apply h ju.2
  have : ju = (j, ju.2) := by rw [← e]
  rw [← this]
  exact hju

/-- the gate entry of the unit in slot j: its rest where the veto is 0, 2^k times the veto elsewhere -/
theorem gate_entryBits (us : List (ℕ × SUnit)) (hnd : (us.map (·.1)).Nodup) (vq j : ℕ) (u : SUnit) (hm : (j, u) ∈ us)
    (c : ℕ) : Cert.entryBits (toBlock us).g vq j c =
      if Cert.fld vq c % 32768 = 0 then Cert.restAt (rowOf u.gate) c else Cert.encode (Cert.vInt vq c) (u.vexp : ℤ) := by
  unfold Cert.entryBits
  have hg : (toBlock us).g = us.map fun ju => ⟨ju.1, some (ju.2.vexp : ℤ), rowOf ju.2.gate⟩ := rfl
  rw [hg, find_map_slot us _ (fun _ => rfl) j, find_slot j u us hnd hm]
  rfl

/-- the up entry of the unit in slot j -/
theorem up_entryBits (us : List (ℕ × SUnit)) (hnd : (us.map (·.1)).Nodup) (vq j : ℕ) (u : SUnit) (hm : (j, u) ∈ us)
    (c : ℕ) : Cert.entryBits (toBlock us).u vq j c = Cert.restAt (rowOf u.up) c := by
  unfold Cert.entryBits
  have hu : (toBlock us).u = us.map fun ju => ⟨ju.1, none, rowOf ju.2.up⟩ := rfl
  rw [hu, find_map_slot us _ (fun _ => rfl) j, find_slot j u us hnd hm]
  rfl

/-- the lookup of a checked row gives a checked value (an entry of the row, or 0) -/
theorem qOk_lookup (l : List (ℕ × ℚ)) (hok : ∀ e ∈ l, qOk e.2 = true) (c : ℕ) : qOk ((l.lookup c).getD 0) = true := by
  cases h : l.lookup c with
  | none => rfl
  | some x => exact hok (c, x) (lookup_mem_nat l c x h)

theorem SUnit.ok_gate {u : SUnit} (h : u.ok = true) : ∀ e ∈ u.gate, qOk e.2 = true := by
  unfold SUnit.ok at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1

theorem SUnit.ok_up {u : SUnit} (h : u.ok = true) : ∀ e ∈ u.up, qOk e.2 = true := by
  unfold SUnit.ok at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.2

theorem SUnit.ok_down {u : SUnit} (h : u.ok = true) : ∀ e ∈ u.down, qOk e.2 = true := by
  unfold SUnit.ok at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

/-- **the gate entry of slot j** at a column where the veto is 0: exactly the unit's gate entry there -/
theorem layer_gate_val (us : List (ℕ × SUnit)) (hnd : (us.map (·.1)).Nodup) (vq : ℕ) {d H G m F : ℕ}
    (j : Fin F) (c : Fin d) (u : SUnit) (hm : (j.val, u) ∈ us) (hok : u.ok = true) (hkeys : (u.gate.map (·.1)).Nodup)
    (hv : Cert.fld vq c.val % 32768 = 0) :
    ((Cert.layerOf (toBlock us) vq d H G m F).g j c).fin ∧
      ((Cert.layerOf (toBlock us) vq d H G m F).g j c).val = (((u.gate.lookup c.val).getD 0 : ℚ) : ℝ) := by
  show (Cert.bv (Cert.entryBits (toBlock us).g vq j.val c.val)).fin ∧
    (Cert.bv (Cert.entryBits (toBlock us).g vq j.val c.val)).val = _
  rw [gate_entryBits us hnd vq j.val u hm c.val, if_pos hv, restAt_rowOf u.gate hkeys c.val]
  exact qBits_val _ (qOk_lookup u.gate (SUnit.ok_gate hok) c.val)

/-- **the up entry of slot j**: exactly the unit's up entry -/
theorem layer_up_val (us : List (ℕ × SUnit)) (hnd : (us.map (·.1)).Nodup) (vq : ℕ) {d H G m F : ℕ}
    (j : Fin F) (c : Fin d) (u : SUnit) (hm : (j.val, u) ∈ us) (hok : u.ok = true) (hkeys : (u.up.map (·.1)).Nodup) :
    ((Cert.layerOf (toBlock us) vq d H G m F).u j c).fin ∧
      ((Cert.layerOf (toBlock us) vq d H G m F).u j c).val = (((u.up.lookup c.val).getD 0 : ℚ) : ℝ) := by
  show (Cert.bv (Cert.entryBits (toBlock us).u vq j.val c.val)).fin ∧
    (Cert.bv (Cert.entryBits (toBlock us).u vq j.val c.val)).val = _
  rw [up_entryBits us hnd vq j.val u hm c.val, restAt_rowOf u.up hkeys c.val]
  exact qBits_val _ (qOk_lookup u.up (SUnit.ok_up hok) c.val)

/-- a slot without a unit has zero gate and up rows -/
theorem gate_entryBits_none (us : List (ℕ × SUnit)) (vq j : ℕ) (h : ∀ u, (j, u) ∉ us) (c : ℕ) :
    Cert.entryBits (toBlock us).g vq j c = 0 ∧ Cert.entryBits (toBlock us).u vq j c = 0 := by
  unfold Cert.entryBits
  have hg : (toBlock us).g = us.map fun ju => ⟨ju.1, some (ju.2.vexp : ℤ), rowOf ju.2.gate⟩ := rfl
  have hu : (toBlock us).u = us.map fun ju => ⟨ju.1, none, rowOf ju.2.up⟩ := rfl
  rw [hg, hu, find_map_slot us _ (fun _ => rfl) j, find_map_slot us _ (fun _ => rfl) j, find_slot_none j us h]
  exact ⟨rfl, rfl⟩

end VC
