/-
VC.BlockVals: what the entries of a gate layer are worth.  The block data of a gate layer (`toBlock`) stores every rational entry of a
unit as bf16 bits (`qBits`, through Cert.encode); for an entry that the compiler checked (`qOk`) the bits are worth exactly the
rational number (`qBits_val`), and a sparse row (`rowOf`) of a list with distinct columns lists at column c exactly the bits of the
entry at c (`restAt_rowOf`).
-/
import VC.GateAttn

open B16 NetSem NetSem2

namespace VC

/-- the bits of a checked rational entry are worth exactly the entry -/
theorem qBits_val (x : ℚ) (h : qOk x = true) : (Cert.bv (qBits x)).fin ∧ (Cert.bv (qBits x)).val = (x : ℝ) := by
  by_cases hx : x = 0
  · subst hx
    have e : qBits 0 = 0 := by simp [qBits]
    rw [e, Cert.bv_zero]
    exact ⟨zero16_fin, by rw [val_zero16]; simp⟩
  · have h' : x.den = 2 ^ Nat.log2 x.den ∧ Cert.encOk x.num (-(Nat.log2 x.den : ℤ)) = true := by
      unfold qOk at h
      simp only [Bool.or_eq_true, beq_iff_eq, hx, false_or, Bool.and_eq_true] at h
      exact ⟨h.1, h.2⟩
    have hq : qBits x = Cert.encode x.num (-(Nat.log2 x.den : ℤ)) := by simp [qBits, hx]
    rw [hq]
    obtain ⟨hf, hv⟩ := Cert.encode_val x.num _ h'.2
    have e : Cert.bv (Cert.encode x.num (-(Nat.log2 x.den : ℤ))) = Cert.encB x.num (-(Nat.log2 x.den : ℤ)) := rfl
    rw [e]
    refine ⟨hf, ?_⟩
    rw [hv, zpow_neg, zpow_natCast, Rat.cast_def, div_eq_mul_inv]
    congr 2
    have hd : ((x.den : ℕ) : ℝ) = ((2 ^ Nat.log2 x.den : ℕ) : ℝ) := by rw [← h'.1]
    rw [hd]
    push_cast
    ring

theorem lookup_mem_nat {β : Type} : ∀ (l : List (ℕ × β)) (k : ℕ) (b : β), l.lookup k = some b → (k, b) ∈ l
  | [], k, b, h => by simp [List.lookup] at h
  | (k', b') :: l, k, b, h => by
    unfold List.lookup at h
    split at h
    · rename_i hk
      cases h
      have hkk : k = k' := by simpa using hk
      subst hkk
      simp
    · exact List.mem_cons_of_mem _ (lookup_mem_nat l k b h)

theorem lookup_none_nat {β : Type} : ∀ (l : List (ℕ × β)) (k : ℕ), l.lookup k = none → ∀ b, (k, b) ∉ l
  | [], k, _, b, hb => by simp at hb
  | (k', b') :: l, k, h, b, hb => by
    unfold List.lookup at h
    split at h
    · cases h
    · rename_i hk
      rcases List.mem_cons.mp hb with e | hb'
      · have : k = k' := by simp at e; exact e.1
        subst this
        simp at hk
      · exact lookup_none_nat l k h b hb'

/-- the bits listed at column c in a list of entries with distinct columns: those of the entry at c -/
theorem restAt_map_of_mem : ∀ (L : List (ℕ × ℚ)), (L.map (·.1)).Nodup → ∀ (c : ℕ) (x : ℚ), (c, x) ∈ L →
    Cert.restAt (L.map fun e => (e.1, qBits e.2)) c = qBits x
  | [], _, c, x, hm => by simp at hm
  | e :: L, hnd, c, x, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons]
    unfold Cert.restAt
    rcases List.mem_cons.mp hm with he | hm'
    · subst he
      simp
    · have hne : e.1 ≠ c := by
        intro h
        apply hnd.1
        rw [List.mem_map]
        exact ⟨(c, x), hm', by simp [h]⟩
      rw [if_neg hne]
      exact restAt_map_of_mem L hnd.2 c x hm'

theorem restAt_map_of_not_mem : ∀ (L : List (ℕ × ℚ)) (c : ℕ), (∀ x, (c, x) ∉ L) →
    Cert.restAt (L.map fun e => (e.1, qBits e.2)) c = 0
  | [], c, _ => rfl
  | e :: L, c, hm => by
    rw [List.map_cons]
    unfold Cert.restAt
    have hne : e.1 ≠ c := by
      intro h
      apply hm e.2
      rw [← h]
      exact List.mem_cons_self
    rw [if_neg hne]
    exact restAt_map_of_not_mem L c (fun x hx => hm x (List.mem_cons_of_mem _ hx))

theorem mem_insCol (e : ℕ × ℚ) : ∀ (l : List (ℕ × ℚ)) (f : ℕ × ℚ), f ∈ insCol e l ↔ f = e ∨ f ∈ l
  | [], f => by simp [insCol]
  | g :: l, f => by
    unfold insCol
    split_ifs
    · simp
    · rw [List.mem_cons, mem_insCol e l f, List.mem_cons]
      tauto

theorem insCol_keys_perm (e : ℕ × ℚ) : ∀ (l : List (ℕ × ℚ)), ((insCol e l).map (·.1)).Perm (e.1 :: l.map (·.1))
  | [] => by simp [insCol]
  | g :: l => by
    unfold insCol
    split_ifs
    · simp
    · rw [List.map_cons, List.map_cons]
      exact ((insCol_keys_perm e l).cons g.1).trans (List.Perm.swap _ _ _)

/-- the entries of a row sorted by `insCol`: the same entries, the same columns up to order -/
theorem foldl_insCol (l : List (ℕ × ℚ)) : ∀ (acc : List (ℕ × ℚ)),
    (∀ f, f ∈ l.foldl (fun a e => insCol e a) acc ↔ f ∈ acc ∨ f ∈ l) ∧
    ((l.foldl (fun a e => insCol e a) acc).map (·.1)).Perm (acc.map (·.1) ++ l.map (·.1)) := by
  induction l with
  | nil => intro acc; simp
  | cons e l ih =>
    intro acc
    obtain ⟨h1, h2⟩ := ih (insCol e acc)
    refine ⟨fun f => ?_, ?_⟩
    · rw [List.foldl_cons, h1, mem_insCol, List.mem_cons]
      tauto
    · rw [List.foldl_cons]
      refine h2.trans ?_
      rw [List.map_cons]
      have hp := insCol_keys_perm e acc
      exact (hp.append_right (l.map (·.1))).trans List.perm_middle.symm

/-- **a sparse row lists at column c the bits of the entry at c** (of a list with distinct columns; 0 when there is none or it is 0) -/
theorem restAt_rowOf (l : List (ℕ × ℚ)) (hnd : (l.map (·.1)).Nodup) (c : ℕ) :
    Cert.restAt (rowOf l) c = qBits ((l.lookup c).getD 0) := by
  set L := (l.filter fun e => e.2 ≠ 0).foldl (fun a e => insCol e a) [] with hL
  obtain ⟨hmem, hperm⟩ := foldl_insCol (l.filter fun e => e.2 ≠ 0) []
  rw [← hL] at hmem hperm
  have hndL : (L.map (·.1)).Nodup := by
    refine (hperm.nodup_iff).mpr ?_
    simp only [List.map_nil, List.nil_append]
    exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hnd
  have hrow : rowOf l = L.map fun e => (e.1, qBits e.2) := rfl
  rw [hrow]
  have e0 : qBits 0 = 0 := by simp [qBits]
  -- the entries of L are the nonzero entries of l
  have hL' : ∀ y, (c, y) ∈ L ↔ (c, y) ∈ l ∧ y ≠ 0 := by
    intro y
    rw [hmem]
    simp [List.mem_filter]
  cases hlk : l.lookup c with
  | none =>
    rw [Option.getD_none, e0]
    apply restAt_map_of_not_mem
    intro y hy
    exact lookup_none_nat l c hlk y ((hL' y).mp hy).1
  | some x =>
    rw [Option.getD_some]
    have hx : (c, x) ∈ l := lookup_mem_nat l c x hlk
    by_cases hx0 : x = 0
    · rw [hx0, e0]
      apply restAt_map_of_not_mem
      intro y hy
      obtain ⟨hy1, hy2⟩ := (hL' y).mp hy
      have : y = x := by
        have := List.inj_on_of_nodup_map hnd hy1 hx rfl
        simpa using this
      exact hy2 (this.trans hx0)
    · exact restAt_map_of_mem L hndL c x ((hL' x).mpr ⟨hx, hx0⟩)

end VC
