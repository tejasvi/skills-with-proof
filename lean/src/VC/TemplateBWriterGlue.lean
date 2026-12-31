/-
VC.TemplateBWriterGlue: the writer at the mark in bf16, over the slots of the writer layer.  From the products of the down entries
and the hidden values at the mark, one per slot (the whole-number contribution of the called program's writer unit in that slot, 0 in
every other slot: what the gate bridge M1/M2/M8 gives), to the exact MLP output u_c 2^eZ at the mark (0 without an answer)
(`writer_mlp_mark`).  Rests on VC.Writer (`writer_sum`, the whole-number writer) and VC.TemplateBWriterB16 (W1 `writer_size`, W2
`writer_down_exact`, `rep_of_sigbits`).
-/
import VC.Writer
import VC.TemplateBWriterB16

open NetSem NetSem2 B16

namespace VC.TB

open VC

theorem lookup_none_of_not_mem {β : Type} (j : ℕ) : ∀ (l : List (ℕ × β)), j ∉ l.map (·.1) → l.lookup j = none
  | [], _ => rfl
  | (k, b) :: rest, h => by
    have h' := h
    rw [List.map_cons, List.mem_cons, not_or] at h'
    have hb : (j == k) = false := beq_false_of_ne h'.1
    simp only [List.lookup, hb]
    exact lookup_none_of_not_mem j rest h'.2

theorem mem_of_lookup_some {β : Type} (j : ℕ) (b : β) : ∀ (l : List (ℕ × β)), l.lookup j = some b → (j, b) ∈ l
  | [], h => by simp [List.lookup] at h
  | (k, b') :: rest, h => by
    by_cases hjk : j = k
    · subst hjk
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons.mpr (Or.inl rfl)
    · have hb : (j == k) = false := beq_false_of_ne hjk
      simp only [List.lookup, hb] at h
      exact List.mem_cons.mpr (Or.inr (mem_of_lookup_some j b rest h))

/-- **a sum over the slots** 0 .. F - 1 of what the units in them give (0 in an empty slot) is the sum over the units -/
theorem slot_sum {β : Type} [AddCommMonoid β] (F : ℕ) (f : SUnit → β) : ∀ (us : List (ℕ × SUnit)), (us.map (·.1)).Nodup →
    (∀ e ∈ us, e.1 < F) → ∑ k : Fin F, ((us.lookup k.val).map f).getD 0 = (us.map fun e => f e.2).sum
  | [], _, _ => by simp
  | (j, w) :: rest, hnd, hlt => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := slot_sum F f rest hnd.2 (fun e he => hlt e (List.mem_cons.mpr (Or.inr he)))
    have hj : j < F := hlt (j, w) (List.mem_cons.mpr (Or.inl rfl))
    have hsplit : ∀ k : Fin F, ((((j, w) :: rest).lookup k.val).map f).getD 0 =
        (if k = ⟨j, hj⟩ then f w else 0) + ((rest.lookup k.val).map f).getD 0 := by
      intro k
      by_cases hk : k = ⟨j, hj⟩
      · have hkv : k.val = j := by rw [hk]
        have hnone : rest.lookup k.val = none := by
          rw [hkv]
          exact lookup_none_of_not_mem j rest hnd.1
        rw [if_pos hk, hnone, hkv]
        simp [List.lookup]
      · have hkv : k.val ≠ j := fun h => hk (Fin.ext h)
        have hb : (k.val == j) = false := beq_false_of_ne hkv
        rw [if_neg hk, zero_add]
        simp only [List.lookup, hb]
    rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib, ih, Finset.sum_ite_eq']
    simp

/-- the answer vectors the writer accepts: whole numbers of at most 8 significant bits and at most 2^15 -/
theorem writer_vec_ok (C : Ctx) (lib : AnsLib) (z : Lin) (labels : List (Option String)) (us : List SUnit)
    (hrun : writerUnits C lib z labels = .ok us) (sv : ℕ) (hsv : sv < labels.length) (L : String)
    (hL : labels.getD sv none = some L) (u : List ℤ) (hu : lib.vec L = some u) :
    ∀ x ∈ u, sigbits x ≤ 8 ∧ x.natAbs ≤ 2 ^ 15 := by
  unfold writerUnits at hrun
  obtain ⟨vecs, hvecs, _⟩ := bind_ok hrun
  have h1 := forall2_getD none [] (mapM_ok _ _ _ hvecs) sv hsv
  rw [hL] at h1
  simp only [hu] at h1
  split_ifs at h1 with hbad
  all_goals (try (cases h1; done))
  intro x hx
  by_contra hcon
  apply hbad
  rw [List.any_eq_true]
  refine ⟨x, hx, ?_⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  by_cases h8 : sigbits x ≤ 8
  · right
    have : ¬ x.natAbs ≤ 2 ^ 15 := fun h15 => hcon ⟨h8, h15⟩
    omega
  · left
    omega

theorem pow2_cast (e : ℤ) : ((pow2 e : ℚ) : ℝ) = (2:ℝ) ^ e := by
  rw [pow2_eq_zpowW]
  push_cast
  rfl

/-- **the writer at the mark in bf16**: when the down entry times the hidden value of every slot of the writer layer is the
whole-number contribution of the called program's writer unit in that slot (0 in every other slot), the MLP output at the mark is
exactly u_c 2^eZ for a label with answer vector u, and exactly 0 without a label -/
theorem writer_mlp_mark {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {d H G m F T : ℕ} {Ly : Layer d H G m F}
    (hsd : Sh2 Ws (Fin d) (Fin F)) (y : Fin T → Fin d → B16) (p : Fin T)
    (C : Ctx) (lib : AnsLib) (z : Lin) (labels : List (Option String)) (wsP : List (ℕ × SUnit))
    (hrun : writerUnits C lib z labels = .ok (wsP.map (·.2))) (hnd : (wsP.map (·.1)).Nodup) (hlt : ∀ e ∈ wsP, e.1 < F)
    (val : ℕ → ℤ) (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) (hz : FormOK C z)
    (sv : ℕ) (hzv : z.eval val = sv) (hzh : (sv : ℤ) ≤ z.hi.getD ((labels.length : ℤ) - 1)) (hsv : sv < labels.length)
    (heZ1 : -126 ≤ lib.eZ) (heZ2 : lib.eZ ≤ 90)
    (c : Fin d) (hc : c.val < C.d)
    (hdf : ∀ k, (Ly.dn c k).fin) (hhf : ∀ k, (K.hidden Ly (K.norm Ly.n2 y) p k).fin)
    (hprod : ∀ k : Fin F, (Ly.dn c k).val * (K.hidden Ly (K.norm Ly.n2 y) p k).val =
      ((wsP.lookup k.val).map fun w => ((SUnit.contrib C.sig C.anchor w val c.val : ℚ) : ℝ)).getD 0)
    (hnrm : ∀ k : Fin F, (Ly.dn c k).val * (K.hidden Ly (K.norm Ly.n2 y) p k).val = 0 ∨
      (Nrm (Ly.dn c k) ∧ Nrm (K.hidden Ly (K.norm Ly.n2 y) p k))) :
    (∀ L u, labels.getD sv none = some L → lib.vec L = some u →
      (K.mlpPart Ly y p c).fin ∧ (K.mlpPart Ly y p c).val = ((u.getD c.val 0 : ℤ) : ℝ) * (2:ℝ) ^ lib.eZ) ∧
    (labels.getD sv none = none → (K.mlpPart Ly y p c).fin ∧ (K.mlpPart Ly y p c).val = 0) := by
  classical
  have hp := pow2_pos lib.eZ
  -- (W1) whole multiples and their sizes
  obtain ⟨hmult, hsize⟩ := writer_size C lib z labels _ hrun val hna hca hnexp hname hconst hz sv hzv hzh c.val hc
  let zf : SUnit → ℤ := fun w =>
    if h : ∃ kk : ℤ, SUnit.contrib C.sig C.anchor w val c.val = (kk : ℚ) * pow2 lib.eZ then h.choose else 0
  have hzfs : ∀ e ∈ wsP, SUnit.contrib C.sig C.anchor e.2 val c.val = (zf e.2 : ℚ) * pow2 lib.eZ := by
    intro e he
    have h := hmult e.2 (List.mem_map.mpr ⟨e, he, rfl⟩)
    simp only [zf, dif_pos h]
    exact h.choose_spec
  let zk : Fin F → ℤ := fun k => ((wsP.lookup k.val).map zf).getD 0
  -- the product of every slot is zk 2^eZ
  have hzk : ∀ k : Fin F, (Ly.dn c k).val * (K.hidden Ly (K.norm Ly.n2 y) p k).val = (zk k : ℝ) * (2:ℝ) ^ lib.eZ := by
    intro k
    rw [hprod k]
    show _ = ((((wsP.lookup k.val).map zf).getD 0 : ℤ) : ℝ) * (2:ℝ) ^ lib.eZ
    cases hl : wsP.lookup k.val with
    | none => simp
    | some w =>
      have hw := mem_of_lookup_some k.val w wsP hl
      simp only [Option.map_some, Option.getD_some]
      rw [hzfs (k.val, w) hw]
      push_cast
      rw [pow2_cast]
  -- the sizes
  have hsz : ∑ k, |zk k| ≤ 2 ^ 24 := by
    have e1 : ∑ k : Fin F, |zk k| = ∑ k : Fin F, ((wsP.lookup k.val).map (fun w => |zf w|)).getD 0 := by
      apply Finset.sum_congr rfl
      intro k _
      show |((wsP.lookup k.val).map zf).getD 0| = _
      cases wsP.lookup k.val with
      | none => simp
      | some w => simp
    rw [e1, slot_sum F (fun w => |zf w|) wsP hnd hlt]
    have e2 : ((wsP.map (·.2)).map fun w => |SUnit.contrib C.sig C.anchor w val c.val|).sum =
        (((wsP.map fun e => |zf e.2|).sum : ℤ) : ℚ) * pow2 lib.eZ := by
      rw [List.map_map, cast_list_sum, List.map_map, ← List.sum_map_mul_right]
      apply congrArg List.sum
      apply List.map_congr_left
      intro e he
      simp only [Function.comp]
      rw [hzfs e he, abs_mul, abs_of_pos hp]
      push_cast
      rfl
    have h3 := hsize
    rw [e2] at h3
    have h4 : (((wsP.map fun e => |zf e.2|).sum : ℤ) : ℚ) ≤ 2 ^ 24 := le_of_mul_le_mul_right h3 hp
    exact_mod_cast h4
  -- the sum of the zk
  have hsumk : ∀ U : ℤ, ((wsP.map (·.2)).map fun w => SUnit.contrib C.sig C.anchor w val c.val).sum =
      (U : ℚ) * pow2 lib.eZ → ∑ k, zk k = U := by
    intro U hU
    have e1 : ∑ k : Fin F, zk k = (wsP.map fun e => zf e.2).sum := slot_sum F zf wsP hnd hlt
    rw [e1]
    have e2 : ((wsP.map (·.2)).map fun w => SUnit.contrib C.sig C.anchor w val c.val).sum =
        (((wsP.map fun e => zf e.2).sum : ℤ) : ℚ) * pow2 lib.eZ := by
      rw [List.map_map, cast_list_sum, List.map_map, ← List.sum_map_mul_right]
      apply congrArg List.sum
      apply List.map_congr_left
      intro e he
      simp only [Function.comp]
      rw [hzfs e he]
    rw [e2] at hU
    have h5 := mul_right_cancel₀ hp.ne' hU
    exact_mod_cast h5
  -- the products that are not 0 have normal factors
  have hnrm' : ∀ k : Fin F, zk k = 0 ∨ (Nrm (Ly.dn c k) ∧ Nrm (K.hidden Ly (K.norm Ly.n2 y) p k)) := by
    intro k
    rcases hnrm k with h | h
    · left
      have hpos : (0:ℝ) < (2:ℝ) ^ lib.eZ := by positivity
      rw [hzk k] at h
      have : (zk k : ℝ) = 0 := by
        rcases mul_eq_zero.mp h with h' | h'
        · exact h'
        · exact absurd h' hpos.ne'
      exact_mod_cast this
    · right
      exact h
  -- the whole-number writer
  obtain ⟨hlab, hnone⟩ := writer_sum C lib z labels _ hrun val hna hca hnexp hname hconst hz sv hzv hzh hsv c.val hc
  refine ⟨fun L u hL hu => ?_, fun hL => ?_⟩
  · have hS := hsumk (u.getD c.val 0) (hlab L u hL hu)
    have hok := writer_vec_ok C lib z labels _ hrun sv hsv L hL u hu
    obtain ⟨b, hb, hbv⟩ : ∃ b : B16, b.fin ∧ b.val = ((u.getD c.val 0 : ℤ) : ℝ) * (2:ℝ) ^ lib.eZ := by
      rcases getD_default_or_mem u c.val 0 with h0 | hmem
      · rw [h0]
        obtain ⟨b, hb1, hb2⟩ := exists_val 0 lib.eZ (by norm_num) (by omega) (by omega)
        exact ⟨b, hb1, by simp [hb2]⟩
      · obtain ⟨h8, h15⟩ := hok _ hmem
        exact rep_of_sigbits _ h8 h15 lib.eZ (by omega) (by omega)
    have hW := writer_down_exact hK hsd y p c hdf hhf lib.eZ heZ1 heZ2 zk hzk hnrm' hsz b hb (by rw [hS]; exact hbv)
    rw [hS] at hW
    exact hW
  · have hS := hsumk 0 (by rw [hnone hL]; simp)
    obtain ⟨b, hb1, hb2⟩ := exists_val 0 lib.eZ (by norm_num) (by omega) (by omega)
    have hW := writer_down_exact hK hsd y p c hdf hhf lib.eZ heZ1 heZ2 zk hzk hnrm' hsz b hb1
      (by simp [hS, hb2])
    rw [hS] at hW
    refine ⟨hW.1, ?_⟩
    rw [hW.2]
    simp

end VC.TB
