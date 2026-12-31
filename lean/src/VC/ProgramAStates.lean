/-
VC.ProgramAStates: the integer states of a Template A program at a mark where it is called, stage after stage: the columns off the
pool keep the reading's values, the pool columns hold states (0 <= v < S, 0 outside the program's columns), every value is at most
255 in size, and the squares add up to at most the reading's codes plus |used| (S - 1)^2 (`programA_states`, `sum_sq_state`), which
the compiler's bound (the added check sqA) keeps at most 2^19.
-/
import VC.ProgramABridge

open B16 NetSem NetSem2

namespace VC

/-- the squares of a state whose pool columns hold states of the program's columns -/
theorem sum_sq_state {d : ℕ} (pool used : List ℕ) (val w : ℕ → ℤ) (S : ℕ) (B : ℤ)
    (hoff : ∀ c, c ∉ pool → w c = val c) (hpool : ∀ c ∈ pool, 0 ≤ w c ∧ w c < S)
    (hunused : ∀ c ∈ pool, c ∉ used → w c = 0)
    (hval : ∑ c : Fin d, (if c.val ∈ pool then 0 else (val c.val) ^ 2) ≤ B) :
    ∑ c : Fin d, (w c.val) ^ 2 ≤ B + used.length * ((S : ℤ) - 1) ^ 2 := by
  have hpt : ∀ c : Fin d, (w c.val) ^ 2 ≤ (if c.val ∈ pool then 0 else (val c.val) ^ 2) +
      (if c.val ∈ used then ((S : ℤ) - 1) ^ 2 else 0) := by
    intro c
    by_cases hp : c.val ∈ pool
    · rw [if_pos hp, zero_add]
      by_cases hu : c.val ∈ used
      · rw [if_pos hu]
        obtain ⟨h1, h2⟩ := hpool c.val hp
        nlinarith
      · rw [if_neg hu, hunused c.val hp hu]
        norm_num
    · rw [if_neg hp, hoff c.val hp]
      have : (0 : ℤ) ≤ if c.val ∈ used then ((S : ℤ) - 1) ^ 2 else 0 := by
        split_ifs
        · positivity
        · exact le_refl 0
      linarith
  have h1 := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hpt c)
  rw [Finset.sum_add_distrib] at h1
  have h2 : ∑ c : Fin d, (if c.val ∈ used then ((S : ℤ) - 1) ^ 2 else 0) ≤ used.length * ((S : ℤ) - 1) ^ 2 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hc : (Finset.univ.filter fun c : Fin d => c.val ∈ used).card ≤ used.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun c : Fin d => c.val)
      · intro c hc
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hc
        simpa using hc
      · intro a _ b _ hab
        exact Fin.ext hab
    have hc2 := List.toFinset_card_le used
    exact_mod_cast hc.trans hc2
  linarith

/-- **the states of a Template A program at a mark where it is called** -/
theorem programA_states (M : HostC) (Rd : Reading) (lib : AnsLib) (pool : List ℕ) (P : ProgA)
    (stages : List (List SUnit)) (s : BState) (hb : buildProgramA M Rd lib pool P = .ok (stages, s))
    (nameCol : ℕ) (hnc : (Rd.code 1).cols.lookup P.name = some nameCol)
    (hna : nameCol ≠ Rd.anchor) (hca : Rd.constCol ≠ Rd.anchor) (hnexp : (Rd.code 1).exp = CODE_EXP)
    (hpnd : pool.Nodup) (hpa : Rd.anchor ∉ pool) (hpn : nameCol ∉ pool) (hpc : Rd.constCol ∉ pool)
    (hcodes : ∀ q, 1 ≤ q → q ≤ P.W → (Rd.code (q + 1)).exp = CODE_EXP ∧ ((Rd.code (q + 1)).cols.map (·.2)).Nodup ∧
      ∀ e ∈ (Rd.code (q + 1)).cols, e.2 ≠ Rd.anchor ∧ e.2 ∉ pool)
    (hW : 1 ≤ P.W) (hS : P.start < P.S) (hS16 : P.S ≤ 16)
    (hwf : ∀ q, 1 ≤ q → q ≤ P.W → (P.cls q).Nodup ∧ ∀ st < P.S, ∀ nm ∈ P.cls q,
      (((P.delta.getD (q - 1) []).getD st []).lookup nm).isSome ∧ P.step q st nm < P.S)
    (cls : ℕ → String) (hcls : ∀ q, 1 ≤ q → q ≤ P.W → cls q ∈ P.cls q) (val : ℕ → ℤ)
    (hval : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, ∀ col, (Rd.code (q + 1)).cols.lookup nm = some col →
      val col = if nm = cls q then 1 else 0)
    (hpool : ∀ c ∈ pool, val c = 0) (hname : val nameCol = 1) (hconst : val Rd.constCol = 1)
    (hv01 : ∀ c, |val c| ≤ 1) :
    ∀ k, k + 1 ≤ stages.length →
      (∀ c, c ∉ pool → stateAfter Rd.sig Rd.anchor stages val k c = val c) ∧
      (∀ c ∈ pool, 0 ≤ stateAfter Rd.sig Rd.anchor stages val k c ∧ stateAfter Rd.sig Rd.anchor stages val k c < P.S) ∧
      (∀ c ∈ pool, c ∉ s.used → stateAfter Rd.sig Rd.anchor stages val k c = 0) ∧
      (∀ c, |stateAfter Rd.sig Rd.anchor stages val k c| ≤ 255) := by
  have hst := programA_stages M Rd lib pool P stages s hb nameCol hnc hna hca hnexp hpnd hpa hpn hpc hcodes hW hS hS16 hwf
    cls hcls val hval hpool hname hconst
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun c _ => rfl, fun c hc => ?_, fun c hc _ => hpool c hc, fun c => (hv01 c).trans (by norm_num)⟩
    show 0 ≤ val c ∧ val c < P.S
    rw [hpool c hc]
    omega
  | succ k ih =>
    intro hk
    obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
    have h6 := (hst k (by omega)).2.2.2.2.2
    refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc hcu => ?_, fun c => ?_⟩
    · by_cases hne : stateAfter Rd.sig Rd.anchor stages val (k + 1) c = stateAfter Rd.sig Rd.anchor stages val k c
      · rw [hne, i1 c hc]
      · exact absurd (h6 c hne).1 hc
    · by_cases hne : stateAfter Rd.sig Rd.anchor stages val (k + 1) c = stateAfter Rd.sig Rd.anchor stages val k c
      · rw [hne]
        exact i2 c hc
      · exact ⟨(h6 c hne).2.2.1, (h6 c hne).2.2.2⟩
    · by_cases hne : stateAfter Rd.sig Rd.anchor stages val (k + 1) c = stateAfter Rd.sig Rd.anchor stages val k c
      · rw [hne]
        exact i3 c hc hcu
      · exact absurd (h6 c hne).2.1 hcu
    · by_cases hne : stateAfter Rd.sig Rd.anchor stages val (k + 1) c = stateAfter Rd.sig Rd.anchor stages val k c
      · rw [hne]
        exact i4 c
      · obtain ⟨-, -, g1, g2⟩ := h6 c hne
        rw [abs_le]
        constructor <;> omega

end VC
