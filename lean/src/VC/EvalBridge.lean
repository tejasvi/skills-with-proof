/-
VC.EvalBridge: the facts of the bf16 bridge for the units of one evaluation (gates.py `evaluate`), part 1: the ranges of the forms
(`TB.Sound`, kept by `scaled`), the values a sound form can take (`values_mem`), the product check of the compiler
(`checkProducts_mem`, `sigbits_rep`: a product of at most 8 significant bits is mm 2^t with |mm| <= 256) and the sizes of the parts of
`split8` (they add up to |n| in size).
-/
import VC.LayerMark
import VC.TemplateBLin
import VC.TemplateB

open B16 NetSem NetSem2

namespace VC

theorem mem_rangeZ {lo hi x : ℤ} (h1 : lo ≤ x) (h2 : x ≤ hi) : x ∈ rangeZ lo hi := (TB.mem_rangeZ lo hi x).mpr ⟨h1, h2⟩

/-- `scaled` keeps the ranges of a form right -/
theorem scaled_sound (L : Lin) (a : ℤ) (val : ℕ → ℤ) (sL : TB.Sound L val) : TB.Sound (L.scaled a) val := by
  obtain ⟨hv, hlo, hhi, hlos, hhis⟩ := sL
  have hev : L.const * a + evalTerms (L.terms.map fun e => (e.1, e.2.1 * a, e.2.2)) val = a * L.eval val := by
    rw [evalTerms_mul, TB.eval_eq]
    ring
  obtain ⟨lo, hlo'⟩ := Option.isSome_iff_exists.mp hlos
  obtain ⟨hi, hhi'⟩ := Option.isSome_iff_exists.mp hhis
  have hl := hlo lo hlo'
  have hh := hhi hi hhi'
  unfold Lin.scaled
  cases hvs : L.vals with
  | some vs =>
    apply TB.make_sound
    · intro l hl'
      cases hl'
      rw [hev]
      exact List.mem_map.mpr ⟨L.eval val, hv vs hvs, by ring⟩
    · intro h
      cases h
    · intro h
      cases h
  | none =>
    simp only [hlo', hhi']
    split_ifs with hsm
    · apply TB.make_sound
      · intro l hl'
        cases hl'
        rw [hev]
        exact List.mem_map.mpr ⟨L.eval val, mem_rangeZ hl hh, by ring⟩
      · intro h
        cases h
      · intro h
        cases h
    · apply TB.make_sound
      · intro l hl'
        cases hl'
      · intro _ _
        refine ⟨min (lo * a) (hi * a), rfl, ?_⟩
        rw [hev]
        rcases le_total 0 a with ha | ha
        · have : lo * a ≤ L.eval val * a := mul_le_mul_of_nonneg_right hl ha
          have e : a * L.eval val = L.eval val * a := by ring
          rw [e]
          exact (min_le_left _ _).trans this
        · have : hi * a ≤ L.eval val * a := mul_le_mul_of_nonpos_right hh ha
          have e : a * L.eval val = L.eval val * a := by ring
          rw [e]
          exact (min_le_right _ _).trans this
      · intro _ _
        refine ⟨max (lo * a) (hi * a), rfl, ?_⟩
        rw [hev]
        rcases le_total 0 a with ha | ha
        · have : L.eval val * a ≤ hi * a := mul_le_mul_of_nonneg_right hh ha
          have e : a * L.eval val = L.eval val * a := by ring
          rw [e]
          exact this.trans (le_max_right _ _)
        · have : L.eval val * a ≤ lo * a := mul_le_mul_of_nonpos_right hl ha
          have e : a * L.eval val = L.eval val * a := by ring
          rw [e]
          exact this.trans (le_max_left _ _)

/-- a sound form takes one of its values -/
theorem values_mem (L : Lin) (val : ℕ → ℤ) (sL : TB.Sound L val) : L.eval val ∈ L.values := by
  obtain ⟨hv, hlo, hhi, hlos, hhis⟩ := sL
  obtain ⟨lo, hlo'⟩ := Option.isSome_iff_exists.mp hlos
  obtain ⟨hi, hhi'⟩ := Option.isSome_iff_exists.mp hhis
  unfold Lin.values
  cases hvs : L.vals with
  | some vs => exact hv vs hvs
  | none =>
    simp only [hlo', hhi']
    exact mem_rangeZ (hlo lo hlo') (hhi hi hhi')

theorem oddPart_spec : ∀ (f n : ℕ), ∃ k ≤ f, n = oddPart f n * 2 ^ k
  | 0, n => ⟨0, le_refl 0, by simp [oddPart]⟩
  | f + 1, n => by
    unfold oddPart
    split_ifs with h
    · obtain ⟨k, hk, hn⟩ := oddPart_spec f (n / 2)
      refine ⟨k + 1, by omega, ?_⟩
      rw [pow_succ, ← mul_assoc, ← hn]
      omega
    · exact ⟨0, by omega, by simp⟩

/-- a whole number of at most 8 significant bits (and at most 2^20 in size) is mm 2^t with |mm| <= 256 -/
theorem sigbits_rep (m : ℤ) (hs : sigbits m ≤ 8) (hm : |m| ≤ 2 ^ 20) :
    ∃ (mm : ℤ) (t : ℕ), m = mm * 2 ^ t ∧ |mm| ≤ 256 ∧ t ≤ 100 := by
  by_cases h0 : m = 0
  · exact ⟨0, 0, by simp [h0], by simp, by norm_num⟩
  · have hna : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
    unfold sigbits at hs
    rw [if_neg hna] at hs
    obtain ⟨k, hk, hn⟩ := oddPart_spec (Nat.log2 m.natAbs + 1) m.natAbs
    have ho0 : oddPart (Nat.log2 m.natAbs + 1) m.natAbs ≠ 0 := by
      intro h
      rw [h, zero_mul] at hn
      exact hna hn
    have hlt : oddPart (Nat.log2 m.natAbs + 1) m.natAbs < 256 := by
      have h1 : Nat.log2 (oddPart (Nat.log2 m.natAbs + 1) m.natAbs) < 8 := by omega
      have h2 := (Nat.log2_lt ho0).mp h1
      simpa using h2
    have hma : m.natAbs < 2 ^ 21 := by
      rw [Int.abs_eq_natAbs] at hm
      omega
    have hlog : Nat.log2 m.natAbs < 21 := (Nat.log2_lt hna).mpr hma
    refine ⟨m.sign * (oddPart (Nat.log2 m.natAbs + 1) m.natAbs : ℤ), k, ?_, ?_, by omega⟩
    · have e1 : (m.natAbs : ℤ) = (oddPart (Nat.log2 m.natAbs + 1) m.natAbs : ℤ) * 2 ^ k := by exact_mod_cast hn
      calc m = m.sign * (m.natAbs : ℤ) := (Int.sign_mul_natAbs m).symm
        _ = m.sign * (oddPart (Nat.log2 m.natAbs + 1) m.natAbs : ℤ) * 2 ^ k := by rw [e1]; ring
    · rw [abs_mul]
      have hs1 : |m.sign| = 1 := by
        rcases lt_or_gt_of_ne h0 with hneg | hpos
        · rw [Int.sign_eq_neg_one_of_neg hneg]
          rfl
        · rw [Int.sign_eq_one_of_pos hpos]
          rfl
      rw [hs1, one_mul, abs_of_nonneg (by positivity)]
      exact_mod_cast hlt.le

/-- the compiler's product check, at a value of a part -/
theorem checkProducts_mem (parts : List Lin) (nOn : ℕ) (h : checkProducts parts nOn = true) (p : Lin) (hp : p ∈ parts)
    (a : ℕ) (ha : a < nOn) (b : ℤ) (hb : b ∈ p.values) : sigbits (((a : ℤ) + 1) * b) ≤ 8 := by
  unfold checkProducts at h
  rw [List.all_eq_true] at h
  have h1 := h p hp
  rw [List.all_eq_true] at h1
  have h2 := h1 a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at h2
  have h3 := h2 b hb
  simpa using h3

/-- the parts of `split8` add up to |n| in size -/
theorem split8Aux_abs : ∀ (f : ℕ) (n : ℤ), n.natAbs < f → ((split8Aux f n).map fun x => |x|).sum = |n|
  | 0, n, h => by omega
  | f + 1, n, h => by
    by_cases hn : n = 0
    · subst hn
      simp [split8Aux]
    · rw [split8Aux, if_neg hn]
      dsimp only
      rw [List.map_cons, List.sum_cons]
      have ha0 : n.natAbs ≠ 0 := by omega
      have hpow : 2 ^ ((Nat.log2 n.natAbs + 1) - 8) ≤ n.natAbs :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.log2_self_le ha0)
      have h1 : 1 ≤ n.natAbs / 2 ^ ((Nat.log2 n.natAbs + 1) - 8) := (Nat.one_le_div_iff (by positivity)).mpr hpow
      have h2 : 1 ≤ 2 ^ ((Nat.log2 n.natAbs + 1) - 8) := Nat.one_le_two_pow
      have htop2 := Nat.div_mul_le_self n.natAbs (2 ^ ((Nat.log2 n.natAbs + 1) - 8))
      have htop1 : 1 ≤ n.natAbs / 2 ^ ((Nat.log2 n.natAbs + 1) - 8) * 2 ^ ((Nat.log2 n.natAbs + 1) - 8) := by nlinarith
      generalize n.natAbs / 2 ^ ((Nat.log2 n.natAbs + 1) - 8) * 2 ^ ((Nat.log2 n.natAbs + 1) - 8) = top at htop1 htop2 ⊢
      rcases lt_or_ge n 0 with hneg | hpos
      · simp only [if_pos hneg]
        rw [split8Aux_abs f _ (by omega)]
        have e1 : |(-1 : ℤ) * (top : ℤ)| = (top : ℤ) := by simp
        have e2 : |n - (-1) * (top : ℤ)| = (n.natAbs : ℤ) - top := by
          rw [abs_of_nonpos (by omega)]
          omega
        rw [e1, e2, abs_of_neg hneg]
        omega
      · simp only [if_neg (show ¬ n < 0 by omega)]
        rw [split8Aux_abs f _ (by omega)]
        have e1 : |(1 : ℤ) * (top : ℤ)| = (top : ℤ) := by simp
        have e2 : |n - 1 * (top : ℤ)| = (n.natAbs : ℤ) - top := by
          rw [abs_of_nonneg (by omega)]
          omega
        rw [e1, e2, abs_of_nonneg hpos]
        omega

theorem split8_abs (n : ℤ) : ((split8 n).map fun x => |x|).sum = |n| := split8Aux_abs _ n (by omega)

end VC
