/-
VC.TemplateBDownSum: the 24-bit budget of the down rows of one evaluation, from the templates' own constraints.
An evaluation of a fixed table g (n <= 256 entries, every value in [0, 256)) at z <= zh <= n - 1 makes units whose products at a mark
are (z - x)_+ times the parts of the second differences d2c g x (x < zh) and the parts of g(0) (units of 2^outExp); the sum of their
sizes is at most |g(0)| + Σ_{x < zh} (zh - x) |d2c g x| <= 255 + 510 · 255 · 256 / 2 = 16,646,655 < 2^24 (`downsum_le`).
Template B's tables (residues < M <= 128, class and stage indices < their count <= 256) and Template A's (states < S <= 16) meet the
hypotheses.  Measured on every real file (vc/tools/measure_tb_downsum.py): at most 191,388 = 2^17.55.
-/
import VC.Compile

open scoped BigOperators

namespace VC.TB

theorem getD_range (g : List ℤ) (hg : ∀ v ∈ g, 0 ≤ v ∧ v < 256) (i : ℕ) : 0 ≤ g.getD i 0 ∧ g.getD i 0 < 256 := by
  by_cases hi : i < g.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hg _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; norm_num

theorem d2c_abs_le (g : List ℤ) (hg : ∀ v ∈ g, 0 ≤ v ∧ v < 256) (x : ℕ) : |d2c g x| ≤ 510 := by
  have h1 := getD_range g hg (x + 1)
  have h2 := getD_range g hg x
  have h3 := getD_range g hg (x - 1)
  have h4 := getD_range g hg 0
  unfold d2c
  split_ifs
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega

theorem gauss_sub (k : ℕ) : (∑ x ∈ Finset.range k, (k - x)) * 2 = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : ∑ x ∈ Finset.range k, (k + 1 - x) = ∑ x ∈ Finset.range k, (k - x) + k := by
      have e : ∀ x ∈ Finset.range k, k + 1 - x = (k - x) + 1 := by
        intro x hx
        rw [Finset.mem_range] at hx
        omega
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
      simp
    rw [h, show k + 1 - k = 1 by omega]
    nlinarith [ih]

/-- **the down rows of one evaluation stay within 24 bits**: for a fixed table with values in [0, 256) and zh <= 255, the sum of the
sizes of the products at a mark, |g(0)| + Σ_{x < zh} (zh - x) |d2c g x|, is at most 16,646,655 < 2^24 -/
theorem downsum_le (g : List ℤ) (zh : ℕ) (hzh : zh ≤ 255) (hg : ∀ v ∈ g, 0 ≤ v ∧ v < 256) :
    |g.getD 0 0| + ∑ x ∈ Finset.range zh, ((zh - x : ℕ) : ℤ) * |d2c g x| ≤ 16646655 := by
  have h0 := getD_range g hg 0
  have hg0 : |g.getD 0 0| ≤ 255 := by rw [abs_le]; constructor <;> omega
  have hs : ∑ x ∈ Finset.range zh, ((zh - x : ℕ) : ℤ) * |d2c g x| ≤ ∑ x ∈ Finset.range zh, ((zh - x : ℕ) : ℤ) * 510 :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (d2c_abs_le g hg x) (by positivity)
  have hgs := gauss_sub zh
  have hcast : ∑ x ∈ Finset.range zh, ((zh - x : ℕ) : ℤ) * 510 = ((∑ x ∈ Finset.range zh, (zh - x) : ℕ) : ℤ) * 510 := by
    rw [← Finset.sum_mul]; push_cast; rfl
  have hk : (∑ x ∈ Finset.range zh, (zh - x)) * 2 ≤ 255 * 256 := by
    rw [hgs]; exact Nat.mul_le_mul hzh (by omega)
  have hk' : ((∑ x ∈ Finset.range zh, (zh - x) : ℕ) : ℤ) ≤ 32640 := by
    have : (∑ x ∈ Finset.range zh, (zh - x)) ≤ 32640 := by omega
    exact_mod_cast this
  rw [hcast] at hs
  linarith

/-- 16,646,655 < 2^24 -/
theorem downsum_lt_pow24 : (16646655 : ℤ) < 2 ^ 24 := by norm_num

end VC.TB
