/-
VC.TemplateA: the exact-arithmetic lemmas of Template A (the evaluation of a table at an integer by ramps), proved.
* `taylor`, `ramp_identity`: the discrete Taylor formula that `evaluate` (VC.Compile) builds its units from:
  g(z) = g(0) + Σ_{x < zh} max(z - x, 0) D2g(x), D2g(x) = g(x+1) - 2 g(x) + g(x-1), g(-1) = g(0), for 0 <= z <= zh.
* `unit_at_mark`: one SwiGLU unit at a mark, on the real kernel (contract v3): a gate whose products are whole multiples of 2^7
  adding up to 128 n (n <= 256), an up row whose products are whole numbers adding up to b (|b| <= 256), and 128 n b a bf16 number:
  the hidden value is exactly 128 max(n, 0) b.  (The earlier paper's M6.ramp_unit and M3.hidden_on are the cases b = 1 and b = 2^-7.)
* `res_keep`: adding a zero value keeps an entry bit for bit when it is not -0.
-/
import M3.MlpCore

open scoped BigOperators
open B16 NetSem NetSem2

namespace VC

/-! ## The discrete Taylor formula of `evaluate` -/

/-- the first difference, with g(-1) = g(0) -/
def dlt (g : ℕ → ℤ) (x : ℕ) : ℤ := if x = 0 then 0 else g x - g (x - 1)

/-- the second difference that `evaluate` puts on the ramp at x, with g(-1) = g(0) -/
def d2 (g : ℕ → ℤ) (x : ℕ) : ℤ := g (x + 1) - 2 * g x + (if 1 ≤ x then g (x - 1) else g 0)

theorem d2_eq (g : ℕ → ℤ) (x : ℕ) : d2 g x = dlt g (x + 1) - dlt g x := by
  unfold d2 dlt
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h
    simp
    ring
  · have h1 : x ≠ 0 := by omega
    have h2 : 1 ≤ x := h
    simp only [h1, h2, ite_true, ite_false, Nat.add_sub_cancel, Nat.add_one_ne_zero]
    ring

theorem sum_d2 (g : ℕ → ℤ) (n : ℕ) : ∑ x ∈ Finset.range n, d2 g x = dlt g n := by
  induction n with
  | zero => simp [dlt]
  | succ n ih => rw [Finset.sum_range_succ, ih, d2_eq]; ring

/-- the discrete Taylor formula: g(z) = g(0) + Σ_{x < z} (z - x) D2g(x) -/
theorem taylor (g : ℕ → ℤ) (z : ℕ) : g 0 + ∑ x ∈ Finset.range z, ((z : ℤ) - x) * d2 g x = g z := by
  induction z with
  | zero => simp
  | succ z ih =>
    have split : ∑ x ∈ Finset.range (z + 1), (((z + 1 : ℕ) : ℤ) - x) * d2 g x =
        ∑ x ∈ Finset.range (z + 1), (((z : ℤ) - x) * d2 g x + d2 g x) := by
      apply Finset.sum_congr rfl
      intro x _
      push_cast
      ring
    rw [split, Finset.sum_add_distrib, sum_d2, Finset.sum_range_succ]
    have hd : dlt g (z + 1) = g (z + 1) - g z := by simp [dlt]
    rw [hd, sub_self, zero_mul, add_zero]
    linarith

/-- **the ramps of `evaluate` write g(z)**: for 0 <= z <= zh, g(0) + Σ_{x < zh} max(z - x, 0) D2g(x) = g(z); the ramps at x >= z
are off -/
theorem ramp_identity (g : ℕ → ℤ) (zh z : ℕ) (hz : z ≤ zh) :
    g 0 + ∑ x ∈ Finset.range zh, max ((z : ℤ) - x) 0 * d2 g x = g z := by
  rw [← Finset.sum_range_add_sum_Ico _ hz]
  have off : ∑ x ∈ Finset.Ico z zh, max ((z : ℤ) - x) 0 * d2 g x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_Ico] at hx
    rw [max_eq_right (by omega), zero_mul]
  have on : ∑ x ∈ Finset.range z, max ((z : ℤ) - x) 0 * d2 g x = ∑ x ∈ Finset.range z, ((z : ℤ) - x) * d2 g x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    rw [max_eq_left (by omega)]
  rw [off, add_zero, on, taylor]

/-! ## One unit at a mark -/

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **one unit at a mark**: gate products whole multiples zg c 2^7 (sizes at most 2^24 units) adding up to 128 n with n <= 256; up
products whole numbers zu c (sizes at most 2^24) adding up to b with |b| <= 256; when n > 0, n b = mm 2^t with |mm| <= 256 (so that
128 n b is a bf16 number).  Then the hidden value is exactly 128 max(n, 0) b. -/
theorem unit_at_mark (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {d H G m F T : ℕ} {L : Layer d H G m F}
    (hsg : Sh2 Ws (Fin F) (Fin d)) (b : Fin T → Fin d → B16) (p : Fin T) (j : Fin F)
    (hgf : ∀ c, (L.g j c).fin) (huf : ∀ c, (L.u j c).fin) (hbf : ∀ c, (b p c).fin)
    (zg : Fin d → ℤ) (hzg : ∀ c, (L.g j c).val * (b p c).val = (zg c : ℝ) * (2:ℝ) ^ (7:ℤ))
    (hng : ∀ c, zg c = 0 ∨ (Nrm (L.g j c) ∧ Nrm (b p c))) (hsg24 : ∑ c, |zg c| ≤ 2 ^ 24)
    (n : ℤ) (hn : ∑ c, zg c = n) (hn256 : n ≤ 256)
    (zu : Fin d → ℤ) (hzu : ∀ c, (L.u j c).val * (b p c).val = (zu c : ℝ))
    (hnu : ∀ c, zu c = 0 ∨ (Nrm (L.u j c) ∧ Nrm (b p c))) (hsu24 : ∑ c, |zu c| ≤ 2 ^ 24)
    (bu : ℤ) (hbu : ∑ c, zu c = bu) (hbu256 : |bu| ≤ 256)
    (hprod : 0 < n → ∃ (mm : ℤ) (t : ℕ), n * bu = mm * 2 ^ t ∧ |mm| ≤ 256 ∧ t ≤ 100) :
    (K.hidden L b p j).fin ∧ (K.hidden L b p j).val = ((128 * max n 0 * bu : ℤ) : ℝ) := by
  -- the gate is the rounding of the exact sum 128 n
  have hp7 : (0:ℝ) < (2:ℝ) ^ (7:ℤ) := by positivity
  have hsum : ∑ c, |(L.g j c).val * (b p c).val| = ((∑ c, |zg c| : ℤ) : ℝ) * (2:ℝ) ^ (7:ℤ) := by
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by rw [hzg c, abs_mul, abs_of_pos hp7]
  have hz24 : ((∑ c, |zg c| : ℤ) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hsg24
  have hb24 : ∑ c, |(L.g j c).val * (b p c).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ (7:ℤ) := by
    rw [hsum, show (2:ℝ) ^ (24:ℤ) = 2 ^ 24 by norm_num]
    exact mul_le_mul_of_nonneg_right hz24 hp7.le
  have hb120 : (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ (7:ℤ) ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
  have hg := hK.lin_exact24 L.g b p j hsg hgf hbf 7 (by norm_num)
    (fun c => by
      rcases hng c with h | h
      · left; rw [hzg c, h]; simp
      · right; exact h)
    (fun c => ⟨zg c, hzg c⟩) hb24 (hb24.trans hb120)
  have es : ∑ c, (L.g j c).val * (b p c).val = (n : ℝ) * (2:ℝ) ^ (7:ℤ) := by
    rw [← hn]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => hzg c
  rw [es] at hg
  -- the up value is exactly bu
  have hu := M3.lin_exact_val hK L.u b p j hsg huf hbf 0 (by norm_num) (by norm_num) zu
    (fun c => by rw [hzu c]; simp) hnu hsu24 (by rw [hbu]; exact hbu256)
  rw [hbu] at hu
  have huv : (K.lin L.u b p j).val = (bu : ℝ) := by rw [hu.2]; simp
  rcases lt_trichotomy n 0 with hneg | hzero | hpos
  · -- the unit is off: the gate is at most -128
    obtain ⟨m128, hm1, hm2⟩ := exists_val (-1) 7 (by norm_num) (by norm_num) (by norm_num)
    have hgv : (K.lin L.g b p j).val ≤ -128 := by
      have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have := hg.le hm1 (by rw [hm2]; push_cast; nlinarith)
      rw [hm2] at this
      norm_num at this
      linarith
    have hh := M3.hidden_off hK.toOk2 b p j hg.fin (Or.inr hgv) hu.1
    refine ⟨hh.1, ?_⟩
    rw [hh.2, max_eq_right hneg.le]
    simp
  · -- the gate is exactly 0
    subst hzero
    have hg0 : IsRound 0 (K.lin L.g b p j) := by simpa using hg
    have hh := M3.hidden_off hK.toOk2 b p j hg.fin (Or.inl hg0.zero) hu.1
    refine ⟨hh.1, ?_⟩
    rw [hh.2]
    simp
  · -- the unit is on: the gate is exactly 128 n >= 128
    have hgv : (K.lin L.g b p j).val = (n : ℝ) * (2:ℝ) ^ (7:ℤ) :=
      hg.of_int n 7 (by rw [abs_le]; omega) (by norm_num) (by norm_num) rfl
    have h128 : (128:ℝ) ≤ (K.lin L.g b p j).val := by
      rw [hgv]
      have : (1:ℝ) ≤ n := by exact_mod_cast hpos
      rw [show (2:ℝ) ^ (7:ℤ) = 128 by norm_num]
      linarith
    have hs := hK.silu_pos (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j) hg.fin h128
    obtain ⟨mm, t, hmm, hmm256, ht⟩ := hprod hpos
    have hp2 : (K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j)).val * (K.lin L.u b p j).val =
        (mm : ℝ) * (2:ℝ) ^ ((t : ℤ) + 7) := by
      rw [hs.2]
      show (K.lin L.g b p j).val * (K.lin L.u b p j).val = _
      rw [hgv, huv, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
      have : (n : ℝ) * (bu : ℝ) = (mm : ℝ) * (2:ℝ) ^ t := by exact_mod_cast hmm
      calc (n : ℝ) * (2:ℝ) ^ (7:ℤ) * (bu : ℝ) = ((n : ℝ) * (bu : ℝ)) * (2:ℝ) ^ (7:ℤ) := by ring
        _ = (mm : ℝ) * (2:ℝ) ^ t * (2:ℝ) ^ (7:ℤ) := by rw [this]
        _ = (mm : ℝ) * ((2:ℝ) ^ t * (2:ℝ) ^ (7:ℤ)) := by ring
    have hbig : |(mm : ℝ) * (2:ℝ) ^ ((t : ℤ) + 7)| ≤ (2:ℝ) ^ (120:ℤ) := by
      have hm : |(mm : ℝ)| ≤ 256 := by exact_mod_cast hmm256
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ ((t : ℤ) + 7))]
      have h2 : (2:ℝ) ^ ((t : ℤ) + 7) ≤ (2:ℝ) ^ (107:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      calc |(mm : ℝ)| * (2:ℝ) ^ ((t : ℤ) + 7) ≤ 256 * (2:ℝ) ^ (107:ℤ) :=
            mul_le_mul hm h2 (by positivity) (by norm_num)
        _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
    have hm := hK.mul_ok (K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2))
      (fun i : Fin T × Fin F => K.lin L.u b i.1 i.2) (p, j) hs.1 hu.1 (by
        show |(K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j)).val * (K.lin L.u b p j).val| ≤ _
        rw [hp2]
        exact hbig)
    have hm' : IsRound ((K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j)).val * (K.lin L.u b p j).val)
        (K.hidden L b p j) := hm
    rw [hp2] at hm'
    refine ⟨hm'.fin, ?_⟩
    rw [hm'.of_int mm ((t : ℤ) + 7) hmm256 (by omega) (by omega) rfl, max_eq_left hpos.le]
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
    have : (n : ℝ) * (bu : ℝ) = (mm : ℝ) * (2:ℝ) ^ t := by exact_mod_cast hmm
    push_cast
    rw [show (2:ℝ) ^ (7:ℤ) = 128 by norm_num]
    nlinarith [this]

/-! ## Residual additions -/

/-- **adding a zero value keeps an entry bit for bit** when the entry is finite, at most 2^100 in size and not -0 -/
theorem res_keep (hK : K.Ok2 eps m0 Tmax Ws Ns) {T d : ℕ} (x y : Fin T → Fin d → B16) (j : Fin T) (c : Fin d)
    (hx : (x j c).fin) (hxb : |(x j c).val| ≤ 2 ^ 100) (hcan : (x j c).val ≠ 0 ∨ x j c = 0#16) (hy : (y j c).fin)
    (hy0 : (y j c).val = 0) : K.res x y j c = x j c := by
  rcases hcan with h | h
  · exact M3.res_absorb hK x y j c hx hy h (by rw [hy0, abs_zero]; positivity) hxb
  · rw [h]
    exact M3.res_pz hK x y j c h hy hy0

end VC
