/-
VC.UnitHidden: the hidden value of every slot of a gate layer at a mark, in bf16.  At a mark whose normalised row holds the normalised
whole numbers (`hN`) at the columns a unit reads: the gate products of a unit that `mkUnit` made are 128 times whole numbers adding up
to the exact gate sum, its up products whole numbers adding up to the exact up sum (`unit_products`).  So
* a unit of the called program has the hidden value 128 max(n, 0) b, n and b the values of its gate and up forms (`unit_hidden_called`,
  from the earlier paper's one-unit lemma M2, `unit_at_mark`);
* a unit of another program, whose name column holds 0 at the mark, has the hidden value 0 (`unit_hidden_vetoed`: the exact gate sum
  is at most -128 by the name veto M8, its rounding too);
* a slot without a unit has the hidden value 0 (`slot_hidden_empty`).
The products of the entries of a file's layer with the row are those of the unit (`gate_prod_file`, `up_prod_file`).
-/
import VC.UnitMark
import VC.TemplateA
import VC.NameVeto

open B16 NetSem NetSem2

namespace VC

/-- a sum over the columns of f (value of a row at the column) (column), with f 0 = 0, is the sum over the row's entries -/
theorem sum_fin_lookup_f {d : ℕ} (f : ℚ → ℕ → ℚ) (hf : ∀ c, f 0 c = 0) : ∀ (l : List (ℕ × ℚ)), (l.map (·.1)).Nodup →
    (∀ e ∈ l, e.1 < d) → ∑ c : Fin d, f ((l.lookup c.val).getD 0) c.val = (l.map fun e => f e.2 e.1).sum
  | [], _, _ => by simp [hf]
  | (k, x) :: l, hnd, hlt => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := sum_fin_lookup_f f hf l hnd.2 (fun e' he' => hlt e' (List.mem_cons_of_mem _ he'))
    have hl : l.lookup k = none := by
      cases hlk : l.lookup k with
      | none => rfl
      | some y =>
        exfalso
        apply hnd.1
        exact List.mem_map.mpr ⟨(k, y), lookup_mem_nat l k y hlk, rfl⟩
    have hsplit : ∀ c : Fin d, f ((((k, x) :: l).lookup c.val).getD 0) c.val =
        (if c.val = k then f x k else 0) + f ((l.lookup c.val).getD 0) c.val := by
      intro c
      by_cases hc : c.val = k
      · rw [hc]
        simp [List.lookup, hl, hf]
      · have hb : (c.val == k) = false := beq_eq_false_iff_ne.mpr hc
        simp [List.lookup, hb, hc]
    rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    have hk : k < d := hlt (k, x) List.mem_cons_self
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro c _ hne
      rw [if_neg]
      intro h'
      exact hne (Fin.ext h')
    · intro h'
      exact absurd (Finset.mem_univ _) h'

/-- the gate entry of a unit at a column times the normalised entry there: 128 times a whole number -/
theorem gate_int_at (C : Ctx) (gL uL : Lin) (down : List (ℕ × ℚ)) (u : SUnit) (hu : mkUnit C gL uL down = .ok u)
    (hg : FormOK C gL) (hup : FormOK C uL) (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor)
    (hnexp : C.nameExp = CODE_EXP) (val : ℕ → ℤ) (c : ℕ) :
    ∃ z : ℤ, ((u.gate.lookup c).getD 0) * hN C val c = 128 * z := by
  cases h : u.gate.lookup c with
  | none => exact ⟨0, by simp⟩
  | some x =>
    obtain ⟨z, hz⟩ := (mkUnit_int C gL uL down u hu hg hup hna hca hnexp val).1 (c, x) (lookup_mem_nat _ _ _ h)
    exact ⟨z, by simpa using hz⟩

/-- the up entry of a unit at a column times the normalised entry there: a whole number -/
theorem up_int_at (C : Ctx) (gL uL : Lin) (down : List (ℕ × ℚ)) (u : SUnit) (hu : mkUnit C gL uL down = .ok u)
    (hg : FormOK C gL) (hup : FormOK C uL) (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor)
    (hnexp : C.nameExp = CODE_EXP) (val : ℕ → ℤ) (c : ℕ) :
    ∃ z : ℤ, ((u.up.lookup c).getD 0) * hN C val c = z := by
  cases h : u.up.lookup c with
  | none => exact ⟨0, by simp⟩
  | some x =>
    obtain ⟨z, hz⟩ := (mkUnit_int C gL uL down u hu hg hup hna hca hnexp val).2 (c, x) (lookup_mem_nat _ _ _ h)
    exact ⟨z, by simpa using hz⟩

/-- a product of an entry that is a row's value and a row entry that is the normalised value where the row has an entry -/
theorem prod_lookup (gv bv : ℝ) (lk : Option ℚ) (h : ℚ) (hg : gv = ((lk.getD 0 : ℚ) : ℝ)) (hb : lk.isSome → bv = (h : ℝ)) :
    gv * bv = (((lk.getD 0) * h : ℚ) : ℝ) := by
  cases lk with
  | none => simp [hg]
  | some x => rw [hg, hb rfl, Rat.cast_mul]

/-- **the products of a unit at a mark**: 128 times whole numbers on the gate row, whole numbers on the up row, with their sums and
sizes -/
theorem unit_products {d H G m F T : ℕ} (L : Layer d H G m F) (b : Fin T → Fin d → B16) (p : Fin T) (j : Fin F)
    (C : Ctx) (val : ℕ → ℤ) (gL uL : Lin) (down : List (ℕ × ℚ)) (u : SUnit) (hu : mkUnit C gL uL down = .ok u)
    (hg : FormOK C gL) (hup : FormOK C uL) (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor)
    (hnexp : C.nameExp = CODE_EXP)
    (hgk : (u.gate.map (·.1)).Nodup) (hupk : (u.up.map (·.1)).Nodup)
    (hgc : ∀ e ∈ u.gate, e.1 < d) (huc : ∀ e ∈ u.up, e.1 < d)
    (hgv : ∀ c : Fin d, (L.g j c).val * (b p c).val = ((((u.gate.lookup c.val).getD 0) * hN C val c.val : ℚ) : ℝ))
    (huv : ∀ c : Fin d, (L.u j c).val * (b p c).val = ((((u.up.lookup c.val).getD 0) * hN C val c.val : ℚ) : ℝ))
    (hbudG : (u.gate.map fun e => |e.2 * hN C val e.1|).sum ≤ 2 ^ 31)
    (hbudU : (u.up.map fun e => |e.2 * hN C val e.1|).sum ≤ 2 ^ 24) :
    ∃ zg zu : Fin d → ℤ, (∀ c, (L.g j c).val * (b p c).val = (zg c : ℝ) * (2:ℝ) ^ (7:ℤ)) ∧
      (∀ c, (L.u j c).val * (b p c).val = (zu c : ℝ)) ∧
      128 * ((∑ c, zg c : ℤ) : ℚ) = (u.gate.map fun e => e.2 * hN C val e.1).sum ∧
      ((∑ c, zu c : ℤ) : ℚ) = (u.up.map fun e => e.2 * hN C val e.1).sum ∧
      ∑ c, |zg c| ≤ 2 ^ 24 ∧ ∑ c, |zu c| ≤ 2 ^ 24 := by
  have hG := fun c : Fin d => gate_int_at C gL uL down u hu hg hup hna hca hnexp val c.val
  have hU := fun c : Fin d => up_int_at C gL uL down u hu hg hup hna hca hnexp val c.val
  choose zg hzg using hG
  choose zu hzu using hU
  refine ⟨zg, zu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    rw [hgv c, hzg c, show (2:ℝ) ^ (7:ℤ) = 128 by norm_num]
    push_cast
    ring
  · intro c
    rw [huv c, hzu c]
    simp
  · have e1 := sum_fin_lookup (hN C val) u.gate hgk hgc
    rw [Finset.sum_congr rfl (fun c _ => hzg c), ← Finset.mul_sum] at e1
    rw [← e1, Int.cast_sum]
  · have e1 := sum_fin_lookup (hN C val) u.up hupk huc
    rw [Finset.sum_congr rfl (fun c _ => hzu c)] at e1
    rw [← e1, Int.cast_sum]
  · have e1 : ∑ c : Fin d, |((u.gate.lookup c.val).getD 0) * hN C val c.val| =
        (u.gate.map fun e => |e.2 * hN C val e.1|).sum :=
      sum_fin_lookup_f (fun x c => |x * hN C val c|) (fun c => by simp) u.gate hgk hgc
    have e2 : ∀ c : Fin d, |((u.gate.lookup c.val).getD 0) * hN C val c.val| = 128 * |((zg c : ℤ) : ℚ)| := by
      intro c
      rw [hzg c, abs_mul]
      norm_num
    rw [Finset.sum_congr rfl (fun c _ => e2 c), ← Finset.mul_sum] at e1
    have h5 : ∑ c : Fin d, |((zg c : ℤ) : ℚ)| ≤ 2 ^ 24 := by
      have h31 : (2:ℚ) ^ 31 = 128 * 2 ^ 24 := by norm_num
      rw [← e1, h31] at hbudG
      linarith
    have h6 : ((∑ c : Fin d, |zg c| : ℤ) : ℚ) ≤ 2 ^ 24 := by
      push_cast
      exact h5
    exact_mod_cast h6
  · have e1 : ∑ c : Fin d, |((u.up.lookup c.val).getD 0) * hN C val c.val| =
        (u.up.map fun e => |e.2 * hN C val e.1|).sum :=
      sum_fin_lookup_f (fun x c => |x * hN C val c|) (fun c => by simp) u.up hupk huc
    have e2 : ∀ c : Fin d, |((u.up.lookup c.val).getD 0) * hN C val c.val| = |((zu c : ℤ) : ℚ)| := by
      intro c
      rw [hzu c]
    rw [Finset.sum_congr rfl (fun c _ => e2 c)] at e1
    have h6 : ((∑ c : Fin d, |zu c| : ℤ) : ℚ) ≤ 2 ^ 24 := by
      push_cast
      rw [e1]
      exact hbudU
    exact_mod_cast h6

/-- **one unit at a mark, up values of 8 significant bits** (M2 with the bound |b| <= 256 on the up value replaced by b = mb 2^tb,
|mb| <= 256: the compiler's product check gives this, and an up value can be 2 255): the hidden value is exactly 128 max(n, 0) b -/
theorem unit_at_mark_rep {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {d H G m F T : ℕ} {L : Layer d H G m F}
    (hsg : Sh2 Ws (Fin F) (Fin d)) (b : Fin T → Fin d → B16) (p : Fin T) (j : Fin F)
    (hgf : ∀ c, (L.g j c).fin) (huf : ∀ c, (L.u j c).fin) (hbf : ∀ c, (b p c).fin)
    (zg : Fin d → ℤ) (hzg : ∀ c, (L.g j c).val * (b p c).val = (zg c : ℝ) * (2:ℝ) ^ (7:ℤ))
    (hng : ∀ c, zg c = 0 ∨ (Nrm (L.g j c) ∧ Nrm (b p c))) (hsg24 : ∑ c, |zg c| ≤ 2 ^ 24)
    (n : ℤ) (hn : ∑ c, zg c = n) (hn256 : n ≤ 256)
    (zu : Fin d → ℤ) (hzu : ∀ c, (L.u j c).val * (b p c).val = (zu c : ℝ))
    (hnu : ∀ c, zu c = 0 ∨ (Nrm (L.u j c) ∧ Nrm (b p c))) (hsu24 : ∑ c, |zu c| ≤ 2 ^ 24)
    (bu : ℤ) (hbu : ∑ c, zu c = bu) (hbuR : ∃ (mb : ℤ) (tb : ℕ), bu = mb * 2 ^ tb ∧ |mb| ≤ 256 ∧ tb ≤ 100)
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
  -- the up value is exactly bu, a bf16 number
  obtain ⟨mb, tb, hmb, hmb256, htb⟩ := hbuR
  have hu0 := M3.gate_exact hK L.u b p j hsg huf hbf zu hzu hnu hsu24
  rw [hbu] at hu0
  have hbu' : (bu : ℝ) = (mb : ℝ) * (2:ℝ) ^ (tb : ℤ) := by
    rw [zpow_natCast]
    exact_mod_cast hmb
  have huv : (K.lin L.u b p j).val = (bu : ℝ) := by
    rw [hu0.of_int mb tb hmb256 (by omega) (by omega) hbu', hbu']
  have hu : (K.lin L.u b p j).fin := hu0.fin
  rcases lt_trichotomy n 0 with hneg | hzero | hpos
  · -- the unit is off: the gate is at most -128
    obtain ⟨m128, hm1, hm2⟩ := exists_val (-1) 7 (by norm_num) (by norm_num) (by norm_num)
    have hgv : (K.lin L.g b p j).val ≤ -128 := by
      have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have := hg.le hm1 (by rw [hm2]; push_cast; nlinarith)
      rw [hm2] at this
      norm_num at this
      linarith
    have hh := M3.hidden_off hK.toOk2 b p j hg.fin (Or.inr hgv) hu
    refine ⟨hh.1, ?_⟩
    rw [hh.2, max_eq_right hneg.le]
    simp
  · -- the gate is exactly 0
    subst hzero
    have hg0 : IsRound 0 (K.lin L.g b p j) := by simpa using hg
    have hh := M3.hidden_off hK.toOk2 b p j hg.fin (Or.inl hg0.zero) hu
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
      (fun i : Fin T × Fin F => K.lin L.u b i.1 i.2) (p, j) hs.1 hu (by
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

/-- **the hidden value of a unit of the called program at a mark**: 128 max(n, 0) b -/
theorem unit_hidden_called {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {d H G m F T : ℕ} {L : Layer d H G m F}
    (hsg : Sh2 Ws (Fin F) (Fin d)) (b : Fin T → Fin d → B16) (p : Fin T) (j : Fin F)
    (hgf : ∀ c, (L.g j c).fin) (huf : ∀ c, (L.u j c).fin) (hbf : ∀ c, (b p c).fin)
    (C : Ctx) (val : ℕ → ℤ) (gL uL : Lin) (down : List (ℕ × ℚ)) (u : SUnit) (hu : mkUnit C gL uL down = .ok u)
    (hg : FormOK C gL) (hup : FormOK C uL) (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor)
    (hnexp : C.nameExp = CODE_EXP) (hname : val C.nameCol = 1) (hconst : val C.constCol = 1)
    (hgk : (u.gate.map (·.1)).Nodup) (hupk : (u.up.map (·.1)).Nodup)
    (hgc : ∀ e ∈ u.gate, e.1 < d) (huc : ∀ e ∈ u.up, e.1 < d)
    (hgv : ∀ c : Fin d, (L.g j c).val * (b p c).val = ((((u.gate.lookup c.val).getD 0) * hN C val c.val : ℚ) : ℝ))
    (huv : ∀ c : Fin d, (L.u j c).val * (b p c).val = ((((u.up.lookup c.val).getD 0) * hN C val c.val : ℚ) : ℝ))
    (hnrmG : ∀ c, (L.g j c).val * (b p c).val ≠ 0 → Nrm (L.g j c) ∧ Nrm (b p c))
    (hnrmU : ∀ c, (L.u j c).val * (b p c).val ≠ 0 → Nrm (L.u j c) ∧ Nrm (b p c))
    (hbudG : (u.gate.map fun e => |e.2 * hN C val e.1|).sum ≤ 2 ^ 31)
    (hbudU : (u.up.map fun e => |e.2 * hN C val e.1|).sum ≤ 2 ^ 24)
    (hn256 : gL.eval val ≤ 256)
    (hbuR : ∃ (mb : ℤ) (tb : ℕ), uL.eval val = mb * 2 ^ tb ∧ |mb| ≤ 256 ∧ tb ≤ 100)
    (hprod : 0 < gL.eval val → ∃ (mm : ℤ) (t : ℕ), gL.eval val * uL.eval val = mm * 2 ^ t ∧ |mm| ≤ 256 ∧ t ≤ 100) :
    (K.hidden L b p j).fin ∧ (K.hidden L b p j).val = ((128 * max (gL.eval val) 0 * uL.eval val : ℤ) : ℝ) := by
  obtain ⟨zg, zu, hzg, hzu, hsg', hsu', hbg, hbu⟩ := unit_products L b p j C val gL uL down u hu hg hup hna hca hnexp
    hgk hupk hgc huc hgv huv hbudG hbudU
  obtain ⟨hrowG, hrowU, -⟩ := mkUnit_rows C val gL uL down u hu hg.1 hup.1 hna hca hnexp hname hconst
  have hsumG : ∑ c, zg c = gL.eval val := by
    have h1 : 128 * ((∑ c, zg c : ℤ) : ℚ) = 128 * (gL.eval val : ℚ) := by rw [hsg', hrowG]
    have h2 : ((∑ c, zg c : ℤ) : ℚ) = (gL.eval val : ℚ) := by linarith
    exact_mod_cast h2
  have hsumU : ∑ c, zu c = uL.eval val := by
    have h2 : ((∑ c, zu c : ℤ) : ℚ) = (uL.eval val : ℚ) := by rw [hsu', hrowU]
    exact_mod_cast h2
  have hp7 : (2:ℝ) ^ (7:ℤ) ≠ 0 := by positivity
  exact unit_at_mark_rep hK hsg b p j hgf huf hbf zg hzg
    (fun c => by
      by_cases h : zg c = 0
      · exact Or.inl h
      · right
        apply hnrmG c
        rw [hzg c]
        exact mul_ne_zero (by exact_mod_cast h) hp7)
    hbg (gL.eval val) hsumG hn256 zu hzu
    (fun c => by
      by_cases h : zu c = 0
      · exact Or.inl h
      · right
        apply hnrmU c
        rw [hzu c]
        exact_mod_cast h)
    hbu (uL.eval val) hsumU hbuR hprod

/-- **the hidden value of a unit of another program at a mark of the called one**: its name column holds 0, so 0 -/
theorem unit_hidden_vetoed {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {d H G m F T : ℕ} {L : Layer d H G m F}
    (hsg : Sh2 Ws (Fin F) (Fin d)) (b : Fin T → Fin d → B16) (p : Fin T) (j : Fin F)
    (hgf : ∀ c, (L.g j c).fin) (huf : ∀ c, (L.u j c).fin) (hbf : ∀ c, (b p c).fin)
    (C : Ctx) (val : ℕ → ℤ) (gL uL : Lin) (down : List (ℕ × ℚ)) (u : SUnit) (hu : mkUnit C gL uL down = .ok u)
    (hg : FormOK C gL) (hup : FormOK C uL) (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor)
    (hnexp : C.nameExp = CODE_EXP) (hrange : ∀ c, c ≠ C.anchor → |val c| ≤ 255)
    (hname : val C.nameCol = 0) (hconst : val C.constCol = 1)
    (hgk : (u.gate.map (·.1)).Nodup) (hupk : (u.up.map (·.1)).Nodup)
    (hgc : ∀ e ∈ u.gate, e.1 < d) (huc : ∀ e ∈ u.up, e.1 < d)
    (hgv : ∀ c : Fin d, (L.g j c).val * (b p c).val = ((((u.gate.lookup c.val).getD 0) * hN C val c.val : ℚ) : ℝ))
    (huv : ∀ c : Fin d, (L.u j c).val * (b p c).val = ((((u.up.lookup c.val).getD 0) * hN C val c.val : ℚ) : ℝ))
    (hnrmG : ∀ c, (L.g j c).val * (b p c).val ≠ 0 → Nrm (L.g j c) ∧ Nrm (b p c))
    (hnrmU : ∀ c, (L.u j c).val * (b p c).val ≠ 0 → Nrm (L.u j c) ∧ Nrm (b p c))
    (hbudG : (u.gate.map fun e => |e.2 * hN C val e.1|).sum ≤ 2 ^ 31)
    (hbudU : (u.up.map fun e => |e.2 * hN C val e.1|).sum ≤ 2 ^ 24) :
    (K.hidden L b p j).fin ∧ (K.hidden L b p j).val = 0 := by
  obtain ⟨zg, zu, hzg, hzu, hsg', -, hbg, hbu⟩ := unit_products L b p j C val gL uL down u hu hg hup hna hca hnexp
    hgk hupk hgc huc hgv huv hbudG hbudU
  have hveto := name_veto C gL uL down u hu val hrange hna hca hname hconst
  -- the gate: the rounding of an exact sum at most -128
  have hp7 : (0:ℝ) < (2:ℝ) ^ (7:ℤ) := by positivity
  have hsum : ∑ c, |(L.g j c).val * (b p c).val| = ((∑ c, |zg c| : ℤ) : ℝ) * (2:ℝ) ^ (7:ℤ) := by
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by rw [hzg c, abs_mul, abs_of_pos hp7]
  have hz24 : ((∑ c, |zg c| : ℤ) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hbg
  have hb24 : ∑ c, |(L.g j c).val * (b p c).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ (7:ℤ) := by
    rw [hsum, show (2:ℝ) ^ (24:ℤ) = 2 ^ 24 by norm_num]
    exact mul_le_mul_of_nonneg_right hz24 hp7.le
  have hb120 : (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ (7:ℤ) ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
  have hgr := hK.lin_exact24 L.g b p j hsg hgf hbf 7 (by norm_num)
    (fun c => by
      by_cases h : (L.g j c).val * (b p c).val = 0
      · exact Or.inl h
      · exact Or.inr (hnrmG c h))
    (fun c => ⟨zg c, hzg c⟩) hb24 (hb24.trans hb120)
  have es : ∑ c, (L.g j c).val * (b p c).val = (((u.gate.map fun e => e.2 * hN C val e.1).sum : ℚ) : ℝ) := by
    rw [← hsg']
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [hzg c, show (2:ℝ) ^ (7:ℤ) = 128 by norm_num]; ring
  rw [es] at hgr
  have hoff := M3.round_off hgr (Or.inr (by exact_mod_cast hveto))
  -- the up factor is finite
  have hur := M3.gate_exact hK L.u b p j hsg huf hbf zu hzu
    (fun c => by
      by_cases h : zu c = 0
      · exact Or.inl h
      · right
        apply hnrmU c
        rw [hzu c]
        exact_mod_cast h)
    hbu
  exact M3.hidden_off hK.toOk2 b p j hoff.1 hoff.2 hur.fin

/-- **a slot without a unit**: zero gate and up rows, the hidden value 0 -/
theorem slot_hidden_empty {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {d H G m F T : ℕ} {L : Layer d H G m F}
    (hsg : Sh2 Ws (Fin F) (Fin d)) (b : Fin T → Fin d → B16) (p : Fin T) (j : Fin F)
    (hbf : ∀ c, (b p c).fin) (hg0 : ∀ c, L.g j c = 0#16) (hu0 : ∀ c, L.u j c = 0#16) :
    (K.hidden L b p j).fin ∧ (K.hidden L b p j).val = 0 := by
  have hz : ∀ (w : Fin F → Fin d → B16), (∀ c, w j c = 0#16) → IsRound 0 (K.lin w b p j) := by
    intro w hw
    have h := M3.gate_exact hK w b p j hsg (fun c => by rw [hw c]; exact zero16_fin) hbf (fun _ => 0)
      (fun c => by rw [hw c, val_zero16, zero_mul]; simp) (fun c => Or.inl rfl) (by simp)
    simpa using h
  have hgr := hz L.g hg0
  have hur := hz L.u hu0
  exact M3.hidden_off hK.toOk2 b p j hgr.fin (Or.inl hgr.zero) hur.fin

/-- the product of a gate entry of a file's layer at a unit's slot and the row at a mark: the unit's, when the row is the normalised
whole numbers where the unit's gate reads and 0 where the veto is not 0 -/
theorem gate_prod_file (us : List (ℕ × SUnit)) (hnd : (us.map (·.1)).Nodup) (vq : ℕ) {d H G m F T : ℕ}
    (j : Fin F) (u : SUnit) (hm : (j.val, u) ∈ us) (hok : u.ok = true) (hgk : (u.gate.map (·.1)).Nodup)
    (hgv0 : ∀ e ∈ u.gate, Cert.fld vq e.1 % 32768 = 0)
    (b : Fin T → Fin d → B16) (p : Fin T) (C : Ctx) (val : ℕ → ℤ)
    (hbg : ∀ c : Fin d, (u.gate.lookup c.val).isSome → (b p c).val = (hN C val c.val : ℝ))
    (hb0 : ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → (b p c).val = 0) (c : Fin d) :
    ((Cert.layerOf (toBlock us) vq d H G m F).g j c).val * (b p c).val =
      ((((u.gate.lookup c.val).getD 0) * hN C val c.val : ℚ) : ℝ) := by
  by_cases hv : Cert.fld vq c.val % 32768 = 0
  · exact prod_lookup _ _ _ _ (layer_gate_val us hnd vq j c u hm hok hgk hv).2 (hbg c)
  · have hl : u.gate.lookup c.val = none := by
      cases hl : u.gate.lookup c.val with
      | none => rfl
      | some x => exact absurd (hgv0 (c.val, x) (lookup_mem_nat _ _ _ hl)) hv
    rw [hb0 c hv, mul_zero, hl]
    simp

/-- the product of an up entry of a file's layer at a unit's slot and the row at a mark: the unit's -/
theorem up_prod_file (us : List (ℕ × SUnit)) (hnd : (us.map (·.1)).Nodup) (vq : ℕ) {d H G m F T : ℕ}
    (j : Fin F) (u : SUnit) (hm : (j.val, u) ∈ us) (hok : u.ok = true) (hupk : (u.up.map (·.1)).Nodup)
    (b : Fin T → Fin d → B16) (p : Fin T) (C : Ctx) (val : ℕ → ℤ)
    (hbu : ∀ c : Fin d, (u.up.lookup c.val).isSome → (b p c).val = (hN C val c.val : ℝ)) (c : Fin d) :
    ((Cert.layerOf (toBlock us) vq d H G m F).u j c).val * (b p c).val =
      ((((u.up.lookup c.val).getD 0) * hN C val c.val : ℚ) : ℝ) :=
  prod_lookup _ _ _ _ (layer_up_val us hnd vq j c u hm hok hupk).2 (hbu c)

end VC
