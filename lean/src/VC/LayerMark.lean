/-
VC.LayerMark: one gate layer of a file at a mark, in bf16 (the gate MLP bridge).  At a mark whose row holds 1 at the anchors, whole
numbers val c 2^-14 (at most 255 in size, squares adding up to at most 2^19) on the other columns outside a set S of small entries,
with the attention part of the layer 0 there (G1): the norm is exact (M1, `norm_mark_row`); the hidden value of every slot is the
exact one of its unit, `unitH` (`slot_hidden`, from VC.UnitHidden: M2 for the called program, the name veto M8 for the others, 0 for an
empty slot); the down entries are the units' own (VC.DownEntries); so the row after the layer is the row before plus the exact sum of
the contributions `SUnit.contrib` of the layer's units (`gate_layer_file`), when these are whole multiples of 2^e within the 24-bit
budget with a small sum, the new entries are representable and no entry is cancelled.
-/
import VC.UnitHidden
import VC.DownEntries
import VC.GateLayer
import VC.TemplateBNorm

open B16 NetSem NetSem2

namespace VC

theorem pow2_zpowR (e : ℤ) : pow2 e = (2 : ℚ) ^ e := by
  unfold pow2
  split_ifs with h
  · have he : e = ((e.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg h).symm
    conv_rhs => rw [he]
    rw [zpow_natCast]
    push_cast
    ring
  · have he : e = -(((-e).toNat : ℕ) : ℤ) := by omega
    conv_rhs => rw [he]
    rw [zpow_neg, zpow_natCast]
    push_cast
    ring

theorem pow2_toReal (e : ℤ) : ((pow2 e : ℚ) : ℝ) = (2:ℝ) ^ e := by
  rw [pow2_zpowR]
  push_cast
  rfl

/-- a sum over the slots of a value of the unit in the slot (0 for an empty slot), slots distinct and below F, is the sum over the
units -/
theorem sum_fin_slots {F : ℕ} {β : Type} (g : β → ℚ) : ∀ (l : List (ℕ × β)), (l.map (·.1)).Nodup → (∀ e ∈ l, e.1 < F) →
    ∑ j : Fin F, ((l.lookup j.val).map g).getD 0 = (l.map fun e => g e.2).sum
  | [], _, _ => by simp
  | (k, x) :: l, hnd, hlt => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := sum_fin_slots g l hnd.2 (fun e' he' => hlt e' (List.mem_cons_of_mem _ he'))
    have hl : l.lookup k = none := by
      cases hlk : l.lookup k with
      | none => rfl
      | some y =>
        exfalso
        apply hnd.1
        exact List.mem_map.mpr ⟨(k, y), lookup_mem_nat l k y hlk, rfl⟩
    have hsplit : ∀ j : Fin F, ((((k, x) :: l).lookup j.val).map g).getD 0 =
        (if j.val = k then g x else 0) + ((l.lookup j.val).map g).getD 0 := by
      intro j
      by_cases hc : j.val = k
      · rw [hc]
        simp [List.lookup, hl]
      · have hb : (j.val == k) = false := beq_eq_false_iff_ne.mpr hc
        simp [List.lookup, hb, hc]
    rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    have hk : k < F := hlt (k, x) List.mem_cons_self
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro c _ hne
      rw [if_neg]
      intro h'
      exact hne (Fin.ext h')
    · intro h'
      exact absurd (Finset.mem_univ _) h'

/-! ## The exact values of a unit at a mark -/

/-- the exact gate sum of a unit against the normalised row at a mark -/
def unitG (C : Ctx) (val : ℕ → ℤ) (u : SUnit) : ℚ := (u.gate.map fun e => e.2 * hN C val e.1).sum

/-- the exact up sum of a unit against the normalised row at a mark -/
def unitU (C : Ctx) (val : ℕ → ℤ) (u : SUnit) : ℚ := (u.up.map fun e => e.2 * hN C val e.1).sum

/-- the exact hidden value of a unit at a mark -/
def unitH (C : Ctx) (val : ℕ → ℤ) (u : SUnit) : ℚ := max (unitG C val u) 0 * unitU C val u

theorem contrib_unitH (C : Ctx) (val : ℕ → ℤ) (u : SUnit) (c : ℕ) :
    SUnit.contrib C.sig C.anchor u val c = ((u.down.lookup c).getD 0) * unitH C val u := by
  show ((u.down.lookup c).getD 0) * max ((u.gate.map fun e => e.2 * hN C val e.1).sum) 0 *
    ((u.up.map fun e => e.2 * hN C val e.1).sum) = _
  unfold unitH unitG unitU
  ring

theorem hN_congr {C C' : Ctx} (ha : C'.anchor = C.anchor) (hs : C'.sig = C.sig) (val : ℕ → ℤ) : hN C' val = hN C val := by
  funext c
  unfold hN
  rw [ha, hs]

/-- what a unit of a file's gate layer satisfies at a mark with the whole numbers val: made by `mkUnit` with the host's anchor and
scale; its name column holds 0 (a unit of another program) or 1 (a unit of the called program, with the bounds of M2); the compiler's
checks (bf16 entries, distinct columns below d, gate columns where the veto is 0, the 24-bit budgets of gate and up) -/
structure UnitOK (C : Ctx) (val : ℕ → ℤ) (d vq : ℕ) (u : SUnit) : Prop where
  made : ∃ (Cu : Ctx) (gL uL : Lin) (down : List (ℕ × ℚ)), mkUnit Cu gL uL down = .ok u ∧ FormOK Cu gL ∧ FormOK Cu uL ∧
    Cu.nameCol ≠ Cu.anchor ∧ Cu.constCol ≠ Cu.anchor ∧ Cu.nameExp = CODE_EXP ∧ Cu.anchor = C.anchor ∧ Cu.sig = C.sig ∧
    val Cu.constCol = 1 ∧ (val Cu.nameCol = 0 ∨ (val Cu.nameCol = 1 ∧ gL.eval val ≤ 256 ∧
      (∃ (mb : ℤ) (tb : ℕ), uL.eval val = mb * 2 ^ tb ∧ |mb| ≤ 256 ∧ tb ≤ 100) ∧
      (0 < gL.eval val → ∃ (mm : ℤ) (t : ℕ), gL.eval val * uL.eval val = mm * 2 ^ t ∧ |mm| ≤ 256 ∧ t ≤ 100)))
  ok : u.ok = true
  gk : (u.gate.map (·.1)).Nodup
  uk : (u.up.map (·.1)).Nodup
  gc : ∀ e ∈ u.gate, e.1 < d ∧ Cert.fld vq e.1 % 32768 = 0
  uc : ∀ e ∈ u.up, e.1 < d
  budG : (u.gate.map fun e => |e.2 * hN C val e.1|).sum ≤ 2 ^ 31
  budU : (u.up.map fun e => |e.2 * hN C val e.1|).sum ≤ 2 ^ 24

/-- **the hidden value of every slot of a file's gate layer at a mark**: the exact hidden value of its unit (0 for an empty slot), a
whole number -/
theorem slot_hidden {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {d H G m F T : ℕ} (hsg : Sh2 Ws (Fin F) (Fin d))
    (us : List (ℕ × SUnit)) (hnd : (us.map (·.1)).Nodup) (vq : ℕ)
    (hgf : ∀ j c, ((Cert.layerOf (toBlock us) vq d H G m F).g j c).fin)
    (huf : ∀ j c, ((Cert.layerOf (toBlock us) vq d H G m F).u j c).fin)
    (b : Fin T → Fin d → B16) (p : Fin T) (hbf : ∀ c, (b p c).fin)
    (hnG : ∀ j c, ((Cert.layerOf (toBlock us) vq d H G m F).g j c).val * (b p c).val ≠ 0 →
      Nrm ((Cert.layerOf (toBlock us) vq d H G m F).g j c) ∧ Nrm (b p c))
    (hnU : ∀ j c, ((Cert.layerOf (toBlock us) vq d H G m F).u j c).val * (b p c).val ≠ 0 →
      Nrm ((Cert.layerOf (toBlock us) vq d H G m F).u j c) ∧ Nrm (b p c))
    (C : Ctx) (val : ℕ → ℤ) (hrange : ∀ c, |val c| ≤ 255)
    (hu : ∀ ju ∈ us, UnitOK C val d vq ju.2)
    (hbN : ∀ ju ∈ us, ∀ c : Fin d, ((ju.2.gate.lookup c.val).isSome ∨ (ju.2.up.lookup c.val).isSome) →
      (b p c).val = (hN C val c.val : ℝ))
    (hb0 : ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → (b p c).val = 0) (j : Fin F) :
    (K.hidden (Cert.layerOf (toBlock us) vq d H G m F) b p j).fin ∧
      (K.hidden (Cert.layerOf (toBlock us) vq d H G m F) b p j).val =
        ((((us.lookup j.val).map (unitH C val)).getD 0 : ℚ) : ℝ) ∧
      ∃ k : ℤ, (K.hidden (Cert.layerOf (toBlock us) vq d H G m F) b p j).val = k := by
  cases hl : us.lookup j.val with
  | none =>
    obtain ⟨hg0, hu0, -⟩ := layer_empty (d := d) (H := H) (G := G) (m := m) us vq j (lookup_none_nat us j.val hl)
    obtain ⟨h1, h2⟩ := slot_hidden_empty hK hsg b p j hbf hg0 hu0
    refine ⟨h1, ?_, 0, ?_⟩
    · rw [h2]
      simp
    · rw [h2]
      simp
  | some u =>
    have hm : (j.val, u) ∈ us := lookup_mem_nat us j.val u hl
    obtain ⟨⟨Cu, gL, uL, down, hmk, hg, hup, hna, hca, hnexp, hCa, hCs, hconst, hname⟩, hok, hgk, hupk, hgc, huc,
      hbudG, hbudU⟩ := hu (j.val, u) hm
    have hNe : hN Cu val = hN C val := hN_congr hCa hCs val
    have hgv := gate_prod_file (H := H) (G := G) (m := m) us hnd vq j u hm hok hgk (fun e he => (hgc e he).2) b p Cu val
      (fun c hc => by rw [hNe]; exact hbN (j.val, u) hm c (Or.inl hc)) hb0
    have huv := up_prod_file (H := H) (G := G) (m := m) us hnd vq j u hm hok hupk b p Cu val
      (fun c hc => by rw [hNe]; exact hbN (j.val, u) hm c (Or.inr hc))
    have hrange' : ∀ c, c ≠ Cu.anchor → |val c| ≤ 255 := fun c _ => hrange c
    rcases hname with h0 | ⟨h1, hn256, hbuR, hprod⟩
    · obtain ⟨hf, hv⟩ := unit_hidden_vetoed hK hsg b p j (hgf j) (huf j) hbf Cu val gL uL down u hmk hg hup hna hca hnexp
        hrange' h0 hconst hgk hupk (fun e he => (hgc e he).1) huc hgv huv (hnG j) (hnU j)
        (by rw [hNe]; exact hbudG) (by rw [hNe]; exact hbudU)
      have hveto := name_veto Cu gL uL down u hmk val hrange' hna hca h0 hconst
      rw [hNe] at hveto
      have hH : unitH C val u = 0 := by
        unfold unitH
        rw [max_eq_right (by unfold unitG; linarith), zero_mul]
      refine ⟨hf, ?_, 0, ?_⟩
      · rw [hv]
        show (0:ℝ) = ((unitH C val u : ℚ) : ℝ)
        rw [hH, Rat.cast_zero]
      · rw [hv]
        simp
    · obtain ⟨hf, hv⟩ := unit_hidden_called hK hsg b p j (hgf j) (huf j) hbf Cu val gL uL down u hmk hg hup hna hca hnexp
        h1 hconst hgk hupk (fun e he => (hgc e he).1) huc hgv huv (hnG j) (hnU j)
        (by rw [hNe]; exact hbudG) (by rw [hNe]; exact hbudU) hn256 hbuR hprod
      obtain ⟨hrowG, hrowU, -⟩ := mkUnit_rows Cu val gL uL down u hmk hg.1 hup.1 hna hca hnexp h1 hconst
      rw [hNe] at hrowG hrowU
      have e2 : max (128 * (gL.eval val : ℚ)) 0 = 128 * max (gL.eval val : ℚ) 0 := by
        rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 128), mul_zero]
      have hH : unitH C val u = ((128 * max (gL.eval val) 0 * uL.eval val : ℤ) : ℚ) := by
        unfold unitH unitG unitU
        rw [hrowG, hrowU, e2]
        first
          | (push_cast; ring)
          | push_cast
          | norm_cast
      refine ⟨hf, ?_, 128 * max (gL.eval val) 0 * uL.eval val, hv⟩
      rw [hv]
      show _ = ((unitH C val u : ℚ) : ℝ)
      rw [hH, Rat.cast_intCast]

/-! ## The norm at a mark -/

/-- the entries of a mark row are at most 1 in size -/
theorem mark_row_le {T d : ℕ} (x : Fin T → Fin d → B16) (p : Fin T) (anchors S : Finset (Fin d)) (val : ℕ → ℤ)
    (σ : Fin d → ℝ) (ha : ∀ a ∈ anchors, x p a = Cert.bv 16256)
    (hc : ∀ c, c ∉ anchors → c ∉ S → (x p c).fin ∧ (x p c).val = (val c.val : ℝ) * (2:ℝ) ^ (-14:ℤ))
    (hrange : ∀ c, |val c| ≤ 255)
    (hs : ∀ c ∈ S, (x p c).fin ∧ |(x p c).val| ≤ σ c) (hσ : ∑ c ∈ S, σ c ^ 2 ≤ (2:ℝ) ^ (-20:ℤ)) (c : Fin d) :
    (x p c).fin ∧ |(x p c).val| ≤ 1 := by
  by_cases hA : c ∈ anchors
  · rw [ha c hA]
    refine ⟨Cert.bv_one.1, ?_⟩
    rw [Cert.bv_one.2]
    norm_num
  · by_cases hS : c ∈ S
    · refine ⟨(hs c hS).1, ?_⟩
      have h1 : σ c ^ 2 ≤ ∑ c ∈ S, σ c ^ 2 := Finset.single_le_sum (fun i _ => sq_nonneg (σ i)) hS
      have h2 : (2:ℝ) ^ (-20:ℤ) ≤ 1 := by norm_num
      have h3 : σ c ^ 2 ≤ 1 := by linarith
      have h4 : σ c ≤ 1 := by nlinarith
      exact (hs c hS).2.trans h4
    · obtain ⟨h1, h2⟩ := hc c hA hS
      refine ⟨h1, ?_⟩
      rw [h2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-14:ℤ))]
      have h3 : |(val c.val : ℝ)| ≤ 255 := by exact_mod_cast hrange c.val
      have h4 : (2:ℝ) ^ (-14:ℤ) = 1 / 16384 := by norm_num
      rw [h4]
      linarith

/-- **the norm at a mark** (M1 with the norm weights 1): 2^sig at every anchor, val c 2^(sig-14) on the other columns outside S -/
theorem norm_mark_row {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) {d : ℕ} (hd : Sz2 Ns d) {T : ℕ}
    (x : Fin T → Fin d → B16) (p : Fin T) (w : Fin d → B16) (hw : ∀ c, w c = Cert.bv 16256)
    (anchors S : Finset (Fin d)) (sig : ℕ) (hscale : d = anchors.card * 4 ^ sig) (hsig : sig ≤ 5)
    (val : ℕ → ℤ) (σ : Fin d → ℝ) (ha : ∀ a ∈ anchors, x p a = Cert.bv 16256) (haS : ∀ a ∈ anchors, a ∉ S)
    (hc : ∀ c, c ∉ anchors → c ∉ S → (x p c).fin ∧ (x p c).val = (val c.val : ℝ) * (2:ℝ) ^ (-14:ℤ))
    (hrange : ∀ c, |val c| ≤ 255) (hz2 : ∑ c : Fin d, (val c.val) ^ 2 ≤ 2 ^ 19)
    (hs : ∀ c ∈ S, (x p c).fin ∧ |(x p c).val| ≤ σ c) (hσ : ∑ c ∈ S, σ c ^ 2 ≤ (2:ℝ) ^ (-20:ℤ)) :
    (∀ c, (K.norm w x p c).fin) ∧ (∀ a ∈ anchors, (K.norm w x p a).val = (2:ℝ) ^ (sig : ℤ)) ∧
      ∀ c, c ∉ anchors → c ∉ S → (K.norm w x p c).val = (val c.val : ℝ) * (2:ℝ) ^ ((sig : ℤ) - 14) := by
  have hle := mark_row_le x p anchors S val σ ha hc hrange hs hσ
  have hn : Sz2 Ns (Fintype.card (Fin d)) := by rw [Fintype.card_fin]; exact hd
  have hpos : 0 < eps := by rw [heps]; norm_num
  have hone : ∀ c, (K.norm w x p c).fin ∧ (K.norm w x p c).val = (K.rms x p c).val := fun c => by
    obtain ⟨h1, h2, -⟩ := norm_one2 hK.toOk2 hpos w x p c (by rw [hw c]; exact Cert.bv_one) (fun c => (hle c).1)
      (fun c => (hle c).2.trans (by norm_num)) hn
    exact ⟨h1, h2⟩
  obtain ⟨hA, hC⟩ := TB.norm_at_mark' hK heps hd x p anchors S sig hscale hsig (fun c => val c.val) σ ha haS hc
    (fun c => hrange c.val) hz2 hs hσ
  refine ⟨fun c => (hone c).1, fun a h => ?_, fun c h1 h2 => ?_⟩
  · rw [(hone a).2, (hA a h).2]
  · rw [(hone c).2, (hC c h1 h2).2]

/-! ## The entries of a unit are 0 or normal numbers -/

/-- an exact value that is a bf16 number (`qOk`) is 0 or a normal number -/
theorem qOk_nrm (x : ℚ) (h : qOk x = true) : Nrm (Cert.bv (qBits x)) := by
  unfold Nrm
  rw [(qBits_val x h).2]
  by_cases hx : x = 0
  · left
    rw [hx]
    simp
  · right
    have h' : x.den = 2 ^ Nat.log2 x.den ∧ Cert.encOk x.num (-(Nat.log2 x.den : ℤ)) = true := by
      unfold qOk at h
      simp only [Bool.or_eq_true, beq_iff_eq, hx, false_or, Bool.and_eq_true] at h
      exact ⟨h.1, h.2⟩
    have hn0 : x.num ≠ 0 := Rat.num_ne_zero.mpr hx
    have hna : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn0
    have he : 1 ≤ (Nat.log2 x.num.natAbs : ℤ) + (-(Nat.log2 x.den : ℤ)) + 127 := by
      have h2 := h'.2
      unfold Cert.encOk at h2
      simp only [Bool.or_eq_true, beq_iff_eq, hn0, false_or, Bool.and_eq_true, decide_eq_true_eq] at h2
      exact h2.1.1
    have hlow : (2:ℝ) ^ (Nat.log2 x.num.natAbs) ≤ (x.num.natAbs : ℝ) := by
      exact_mod_cast (Cert.log2_bounds hna).1
    have hden : ((x.den : ℕ) : ℝ) = (2:ℝ) ^ (Nat.log2 x.den) := by
      have h3 := h'.1
      exact_mod_cast h3
    have habs : |(x.num : ℝ)| = (x.num.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [Rat.cast_def, abs_div, hden, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (Nat.log2 x.den)), habs,
      le_div_iff₀ (by positivity)]
    calc (2:ℝ) ^ (-126:ℤ) * (2:ℝ) ^ (Nat.log2 x.den) = (2:ℝ) ^ ((-126:ℤ) + (Nat.log2 x.den : ℤ)) := by
          rw [zpow_add₀ two_ne_zero, zpow_natCast]
      _ ≤ (2:ℝ) ^ ((Nat.log2 x.num.natAbs : ℕ) : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = (2:ℝ) ^ (Nat.log2 x.num.natAbs) := zpow_natCast _ _
      _ ≤ (x.num.natAbs : ℝ) := hlow

theorem layer_gate_nrm (us : List (ℕ × SUnit)) (hnd : (us.map (·.1)).Nodup) (vq : ℕ) {d H G m F : ℕ}
    (j : Fin F) (c : Fin d) (u : SUnit) (hm : (j.val, u) ∈ us) (hok : u.ok = true) (hkeys : (u.gate.map (·.1)).Nodup)
    (hv : Cert.fld vq c.val % 32768 = 0) : Nrm ((Cert.layerOf (toBlock us) vq d H G m F).g j c) := by
  show Nrm (Cert.bv (Cert.entryBits (toBlock us).g vq j.val c.val))
  rw [gate_entryBits us hnd vq j.val u hm c.val, if_pos hv, restAt_rowOf u.gate hkeys c.val]
  exact qOk_nrm _ (qOk_lookup u.gate (SUnit.ok_gate hok) c.val)

theorem layer_up_nrm (us : List (ℕ × SUnit)) (hnd : (us.map (·.1)).Nodup) (vq : ℕ) {d H G m F : ℕ}
    (j : Fin F) (c : Fin d) (u : SUnit) (hm : (j.val, u) ∈ us) (hok : u.ok = true) (hkeys : (u.up.map (·.1)).Nodup) :
    Nrm ((Cert.layerOf (toBlock us) vq d H G m F).u j c) := by
  show Nrm (Cert.bv (Cert.entryBits (toBlock us).u vq j.val c.val))
  rw [up_entryBits us hnd vq j.val u hm c.val, restAt_rowOf u.up hkeys c.val]
  exact qOk_nrm _ (qOk_lookup u.up (SUnit.ok_up hok) c.val)

theorem layer_dn_nrm (us : List (ℕ × SUnit)) (hnd : (us.map (·.1)).Nodup) (vq : ℕ) {d H G m F : ℕ}
    (c : Fin d) (j : Fin F) (u : SUnit) (hm : (j.val, u) ∈ us) (hok : u.ok = true) :
    Nrm ((Cert.layerOf (toBlock us) vq d H G m F).dn c j) := by
  show Nrm (Cert.bv (Cert.entryBits (toBlock us).dn vq c.val j.val))
  rw [dn_entryBits us hnd vq j.val u hm c.val]
  exact qOk_nrm _ (qOk_lookup u.down (SUnit.ok_down hok) c.val)

theorem nrm_zero16 : Nrm (0#16) := Or.inl val_zero16

/-! ## One gate layer at a mark -/

/-- **one gate layer of a file at a mark, in bf16**: the row after the layer is the row before plus the exact sum of the
contributions of the layer's units, entry by entry, and stays +0 or nonzero -/
theorem gate_layer_file {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) {d H G m F : ℕ} (hd : Sz2 Ns d)
    (hsg : Sh2 Ws (Fin F) (Fin d)) (hsd : Sh2 Ws (Fin d) (Fin F)) (grp : Fin H → Fin G)
    (us : List (ℕ × SUnit)) (hnd : (us.map (·.1)).Nodup) (hF : ∀ ju ∈ us, ju.1 < F) (vq : ℕ)
    (hgf : ∀ j c, ((Cert.layerOf (toBlock us) vq d H G m F).g j c).fin)
    (huf : ∀ j c, ((Cert.layerOf (toBlock us) vq d H G m F).u j c).fin)
    (hdf : ∀ c j, ((Cert.layerOf (toBlock us) vq d H G m F).dn c j).fin)
    {T : ℕ} (x : Fin T → Fin d → B16) (p : Fin T)
    (hattn : ∀ c, (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x p c).fin ∧
      (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x p c).val = 0)
    (anchors S : Finset (Fin d)) (sig : ℕ) (hscale : d = anchors.card * 4 ^ sig) (hsig : sig ≤ 5)
    (σ : Fin d → ℝ) (C : Ctx) (val : ℕ → ℤ) (a0 : Fin d) (ha0 : a0 ∈ anchors) (hCa : a0.val = C.anchor)
    (hCs : C.sig = sig)
    (ha : ∀ a ∈ anchors, x p a = Cert.bv 16256) (haS : ∀ a ∈ anchors, a ∉ S)
    (hc : ∀ c, c ∉ anchors → c ∉ S → (x p c).fin ∧ (x p c).val = (val c.val : ℝ) * (2:ℝ) ^ (-14:ℤ))
    (hpz : ∀ c, PZ (x p c)) (hrange : ∀ c, |val c| ≤ 255) (hz2 : ∑ c : Fin d, (val c.val) ^ 2 ≤ 2 ^ 19)
    (hs : ∀ c ∈ S, (x p c).fin ∧ |(x p c).val| ≤ σ c) (hσ : ∑ c ∈ S, σ c ^ 2 ≤ (2:ℝ) ^ (-20:ℤ))
    (hu : ∀ ju ∈ us, UnitOK C val d vq ju.2)
    (hreads : ∀ ju ∈ us, ∀ c : Fin d, ((ju.2.gate.lookup c.val).isSome ∨ (ju.2.up.lookup c.val).isSome) →
      c = a0 ∨ (c ∉ anchors ∧ c ∉ S))
    (hv0 : ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → c ∉ anchors ∧ c ∉ S ∧ val c.val = 0)
    (e : ℤ) (he : -126 ≤ e) (he2 : e ≤ 90)
    (hint : ∀ ju ∈ us, ∀ c : Fin d, ∃ z : ℤ, SUnit.contrib C.sig C.anchor ju.2 val c.val = z * pow2 e)
    (hsz : ∀ c : Fin d, (us.map fun ju => |SUnit.contrib C.sig C.anchor ju.2 val c.val|).sum ≤ 2 ^ 24 * pow2 e)
    (hrep : ∀ c : Fin d, |(us.map fun ju => SUnit.contrib C.sig C.anchor ju.2 val c.val).sum| ≤ 256 * pow2 e)
    (hnew : ∀ c, ∃ b : B16, b.fin ∧
      b.val = (x p c).val + (((us.map fun ju => SUnit.contrib C.sig C.anchor ju.2 val c.val).sum : ℚ) : ℝ) ∧
      |b.val| ≤ (2:ℝ) ^ (120:ℤ))
    (hcancel : ∀ c, (x p c).val + (((us.map fun ju => SUnit.contrib C.sig C.anchor ju.2 val c.val).sum : ℚ) : ℝ) = 0 →
      x p c = 0#16 ∧ (us.map fun ju => SUnit.contrib C.sig C.anchor ju.2 val c.val).sum = 0) :
    ∀ c, (K.layer grp (Cert.layerOf (toBlock us) vq d H G m F) x p c).fin ∧
      (K.layer grp (Cert.layerOf (toBlock us) vq d H G m F) x p c).val =
        (x p c).val + (((us.map fun ju => SUnit.contrib C.sig C.anchor ju.2 val c.val).sum : ℚ) : ℝ) ∧
      PZ (K.layer grp (Cert.layerOf (toBlock us) vq d H G m F) x p c) := by
  -- the row of the mark: entries at most 1
  have hle := mark_row_le x p anchors S val σ ha hc hrange hs hσ
  -- after the attention: the same row, bit for bit
  have hres : ∀ c, K.res x (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x) p c = x p c := by
    intro c
    rcases hpz c with h0 | h0
    · rw [M3.res_pz hK.toOk2 x _ p c h0 (hattn c).1 (hattn c).2, h0]
    · obtain ⟨h1, h2⟩ := M3.res_exact hK.toOk2 x (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x) p c
        (hle c).1 (hattn c).1 (hle c).1 (by rw [(hattn c).2, add_zero]) ((hle c).2.trans (by norm_num))
      exact B16.val_inj h2 (by rw [h2]; exact h0)
  -- the norm: exact (M1)
  obtain ⟨hbf, hbA, hbC⟩ := norm_mark_row hK heps hd
    (K.res x (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x)) p
    (Cert.layerOf (toBlock us) vq d H G m F).n2 (fun _ => rfl) anchors S sig hscale hsig val σ
    (fun a h => by rw [hres]; exact ha a h) haS (fun c h1 h2 => by rw [hres]; exact hc c h1 h2) hrange hz2
    (fun c h => by rw [hres]; exact hs c h) hσ
  -- the normalised row where the units read
  have hbN : ∀ ju ∈ us, ∀ c : Fin d, ((ju.2.gate.lookup c.val).isSome ∨ (ju.2.up.lookup c.val).isSome) →
      (K.norm (Cert.layerOf (toBlock us) vq d H G m F).n2
        (K.res x (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x)) p c).val = (hN C val c.val : ℝ) := by
    intro ju hju c hrd
    rcases hreads ju hju c hrd with h | ⟨h1, h2⟩
    · rw [h, hbA a0 ha0]
      unfold hN
      rw [if_pos hCa, pow2_toReal, hCs]
    · rw [hbC c h1 h2]
      have hne : c.val ≠ C.anchor := by
        intro h
        apply h1
        rw [show c = a0 from Fin.ext (h.trans hCa.symm)]
        exact ha0
      unfold hN
      rw [if_neg hne]
      push_cast
      rw [pow2_toReal, hCs]
  -- zero where the veto is not 0
  have hb0 : ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 →
      (K.norm (Cert.layerOf (toBlock us) vq d H G m F).n2
        (K.res x (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x)) p c).val = 0 := by
    intro c hc0
    obtain ⟨h1, h2, h3⟩ := hv0 c hc0
    rw [hbC c h1 h2, h3]
    simp
  -- normal outside S
  have hNb : ∀ c, c ∉ S → Nrm (K.norm (Cert.layerOf (toBlock us) vq d H G m F).n2
      (K.res x (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x)) p c) := by
    intro c hcS
    unfold Nrm
    by_cases hcA : c ∈ anchors
    · right
      rw [hbA c hcA, abs_of_pos (by positivity)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · rw [hbC c hcA hcS]
      by_cases hv : val c.val = 0
      · left
        rw [hv]
        simp
      · right
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ ((sig:ℤ) - 14))]
        have h1 : (1:ℝ) ≤ |(val c.val : ℝ)| := by exact_mod_cast Int.one_le_abs hv
        have h2 : (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ ((sig:ℤ) - 14) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h3 : (0:ℝ) ≤ (2:ℝ) ^ ((sig:ℤ) - 14) := by positivity
        nlinarith
  -- the products that are not 0 are of normal numbers
  have hnG : ∀ (j : Fin F) (c : Fin d), ((Cert.layerOf (toBlock us) vq d H G m F).g j c).val *
      (K.norm (Cert.layerOf (toBlock us) vq d H G m F).n2
        (K.res x (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x)) p c).val ≠ 0 →
      Nrm ((Cert.layerOf (toBlock us) vq d H G m F).g j c) ∧ Nrm (K.norm (Cert.layerOf (toBlock us) vq d H G m F).n2
        (K.res x (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x)) p c) := by
    intro j c hne
    have hcS : c ∉ S := by
      intro hcS
      apply hne
      cases hl : us.lookup j.val with
      | none =>
        rw [(layer_empty (d := d) (H := H) (G := G) (m := m) us vq j (lookup_none_nat us j.val hl)).1 c, val_zero16,
          zero_mul]
      | some u =>
        have hm := lookup_mem_nat us j.val u hl
        have hU := hu (j.val, u) hm
        rw [gate_prod_file (H := H) (G := G) (m := m) us hnd vq j u hm hU.ok hU.gk (fun e he => (hU.gc e he).2) _ p C val
          (fun c' hc' => hbN (j.val, u) hm c' (Or.inl hc')) hb0 c]
        have hnone : u.gate.lookup c.val = none := by
          cases hg : u.gate.lookup c.val with
          | none => rfl
          | some y =>
            exfalso
            rcases hreads (j.val, u) hm c (Or.inl (by simp [hg])) with h | ⟨_, h⟩
            · exact haS a0 ha0 (h ▸ hcS)
            · exact h hcS
        rw [hnone]
        simp
    refine ⟨?_, hNb c hcS⟩
    cases hl : us.lookup j.val with
    | none =>
      rw [(layer_empty (d := d) (H := H) (G := G) (m := m) us vq j (lookup_none_nat us j.val hl)).1 c]
      exact nrm_zero16
    | some u =>
      have hm := lookup_mem_nat us j.val u hl
      have hU := hu (j.val, u) hm
      by_cases hv : Cert.fld vq c.val % 32768 = 0
      · exact layer_gate_nrm us hnd vq j c u hm hU.ok hU.gk hv
      · exfalso
        apply hne
        rw [hb0 c hv, mul_zero]
  have hnU : ∀ (j : Fin F) (c : Fin d), ((Cert.layerOf (toBlock us) vq d H G m F).u j c).val *
      (K.norm (Cert.layerOf (toBlock us) vq d H G m F).n2
        (K.res x (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x)) p c).val ≠ 0 →
      Nrm ((Cert.layerOf (toBlock us) vq d H G m F).u j c) ∧ Nrm (K.norm (Cert.layerOf (toBlock us) vq d H G m F).n2
        (K.res x (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x)) p c) := by
    intro j c hne
    have hcS : c ∉ S := by
      intro hcS
      apply hne
      cases hl : us.lookup j.val with
      | none =>
        rw [(layer_empty (d := d) (H := H) (G := G) (m := m) us vq j (lookup_none_nat us j.val hl)).2.1 c, val_zero16,
          zero_mul]
      | some u =>
        have hm := lookup_mem_nat us j.val u hl
        have hU := hu (j.val, u) hm
        rw [up_prod_file (H := H) (G := G) (m := m) us hnd vq j u hm hU.ok hU.uk _ p C val
          (fun c' hc' => hbN (j.val, u) hm c' (Or.inr hc')) c]
        have hnone : u.up.lookup c.val = none := by
          cases hg : u.up.lookup c.val with
          | none => rfl
          | some y =>
            exfalso
            rcases hreads (j.val, u) hm c (Or.inr (by simp [hg])) with h | ⟨_, h⟩
            · exact haS a0 ha0 (h ▸ hcS)
            · exact h hcS
        rw [hnone]
        simp
    refine ⟨?_, hNb c hcS⟩
    cases hl : us.lookup j.val with
    | none =>
      rw [(layer_empty (d := d) (H := H) (G := G) (m := m) us vq j (lookup_none_nat us j.val hl)).2.1 c]
      exact nrm_zero16
    | some u =>
      have hm := lookup_mem_nat us j.val u hl
      exact layer_up_nrm us hnd vq j c u hm (hu (j.val, u) hm).ok (hu (j.val, u) hm).uk
  -- the hidden values of the slots
  have hh := slot_hidden hK hsg us hnd vq hgf huf _ p hbf hnG hnU C val hrange hu hbN hb0
  obtain ⟨hv, hhv⟩ : ∃ hv : Fin F → ℝ, ∀ j, hv j = ((((us.lookup j.val).map (unitH C val)).getD 0 : ℚ) : ℝ) :=
    ⟨_, fun _ => rfl⟩
  -- the down products: whole multiples of 2^e
  have hz' : ∀ (c : Fin d) (j : Fin F), ∃ z : ℤ,
      ((us.lookup j.val).map fun u => SUnit.contrib C.sig C.anchor u val c.val).getD 0 = z * pow2 e := by
    intro c j
    cases hl : us.lookup j.val with
    | none => exact ⟨0, by simp⟩
    | some u =>
      obtain ⟨z, hz⟩ := hint (j.val, u) (lookup_mem_nat us j.val u hl) c
      exact ⟨z, by simpa using hz⟩
  choose zd hzd using hz'
  have hzd0 : ∀ (c : Fin d) (j : Fin F), us.lookup j.val = none → zd c j = 0 := by
    intro c j hl
    have h2 := hzd c j
    rw [hl] at h2
    have h3 : (zd c j : ℚ) * pow2 e = 0 := by simpa using h2.symm
    have h4 : (zd c j : ℚ) = 0 := (mul_eq_zero.mp h3).resolve_right (pow2_ne e)
    exact_mod_cast h4
  have hsum : ∀ c : Fin d, ((∑ j : Fin F, zd c j : ℤ) : ℚ) * pow2 e =
      (us.map fun ju => SUnit.contrib C.sig C.anchor ju.2 val c.val).sum := by
    intro c
    rw [Int.cast_sum, Finset.sum_mul, ← Finset.sum_congr rfl (fun j _ => hzd c j)]
    exact sum_fin_slots (fun u => SUnit.contrib C.sig C.anchor u val c.val) us hnd hF
  have hsumA : ∀ c : Fin d, ((∑ j : Fin F, |zd c j| : ℤ) : ℚ) * pow2 e =
      (us.map fun ju => |SUnit.contrib C.sig C.anchor ju.2 val c.val|).sum := by
    intro c
    have h1 : ∀ j : Fin F, ((|zd c j| : ℤ) : ℚ) * pow2 e =
        ((us.lookup j.val).map fun u => |SUnit.contrib C.sig C.anchor u val c.val|).getD 0 := by
      intro j
      cases hl : us.lookup j.val with
      | none =>
        rw [hzd0 c j hl]
        simp
      | some u =>
        have h2 := hzd c j
        rw [hl] at h2
        show _ = |SUnit.contrib C.sig C.anchor u val c.val|
        have h3 : SUnit.contrib C.sig C.anchor u val c.val = (zd c j : ℚ) * pow2 e := h2
        rw [h3, abs_mul, abs_of_pos (pow2_pos e), Int.cast_abs]
    rw [Int.cast_sum, Finset.sum_mul, Finset.sum_congr rfl (fun j _ => h1 j)]
    exact sum_fin_slots (fun u => |SUnit.contrib C.sig C.anchor u val c.val|) us hnd hF
  have hreal : ∀ c : Fin d, ((∑ j : Fin F, zd c j : ℤ) : ℝ) * (2:ℝ) ^ e =
      (((us.map fun ju => SUnit.contrib C.sig C.anchor ju.2 val c.val).sum : ℚ) : ℝ) := by
    intro c
    rw [← hsum c, Rat.cast_mul, pow2_toReal, Rat.cast_intCast]
  -- the down entries times the hidden values
  have hzd' : ∀ (c : Fin d) (j : Fin F), ((Cert.layerOf (toBlock us) vq d H G m F).dn c j).val * hv j =
      (zd c j : ℝ) * (2:ℝ) ^ e := by
    intro c j
    rw [hhv j]
    cases hl : us.lookup j.val with
    | none =>
      rw [(layer_empty (d := d) (H := H) (G := G) (m := m) us vq j (lookup_none_nat us j.val hl)).2.2 c, val_zero16,
        zero_mul, hzd0 c j hl]
      simp
    | some u =>
      have hm := lookup_mem_nat us j.val u hl
      rw [(layer_dn_val us hnd vq c j u hm (hu (j.val, u) hm).ok).2]
      show (((u.down.lookup c.val).getD 0 : ℚ) : ℝ) * ((unitH C val u : ℚ) : ℝ) = _
      have h2 := hzd c j
      rw [hl] at h2
      have h3 : SUnit.contrib C.sig C.anchor u val c.val = (zd c j : ℚ) * pow2 e := h2
      rw [contrib_unitH] at h3
      rw [← Rat.cast_mul, h3, Rat.cast_mul, pow2_toReal, Rat.cast_intCast]
  have hnrm : ∀ (c : Fin d) (j : Fin F), zd c j = 0 ∨ (Nrm ((Cert.layerOf (toBlock us) vq d H G m F).dn c j) ∧
      Nrm (K.hidden (Cert.layerOf (toBlock us) vq d H G m F) (K.norm (Cert.layerOf (toBlock us) vq d H G m F).n2
        (K.res x (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x))) p j)) := by
    intro c j
    right
    refine ⟨?_, ?_⟩
    · cases hl : us.lookup j.val with
      | none =>
        rw [(layer_empty (d := d) (H := H) (G := G) (m := m) us vq j (lookup_none_nat us j.val hl)).2.2 c]
        exact nrm_zero16
      | some u =>
        have hm := lookup_mem_nat us j.val u hl
        exact layer_dn_nrm us hnd vq c j u hm (hu (j.val, u) hm).ok
    obtain ⟨k, hk⟩ := (hh j).2.2
    unfold Nrm
    rw [hk]
    by_cases hk0 : k = 0
    · left
      rw [hk0]
      simp
    · right
      have h1 : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h2 : (2:ℝ) ^ (-126:ℤ) ≤ 1 := by norm_num
      linarith
  have hsz' : ∀ c : Fin d, ∑ j : Fin F, |zd c j| ≤ 2 ^ 24 := by
    intro c
    have h2 := hsz c
    rw [← hsumA c] at h2
    have h3 : ((∑ j : Fin F, |zd c j| : ℤ) : ℚ) ≤ 2 ^ 24 := le_of_mul_le_mul_right h2 (pow2_pos e)
    exact_mod_cast h3
  have hrep' : ∀ c : Fin d, |∑ j : Fin F, zd c j| ≤ 256 := by
    intro c
    have h2 := hrep c
    rw [← hsum c, abs_mul, abs_of_pos (pow2_pos e)] at h2
    have h3 : |((∑ j : Fin F, zd c j : ℤ) : ℚ)| ≤ 256 := le_of_mul_le_mul_right h2 (pow2_pos e)
    exact_mod_cast h3
  have hnew' : ∀ c : Fin d, ∃ b : B16, b.fin ∧ b.val = (x p c).val + ((∑ j : Fin F, zd c j : ℤ) : ℝ) * (2:ℝ) ^ e ∧
      |b.val| ≤ (2:ℝ) ^ (120:ℤ) := by
    intro c
    obtain ⟨b, hb1, hb2, hb3⟩ := hnew c
    exact ⟨b, hb1, by rw [hb2, hreal c], hb3⟩
  have hcancel' : ∀ c : Fin d, (x p c).val + ((∑ j : Fin F, zd c j : ℤ) : ℝ) * (2:ℝ) ^ e = 0 →
      x p c = 0#16 ∧ ∑ j : Fin F, zd c j = 0 := by
    intro c h0
    rw [hreal c] at h0
    obtain ⟨hx0, hs0⟩ := hcancel c h0
    refine ⟨hx0, ?_⟩
    have h1 := hsum c
    rw [hs0] at h1
    have h2 : ((∑ j : Fin F, zd c j : ℤ) : ℚ) = 0 := (mul_eq_zero.mp h1).resolve_right (pow2_ne e)
    exact_mod_cast h2
  -- one gate layer at a mark
  have hmain := gate_layer_mark hK grp hsd hdf x p hattn (fun c => ⟨(hle c).1, (hle c).2.trans (by norm_num)⟩) hpz hv
    (fun j => ⟨(hh j).1, by rw [(hh j).2.1, hhv j]⟩) e he he2 zd hzd' hnrm hsz' hrep' hnew' hcancel'
  intro c
  obtain ⟨h1, h2, h3⟩ := hmain c
  exact ⟨h1, by rw [h2, hreal c], h3⟩

end VC
