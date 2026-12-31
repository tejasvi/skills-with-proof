/-
VC.MarkHidden: the hidden values of every slot of a file's gate layer at a mark (the first half of `gate_layer_file`, for any use of
the layer's MLP): the row after the attention is the row (attention 0), the norm is exact (M1), and every slot's hidden value is the
exact one of its unit, a whole number (`mark_hidden_all`).
-/
import VC.LayerMark

open B16 NetSem NetSem2

namespace VC

/-- **the hidden values of every slot of a file's gate layer at a mark** -/
theorem mark_hidden_all {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) {d H G m F : ℕ} (hd : Sz2 Ns d)
    (hsg : Sh2 Ws (Fin F) (Fin d)) (grp : Fin H → Fin G)
    (us : List (ℕ × SUnit)) (hnd : (us.map (·.1)).Nodup) (vq : ℕ)
    (hgf : ∀ j c, ((Cert.layerOf (toBlock us) vq d H G m F).g j c).fin)
    (huf : ∀ j c, ((Cert.layerOf (toBlock us) vq d H G m F).u j c).fin)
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
    (hv0 : ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → c ∉ anchors ∧ c ∉ S ∧ val c.val = 0) :
    (∀ c, K.res x (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x) p c = x p c) ∧
    (∀ j : Fin F, (K.hidden (Cert.layerOf (toBlock us) vq d H G m F) (K.norm (Cert.layerOf (toBlock us) vq d H G m F).n2
        (K.res x (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x))) p j).fin ∧
      (K.hidden (Cert.layerOf (toBlock us) vq d H G m F) (K.norm (Cert.layerOf (toBlock us) vq d H G m F).n2
        (K.res x (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x))) p j).val =
        ((((us.lookup j.val).map (unitH C val)).getD 0 : ℚ) : ℝ) ∧
      ∃ k : ℤ, (K.hidden (Cert.layerOf (toBlock us) vq d H G m F) (K.norm (Cert.layerOf (toBlock us) vq d H G m F).n2
        (K.res x (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x))) p j).val = k) := by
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
  exact ⟨hres, hh⟩

end VC
