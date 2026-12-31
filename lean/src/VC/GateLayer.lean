/-
VC.GateLayer: one gate layer at a mark, in bf16, from what its parts give.  The attention part is 0 (G1), so the mark's row goes into
the MLP unchanged (signed zeros: an entry +0 stays +0, any other entry keeps its value); given the hidden values of the units at the
mark (from M2 for the units of the called program, 0 for the vetoed units), the down projection is the exact sum when its products
are whole multiples of one power of two within the 24-bit budget (contract v3, `lin_exact24`), and the residual addition is exact.
So the row after the layer holds exactly the row before plus the exact sum of the contributions (`gate_layer_mark`).  The facts
about the parts are hypotheses here; VC.GateAttn proves the first, M2 (`unit_at_mark`) and the name veto give the hidden values.
-/
import VC.GateAttn
import M3.MlpCore

open B16 NetSem NetSem2

namespace VC

/-- an entry is +0 or has a value other than 0 (the bookkeeping of signed zeros along the gate layers) -/
def PZ (a : B16) : Prop := a = 0#16 ∨ a.val ≠ 0

/-- two finite entries with the same value that are both +0 or nonzero are the same bits -/
theorem eq_of_PZ {a b : B16} (ha : PZ a) (hb : PZ b) (h : a.val = b.val) : a = b := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · rw [ha, hb]
    · rw [ha, val_zero16] at h
      exact absurd h.symm hb
  · exact B16.val_inj h ha

/-- **one gate layer at a mark**: with the attention part 0 at the mark, the normalised row at the mark whatever it is, the hidden
values of the units at the mark, and a down projection whose products are whole multiples of 2^e within the 24-bit budget with a
small representable sum, every entry of the row after the layer is the entry before plus the exact down sum, and stays +0 or nonzero
when the sum does not cancel the entry. -/
theorem gate_layer_mark {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {d H G m F : ℕ} {L : Layer d H G m F} (grp : Fin H → Fin G)
    (hsd : Sh2 Ws (Fin d) (Fin F)) (hdn : ∀ c j, (L.dn c j).fin)
    {T : ℕ} (x : Fin T → Fin d → B16) (p : Fin T)
    (hattn : ∀ c, (K.attnPart grp L x p c).fin ∧ (K.attnPart grp L x p c).val = 0)
    (hx : ∀ c, (x p c).fin ∧ |(x p c).val| ≤ (2:ℝ) ^ (100:ℤ)) (hpz : ∀ c, PZ (x p c))
    (hv : Fin F → ℝ)
    (hh : ∀ j, (K.hidden L (K.norm L.n2 (K.res x (K.attnPart grp L x))) p j).fin ∧
      (K.hidden L (K.norm L.n2 (K.res x (K.attnPart grp L x))) p j).val = hv j)
    (e : ℤ) (he : -126 ≤ e) (he2 : e ≤ 90) (zd : Fin d → Fin F → ℤ)
    (hzd : ∀ c j, (L.dn c j).val * hv j = (zd c j : ℝ) * (2:ℝ) ^ e)
    (hnrm : ∀ c j, zd c j = 0 ∨ (Nrm (L.dn c j) ∧ Nrm (K.hidden L (K.norm L.n2 (K.res x (K.attnPart grp L x))) p j)))
    (hsz : ∀ c, ∑ j, |zd c j| ≤ 2 ^ 24) (hrep : ∀ c, |∑ j, zd c j| ≤ 256)
    (hnew : ∀ c, ∃ b : B16, b.fin ∧ b.val = (x p c).val + ((∑ j, zd c j : ℤ) : ℝ) * (2:ℝ) ^ e ∧ |b.val| ≤ (2:ℝ) ^ (120:ℤ))
    (hcancel : ∀ c, (x p c).val + ((∑ j, zd c j : ℤ) : ℝ) * (2:ℝ) ^ e = 0 → x p c = 0#16 ∧ ∑ j, zd c j = 0) :
    ∀ c, (K.layer grp L x p c).fin ∧
      (K.layer grp L x p c).val = (x p c).val + ((∑ j, zd c j : ℤ) : ℝ) * (2:ℝ) ^ e ∧ PZ (K.layer grp L x p c) := by
  intro c
  -- after the attention: the same row (values; +0 stays +0)
  have hxm : ∀ c, (K.res x (K.attnPart grp L x) p c).fin ∧ (K.res x (K.attnPart grp L x) p c).val = (x p c).val ∧
      PZ (K.res x (K.attnPart grp L x) p c) := by
    intro c
    rcases hpz c with h0 | h0
    · have hz := M3.res_pz hK.toOk2 x (K.attnPart grp L x) p c h0 (hattn c).1 (hattn c).2
      rw [hz, h0]
      exact ⟨zero16_fin, rfl, Or.inl rfl⟩
    · obtain ⟨h1, h2⟩ := M3.res_exact hK.toOk2 x (K.attnPart grp L x) p c (hx c).1 (hattn c).1 (hx c).1
        (by rw [(hattn c).2, add_zero]) ((hx c).2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
      exact ⟨h1, h2, Or.inr (by rw [h2]; exact h0)⟩
  -- the down projection: the exact sum
  have hmlp : (K.mlpPart L (K.res x (K.attnPart grp L x)) p c).fin ∧
      (K.mlpPart L (K.res x (K.attnPart grp L x)) p c).val = ((∑ j, zd c j : ℤ) : ℝ) * (2:ℝ) ^ e :=
    M3.lin_exact_val hK L.dn (K.hidden L (K.norm L.n2 (K.res x (K.attnPart grp L x)))) p c hsd (hdn c)
      (fun j => (hh j).1) e he he2 (zd c) (fun j => by rw [(hh j).2]; exact hzd c j) (hnrm c) (hsz c) (hrep c)
  -- the residual addition
  obtain ⟨hm1, hm2, hm3⟩ := hxm c
  obtain ⟨b, hb1, hb2, hb3⟩ := hnew c
  have hlayer : K.layer grp L x p c = K.res (K.res x (K.attnPart grp L x)) (K.mlpPart L (K.res x (K.attnPart grp L x))) p c := rfl
  by_cases hs : (x p c).val + ((∑ j, zd c j : ℤ) : ℝ) * (2:ℝ) ^ e = 0
  · obtain ⟨hx0, hz0⟩ := hcancel c hs
    have hmz : (K.mlpPart L (K.res x (K.attnPart grp L x)) p c).val = 0 := by rw [hmlp.2, hz0]; simp
    have hxm0 : K.res x (K.attnPart grp L x) p c = 0#16 := by
      rcases hm3 with h | h
      · exact h
      · rw [hm2, hx0, val_zero16] at h; exact absurd rfl h
    have hr := M3.res_pz hK.toOk2 (K.res x (K.attnPart grp L x)) (K.mlpPart L (K.res x (K.attnPart grp L x))) p c hxm0
      hmlp.1 hmz
    rw [hlayer, hr]
    exact ⟨zero16_fin, by rw [val_zero16, hs], Or.inl rfl⟩
  · obtain ⟨hr1, hr2⟩ := M3.res_exact hK.toOk2 (K.res x (K.attnPart grp L x)) (K.mlpPart L (K.res x (K.attnPart grp L x)))
      p c hm1 hmlp.1 hb1 (by rw [hm2, hmlp.2, hb2]) hb3
    rw [hlayer]
    exact ⟨hr1, by rw [hr2, hb2], Or.inr (by rw [hr2, hb2]; exact hs)⟩

end VC
