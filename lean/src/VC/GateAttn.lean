/-
VC.GateAttn: lemma G1 of the plan, a gate layer has no attention.  The gate layers of a file carry no attention weights (`toBlock`
writes no rows for q, k, v, o, and zero QK-norm gains), so on every finite input of entries at most 2^56 the attention part of a gate
layer is finite and 0 at every position and column: the values are 0, the queries and keys are finite and tiny, the attention mixes
zeros, and the output projection is 0.
-/
import VC.Statement
import NetSem2.Bounds2

open B16 NetSem NetSem2

namespace VC

variable {V d H G m F : ℕ}

theorem zero16_fin : B16.fin (0#16) := by decide

/-- a norm with zero gain is zero, whatever the (finite, moderate) row -/
theorem norm_zero_gain {K : Kernel} {eps : ℝ} {m0 Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) {I κ : Type} [Fintype κ] (w : κ → B16) (y : I → κ → B16) (i : I) (c : κ)
    (hw : w c = 0#16) (hy : ∀ c, (y i c).fin) (hyb : ∀ c, |(y i c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hn : Sz2 Ns (Fintype.card κ)) :
    (K.norm w y i c).fin ∧ (K.norm w y i c).val = 0 := by
  obtain ⟨h1, _⟩ := rms_spec2 hK heps y i c hy hyb hn
  have hm := hK.mul_ok (fun ic : I × κ => w ic.2) (fun ic => K.rms y ic.1 ic.2) (i, c) (by rw [hw]; exact zero16_fin) h1
    (by
      show |(w c).val * (K.rms y i c).val| ≤ (2:ℝ) ^ (120:ℤ)
      rw [hw, val_zero16, zero_mul, abs_zero]
      positivity)
  have hm' : IsRound ((w c).val * (K.rms y i c).val) (K.norm w y i c) := hm
  rw [hw, val_zero16, zero_mul] at hm'
  exact ⟨hm'.fin, hm'.zero⟩

/-- **(G1) A gate layer has no attention**: on every finite input of entries at most 2^56, the attention part of a gate layer is
finite and 0 at every position and column. -/
theorem gate_attn_zero {K : Kernel} {eps : ℝ} {Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} (hK : K.Ok2 eps m Tmax Ws Ns)
    (heps : 0 < eps) (hd : Sz2 Ns d) (hm : Sz2 Ns (2 * m)) (hm2 : 2 * m ≤ 1024) (hsq : Sh2 Ws (Fin H × HD m) (Fin d))
    (hsk : Sh2 Ws (Fin G × HD m) (Fin d)) (hso : Sh2 Ws (Fin d) (Fin H × HD m)) (grp : Fin H → Fin G)
    (vq : ℕ) (us : List (ℕ × SUnit)) {T : ℕ} (hT : T ≤ Tmax) (x : Fin T → Fin d → B16)
    (hx : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) :
    ∀ j c, (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x j c).fin ∧
      (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x j c).val = 0 := by
  intro j c
  -- the weights of the attention of a gate layer
  have hq0 : ∀ i c, (Cert.layerOf (toBlock us) vq d H G m F).q i c = 0#16 := fun _ _ => rfl
  have hk0 : ∀ i c, (Cert.layerOf (toBlock us) vq d H G m F).k i c = 0#16 := fun _ _ => rfl
  have hv0 : ∀ i c, (Cert.layerOf (toBlock us) vq d H G m F).v i c = 0#16 := fun _ _ => rfl
  have ho0 : ∀ c i, (Cert.layerOf (toBlock us) vq d H G m F).o c i = 0#16 := fun _ _ => rfl
  have hqn : ∀ f, (Cert.layerOf (toBlock us) vq d H G m F).qn f = 0#16 := fun _ => rfl
  have hkn : ∀ f, (Cert.layerOf (toBlock us) vq d H G m F).kn f = 0#16 := fun _ => rfl
  have hn1 : ∀ c, ((Cert.layerOf (toBlock us) vq d H G m F).n1 c).fin ∧
      ((Cert.layerOf (toBlock us) vq d H G m F).n1 c).val = 1 := fun _ => Cert.bv_one
  set L := Cert.layerOf (toBlock us) vq d H G m F with hL
  have hdc : Sz2 Ns (Fintype.card (Fin d)) := by rw [Fintype.card_fin]; exact hd
  have hmc : Sz2 Ns (Fintype.card (HD m)) := by rw [cardHD]; exact hm
  -- the normalised input is finite
  have ha : ∀ j c, (K.norm L.n1 x j c).fin := fun j c =>
    (norm_one2 hK heps L.n1 x j c (hn1 c) (fun c => (hx j c).1) (fun c => (hx j c).2) hdc).1
  -- a zero matrix applied to the normalised input gives zeros
  have hlin0 : ∀ {ι : Type} [Fintype ι] (w : ι → Fin d → B16), (∀ i c, w i c = 0#16) → Sh2 Ws ι (Fin d) →
      ∀ p i, (K.lin w (K.norm L.n1 x) p i).fin ∧ (K.lin w (K.norm L.n1 x) p i).val = 0 := by
    intro ι _ w hw hsh p i
    exact lin_zero2 hK w (K.norm L.n1 x) p i hsh (fun c => by rw [hw]; exact zero16_fin) (fun c => ha p c)
      (fun c => by rw [hw, val_zero16, zero_mul])
  -- queries and keys: rotations of zero-gain norms of zeros
  have hsmall : (2:ℝ) ^ (-130:ℤ) ≤ (2:ℝ) ^ (40:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hq : ∀ a p f, (K.qRows L (K.norm L.n1 x) a p f).fin ∧ |(K.qRows L (K.norm L.n1 x) a p f).val| ≤ (2:ℝ) ^ (40:ℤ) := by
    intro a p f
    have hy : ∀ (i : Fin H × Fin T) f, ((fun (i : Fin H × Fin T) f => K.lin L.q (K.norm L.n1 x) i.2 (i.1, f)) i f).fin ∧
        ((fun (i : Fin H × Fin T) f => K.lin L.q (K.norm L.n1 x) i.2 (i.1, f)) i f).val = 0 :=
      fun i f => hlin0 L.q hq0 hsq i.2 (i.1, f)
    have hn : ∀ f, (K.norm L.qn (fun (i : Fin H × Fin T) f => K.lin L.q (K.norm L.n1 x) i.2 (i.1, f)) (a, p) f).fin ∧
        (K.norm L.qn (fun (i : Fin H × Fin T) f => K.lin L.q (K.norm L.n1 x) i.2 (i.1, f)) (a, p) f).val = 0 :=
      fun f => norm_zero_gain hK heps L.qn _ (a, p) f (hqn f) (fun f => (hy (a, p) f).1)
        (fun f => by rw [(hy (a, p) f).2, abs_zero]; positivity) hmc
    obtain ⟨h1, h2⟩ := hK.rope_bd (fun h p f => K.norm L.qn (fun (i : Fin H × Fin T) f => K.lin L.q (K.norm L.n1 x) i.2 (i.1, f))
      (h, p) f) a p (fun f => (hn f).1) (fun f => by rw [(hn f).2, abs_zero]; positivity) f
    refine ⟨h1, h2.trans ?_⟩
    rw [(hn (0, f.2)).2, (hn (1, f.2)).2]
    simpa using hsmall
  have hk : ∀ a p f, (K.kRows L (K.norm L.n1 x) a p f).fin ∧ |(K.kRows L (K.norm L.n1 x) a p f).val| ≤ (2:ℝ) ^ (40:ℤ) := by
    intro a p f
    have hy : ∀ (i : Fin G × Fin T) f, ((fun (i : Fin G × Fin T) f => K.lin L.k (K.norm L.n1 x) i.2 (i.1, f)) i f).fin ∧
        ((fun (i : Fin G × Fin T) f => K.lin L.k (K.norm L.n1 x) i.2 (i.1, f)) i f).val = 0 :=
      fun i f => hlin0 L.k hk0 hsk i.2 (i.1, f)
    have hn : ∀ f, (K.norm L.kn (fun (i : Fin G × Fin T) f => K.lin L.k (K.norm L.n1 x) i.2 (i.1, f)) (a, p) f).fin ∧
        (K.norm L.kn (fun (i : Fin G × Fin T) f => K.lin L.k (K.norm L.n1 x) i.2 (i.1, f)) (a, p) f).val = 0 :=
      fun f => norm_zero_gain hK heps L.kn _ (a, p) f (hkn f) (fun f => (hy (a, p) f).1)
        (fun f => by rw [(hy (a, p) f).2, abs_zero]; positivity) hmc
    obtain ⟨h1, h2⟩ := hK.rope_bd (fun h p f => K.norm L.kn (fun (i : Fin G × Fin T) f => K.lin L.k (K.norm L.n1 x) i.2 (i.1, f))
      (h, p) f) a p (fun f => (hn f).1) (fun f => by rw [(hn f).2, abs_zero]; positivity) f
    refine ⟨h1, h2.trans ?_⟩
    rw [(hn (0, f.2)).2, (hn (1, f.2)).2]
    simpa using hsmall
  -- values: zeros
  have hv : ∀ a p f, (K.vRows grp L (K.norm L.n1 x) a p f).fin ∧ (K.vRows grp L (K.norm L.n1 x) a p f).val = 0 :=
    fun a p f => hlin0 L.v hv0 hsk p (grp a, f)
  -- the head outputs: finite (and 0)
  have hh : ∀ (i : Fin H × HD m), (K.heads grp L (K.norm L.n1 x) i.1 j i.2).fin := by
    intro i
    refine (hK.attn_bd _ _ _ (cardHD m) (by rw [cardHD]; exact hm2) hT (fun a p f => hq a p f)
      (fun a p f => hk (grp a) p f) (fun a p f => ⟨(hv a p f).1, by rw [(hv a p f).2, abs_zero]; positivity⟩)
      i.1 j i.2 0 (fun p _ => by rw [(hv i.1 p i.2).2, abs_zero])).1
  -- the output projection of a gate layer is zero
  exact lin_zero2 hK L.o (fun p (i : Fin H × HD m) => K.heads grp L (K.norm L.n1 x) i.1 p i.2) j c hso
    (fun i => by rw [ho0]; exact zero16_fin) (fun i => hh i) (fun i => by rw [ho0, val_zero16, zero_mul])

end VC
