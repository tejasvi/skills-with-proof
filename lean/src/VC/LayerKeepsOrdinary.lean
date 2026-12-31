/-
VC.LayerKeepsOrdinary: lemma S2 of the general theorem.  One layer whose block meets BlockOK hands on, bit for bit, the row of every
ordinary position, whatever the other positions hold, as long as every entry of the input is finite and at most 2^56 in size (marks,
answers, other tokens).

The proof is that of NetSem2.Quiet2 (attn_quiet2, layer_quiet2) with one change.  There every row of the input was the row of an
ordinary token (entries at most 2^20).  The other rows enter the attention part at an ordinary position only through the first norm,
and the normalised row (weight 1) of ANY finite row with entries at most 2^56 has entries at most 2d (norm_one2 and div_rho_le: the
stored normalised entry is within 1/200 and 2^-134 of x_c / rho(x), and |x_c / rho(x)| <= d for every row).  From there on the bounds
on queries, keys, values, head outputs and the output projection are those of attn_quiet2, word for word; only the row of the position
itself is compared with the table.  The MLP part reads only the row of the position itself (NetSem2.mlp_quiet2, unchanged).
BlockOK with TableOK gives Quiet2 (NetSem2.quiet_of_ok), and the layer of the statement is the layer with QK-norm (layerG_true).
-/
import NetSem2.Compose

open scoped BigOperators
open B16 NetSem NetSem2

namespace VC

namespace LKO

variable {K : Kernel} {eps : ℝ} {Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {V d H G m F T : ℕ}

/-- the normalised row (weight 1) of any finite row with entries at most 2^56 has entries at most 2d -/
theorem norm_le_two_d (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) {w : Fin d → B16} (hw : ∀ c, (w c).fin ∧ (w c).val = 1)
    (hd : 0 < d) (dszN : Sz2 Ns d) (x : Fin T → Fin d → B16) (j : Fin T)
    (hx : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) (c : Fin d) :
    (K.norm w x j c).fin ∧ |(K.norm w x j c).val| ≤ 2 * d := by
  obtain ⟨h1, -, h3⟩ := norm_one2 hK heps w x j c (hw c) (fun c => (hx c).1) (fun c => (hx c).2)
    (by rw [Fintype.card_fin]; exact dszN)
  refine ⟨h1, ?_⟩
  have hX : |(x j c).val / rho eps (x j)| ≤ d := by
    have := div_rho_le heps (x j) c; rwa [Fintype.card_fin] at this
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h4 := abs_le_of_close h3
  have h134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 2 := two_zpow_small (by norm_num)
  have := abs_nonneg ((x j c).val / rho eps (x j))
  linarith

/-- the attention part at an ordinary position is below the last stored bit of its entry (or exactly zero), whatever the other rows
hold, as long as they are finite with entries at most 2^56 -/
theorem attn_quiet56 (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) {qk : Bool} {grp : Fin H → Fin G} {A : Layer d H G m F}
    {E : Fin V → Fin d → B16} {ord : Fin V → Prop} {β : ℝ} (hQ : Quiet2 Ws Ns A E ord eps β) (x : Fin T → Fin d → B16) (t : Fin V)
    (p : Fin T) (hT : T ≤ Tmax) (hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hx : x p = E t) (ht : ord t)
    (c : Fin d) :
    (K.attnPartG qk grp A x p c).fin ∧ |(K.attnPartG qk grp A x p c).val| ≤ |(x p c).val| / 1024 := by
  have dR : (d : ℝ) ≤ 2 ^ 16 := hQ.dsz.real
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hQ.dpos
  -- the only change from attn_quiet2: the bound 2d on the normalised rows holds for every row of the input
  have ha : ∀ j c, (K.norm A.n1 x j c).fin ∧ |(K.norm A.n1 x j c).val| ≤ 2 * d := fun j c =>
    norm_le_two_d hK heps hQ.n1 hQ.dpos hQ.dsz x j (hall j) c
  have hin := fun j => inner_bd2 hK heps qk A hQ.dpos hQ.dsz hQ.msz hQ.hsz hQ.sq hQ.sk hQ.q hQ.qb hQ.k hQ.kb hQ.qn hQ.kn
    (K.norm A.n1 x) j (ha j)
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hQ.βlo
  have hs90 : (2:ℝ) ^ ((34:ℤ) - 124) ≤ 1 / 2 := two_zpow_small (by norm_num)
  -- values
  have hv : ∀ h j f, (K.vRows grp A (K.norm A.n1 x) h j f).fin ∧
      |(K.vRows grp A (K.norm A.n1 x) h j f).val| ≤ 2 * β + (2:ℝ) ^ ((34:ℤ) - 124) := by
    intro h j f
    have h1 : ∑ c, |(A.v (grp h, f) c).val * (K.norm A.n1 x j c).val| ≤ β :=
      (sum_abs_mul_le (fun c => (A.v (grp h, f) c).val) (fun c => (K.norm A.n1 x j c).val) (fun c => (ha j c).2)).trans (hQ.vb _)
    have hvs : ∑ c, |(A.v (grp h, f) c).val| ≤ 2 ^ 29 := by
      have h2 := hQ.vb (grp h, f); have h3 := hQ.βhi
      have h4 : 0 ≤ ∑ c, |(A.v (grp h, f) c).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h5 := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ 2 * d by linarith) h4
      linarith
    have h2 : ∑ c, (|(A.v (grp h, f) c).val| + |(K.norm A.n1 x j c).val|) ≤ (2:ℝ) ^ (34:ℤ) := by
      have h3 := size_le2 (A.v (grp h, f)) (K.norm A.n1 x j) hvs (fun c => (ha j c).2)
      rw [Fintype.card_fin] at h3
      have h34 : (2:ℝ) ^ (34:ℤ) = 2 ^ 34 := by norm_num
      have h5 : (d:ℝ) * (2 * d) ≤ 2 ^ 16 * (2 * 2 ^ 16) := mul_le_mul dR (by linarith) (by positivity) (by positivity)
      rw [h34]; linarith
    exact lin_bd2 hK A.v (K.norm A.n1 x) j (grp h, f) hQ.sk (fun c => hQ.v _ c) (fun c => (ha j c).1) h1
      (by have := hQ.βhi; linarith) (by norm_num) (by norm_num) h2
  -- head outputs
  have ho : ∀ (i : Fin H × HD m), (K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2).fin ∧
      |(K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2).val| ≤ 2 * (2 * β + (2:ℝ) ^ ((34:ℤ) - 124)) := by
    intro i
    refine hK.attn_bd _ _ _ (cardHD m) (by rw [cardHD]; exact hQ.hsz) hT ?_ ?_ ?_ i.1 p i.2 _ ?_
    · exact fun a j f => ⟨((hin j).1 a f).1, ((hin j).1 a f).2.trans (by norm_num)⟩
    · exact fun a j f => ⟨((hin j).2 (grp a) f).1, ((hin j).2 (grp a) f).2.trans (by norm_num)⟩
    · intro a j f
      refine ⟨(hv a j f).1, (hv a j f).2.trans ?_⟩
      calc 2 * β + (2:ℝ) ^ ((34:ℤ) - 124) ≤ 2 * 2 ^ 30 + 1 / 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hQ.βhi (by norm_num)) hs90
        _ ≤ (2:ℝ) ^ (100:ℤ) := by norm_num
    · exact fun j _ => (hv i.1 j i.2).2
  rcases hQ.oz c with h0 | h0
  · obtain ⟨h1, h2⟩ := lin_zero2 hK A.o (fun p (i : Fin H × HD m) => K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2) p c hQ.so
      (fun i => hQ.o c i) (fun i => (ho i).1) (fun i => by rw [h0 i, zero_mul])
    have h2' : (K.attnPartG qk grp A x p c).val = 0 := h2
    exact ⟨h1, by rw [h2', abs_zero]; positivity⟩
  · have hS : 0 ≤ ∑ i, |(A.o c i).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    set q := (2:ℝ) ^ ((34:ℤ) - 124) with hqdef
    have hq0 : 0 < q := by positivity
    have hq1 : q ≤ (2:ℝ) ^ (-90:ℤ) := by rw [hqdef]; norm_num
    have h1 : ∑ i, |(A.o c i).val * (K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2).val| ≤
        (∑ i, |(A.o c i).val|) * (2 * (2 * β + q)) :=
      sum_abs_mul_le (fun i => (A.o c i).val) (fun i => (K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2).val) (fun i => (ho i).2)
    have hob := hQ.ob c
    have hβ := hQ.βhi
    have hq2 : q ≤ 1 := hq1.trans (by norm_num)
    have hHB : 2 * (2 * β + q) ≤ 2 ^ 33 := by linarith
    have hcardo : (Fintype.card (Fin H × HD m) : ℝ) ≤ 2 ^ 17 := by
      have : Fintype.card (Fin H × HD m) ≤ 131072 := hQ.so.1
      have h' : (Fintype.card (Fin H × HD m) : ℝ) ≤ 131072 := by exact_mod_cast this
      linarith
    have hsz : ∑ i, (|(A.o c i).val| + |(K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2).val|) ≤ (2:ℝ) ^ (51:ℤ) := by
      have h2 := size_le2 (A.o c) (fun i => K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2) hob (fun i => (ho i).2.trans hHB)
      have h51 : (2:ℝ) ^ (51:ℤ) = 2 ^ 51 := by norm_num
      rw [h51]
      have : (Fintype.card (Fin H × HD m) : ℝ) * 2 ^ 33 ≤ 2 ^ 17 * 2 ^ 33 := mul_le_mul_of_nonneg_right hcardo (by positivity)
      linarith
    obtain ⟨h2, h3⟩ := lin_bd2 hK A.o (fun p (i : Fin H × HD m) => K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2) p c
      hQ.so (fun i => hQ.o c i) (fun i => (ho i).1) h1 (by
        calc (∑ i, |(A.o c i).val|) * (2 * (2 * β + q)) ≤ 2 ^ 20 * 2 ^ 33 := mul_le_mul hob hHB (by positivity) (by positivity)
          _ ≤ 2 ^ 100 := by norm_num) (by norm_num) (by norm_num) hsz
    refine ⟨h2, h3.trans ?_⟩
    have h4 := h0 t ht
    rw [hx]
    refine le_trans ?_ h4
    have h5 : (2:ℝ) ^ ((51:ℤ) - 124) ≤ (2:ℝ) ^ (-51:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h6 : (2:ℝ) ^ (-90:ℤ) * 2 ^ 20 * 4 ≤ (2:ℝ) ^ (-51:ℤ) := by norm_num
    have h7 : (2:ℝ) ^ (-51:ℤ) + (2:ℝ) ^ (-51:ℤ) = (2:ℝ) ^ (-50:ℤ) := by norm_num
    have h8 : (∑ i, |(A.o c i).val|) * q ≤ 2 ^ 20 * (2:ℝ) ^ (-90:ℤ) := mul_le_mul hob hq1 hq0.le (by positivity)
    have h9 : 0 ≤ (∑ i, |(A.o c i).val|) * β := mul_nonneg hS hβ0.le
    nlinarith

/-- **The block is silent at an ordinary position**, whatever the other rows hold (finite, entries at most 2^56) -/
theorem layer_quiet56 (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) {qk : Bool} {grp : Fin H → Fin G} {A : Layer d H G m F}
    {E : Fin V → Fin d → B16} {ord : Fin V → Prop} {β : ℝ} (hQ : Quiet2 Ws Ns A E ord eps β) (x : Fin T → Fin d → B16) (t : Fin V)
    (p : Fin T) (hT : T ≤ Tmax) (hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hx : x p = E t) (ht : ord t) :
    K.layerG qk grp A x p = x p := by
  have hxp : ∀ c, (x p c).fin ∧ ((x p c).val ≠ 0 ∨ x p c = 0#16) ∧ |(x p c).val| ≤ 2 ^ 20 := fun c => by
    rw [hx]; exact hQ.emb _ ht c
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have h1 : K.res x (K.attnPartG qk grp A x) p = x p := by
    funext c
    obtain ⟨a1, a2⟩ := attn_quiet56 hK heps hQ x t p hT hall hx ht c
    obtain ⟨b1, b2, b3⟩ := hxp c
    rcases b2 with b2 | b2
    · have := hK.add_ok (fun i : Fin T × Fin d => x i.1 i.2) (fun i => K.attnPartG qk grp A x i.1 i.2) (p, c) b1 a1 (by
        rw [h120]; refine (abs_add_le _ _).trans ?_
        simp only
        have := abs_nonneg (x p c).val
        linarith [show (2:ℝ) ^ 20 * 2 ≤ 2 ^ 120 by norm_num])
      exact this.absorb b1 rfl b2 a2
    · -- a plus zero entry: the attention part is exactly zero there, and +0 + 0 = +0
      have hz : (x p c).val = 0 := by rw [b2]; exact val_zero16
      have a3 : (K.attnPartG qk grp A x p c).val = 0 := by
        rw [hz, abs_zero, zero_div] at a2; exact abs_nonpos_iff.mp a2
      have := hK.add_pz (fun i : Fin T × Fin d => x i.1 i.2) (fun i => K.attnPartG qk grp A x i.1 i.2) (p, c) b2 a1 a3
      rw [b2]; exact this
  have h2 := mlp_quiet2 hK heps hQ (K.res x (K.attnPartG qk grp A x)) p t ht (by rw [h1, hx])
  funext c
  obtain ⟨a1, a2⟩ := h2 c
  obtain ⟨b1, b2, b3⟩ := hxp c
  have h3 : K.res x (K.attnPartG qk grp A x) p c = x p c := by rw [h1]
  rcases b2 with b2 | b2
  · have := hK.add_ok (fun i : Fin T × Fin d => K.res x (K.attnPartG qk grp A x) i.1 i.2)
      (fun i => K.mlpPart A (K.res x (K.attnPartG qk grp A x)) i.1 i.2) (p, c) (by simp only [h3]; exact b1) a1 (by
        simp only [h3, a2, add_zero]; rw [h120]; linarith [show (2:ℝ) ^ 20 ≤ 2 ^ 120 by norm_num])
    simp only [h3, a2] at this
    exact this.absorb b1 rfl b2 (by rw [abs_zero]; positivity)
  · have := hK.add_pz (fun i : Fin T × Fin d => K.res x (K.attnPartG qk grp A x) i.1 i.2)
      (fun i => K.mlpPart A (K.res x (K.attnPartG qk grp A x)) i.1 i.2) (p, c) (by simp only [h3]; exact b2) a1 a2
    rw [b2]; exact this

end LKO

variable {V d H G m F : ℕ}

/-- **(S2) One layer with BlockOK hands on the row of every ordinary position**, whatever the other positions hold (finite, at most
2^56): marks, answers, other tokens.  The statement of `VC.layer_keeps_ordinary` (VC.Lemmas), word for word. -/
theorem layer_keeps_ordinary' {K : Kernel} {eps : ℝ} {Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} (hK : K.Ok2 eps m Tmax Ws Ns)
    (heps : 0 < eps) {E : Fin V → Fin d → B16} {ord : Fin V → Prop} {v : Fin d → ℝ} {Kv : ℝ} {thr : Fin d → B16}
    (hT : TableOK E ord eps v Kv thr) (grp : Fin H → Fin G) {A : Layer d H G m F} {β : ℝ} (hB : BlockOK Ws Ns A β v Kv thr)
    {T : ℕ} (hTT : T ≤ Tmax) (x : Fin T → Fin d → B16) (hx : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) :
    ∀ j t, ord t → x j = E t → K.layer grp A x j = E t := by
  intro j t ht hxj
  have h := LKO.layer_quiet56 (qk := true) (grp := grp) hK heps (quiet_of_ok heps hT hB) x t j hTT hx hxj ht
  rw [← layerG_true K grp A x]
  exact h.trans hxj

end VC
