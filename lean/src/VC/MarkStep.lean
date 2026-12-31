/-
VC.MarkStep: one gate layer of a file at a mark, on canonical rows.  A mark whose row is canonical (VC.MarkRow) for the integer state
val (codes at most 255 in size, squares adding up to at most 2^19), with the reading row's anchors 1 and small separator entries: when
the contributions of the layer's units add up to 0 at the anchors and the separator columns and to (val' - val) 2^-14 elsewhere, and
a column changes only from 0 (fresh columns), the row after the layer is canonical for val' (`mark_layer_step`, from
`gate_layer_file` and `canon_step`).
-/
import VC.MarkRow

open B16 NetSem NetSem2

namespace VC

/-- **one gate layer of a file at a mark, on canonical rows** -/
theorem mark_layer_step {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) {d H G m F : ℕ} (hd : Sz2 Ns d)
    (hsg : Sh2 Ws (Fin F) (Fin d)) (hsd : Sh2 Ws (Fin d) (Fin F)) (grp : Fin H → Fin G)
    (us : List (ℕ × SUnit)) (hnd : (us.map (·.1)).Nodup) (hF : ∀ ju ∈ us, ju.1 < F) (vq : ℕ)
    (hgf : ∀ j c, ((Cert.layerOf (toBlock us) vq d H G m F).g j c).fin)
    (huf : ∀ j c, ((Cert.layerOf (toBlock us) vq d H G m F).u j c).fin)
    (hdf : ∀ c j, ((Cert.layerOf (toBlock us) vq d H G m F).dn c j).fin)
    {T : ℕ} (x : Fin T → Fin d → B16) (p : Fin T)
    (hattn : ∀ c, (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x p c).fin ∧
      (K.attnPart grp (Cert.layerOf (toBlock us) vq d H G m F) x p c).val = 0)
    (Rd : Reading) (anchors S : Finset (Fin d)) (hAn : ∀ c : Fin d, c ∈ anchors ↔ c.val ∈ Rd.anchors)
    (hSn : ∀ c : Fin d, c ∈ S ↔ c.val ∈ Rd.sepCols) (sig : ℕ) (hscale : d = anchors.card * 4 ^ sig) (hsig : sig ≤ 5)
    (σ : Fin d → ℝ) (C : Ctx) (a0 : Fin d) (ha0 : a0 ∈ anchors) (hCa : a0.val = C.anchor) (hCs : C.sig = sig)
    (r : Fin d → B16) (hrA : ∀ a ∈ anchors, r a = Cert.bv 16256) (haS : ∀ a ∈ anchors, a ∉ S)
    (hrS : ∀ c ∈ S, (r c).fin ∧ |(r c).val| ≤ σ c ∧ PZ (r c)) (hσ : ∑ c ∈ S, σ c ^ 2 ≤ (2:ℝ) ^ (-20:ℤ))
    (val val' : ℕ → ℤ) (hx : ∀ c, x p c = canonRow Rd r val c)
    (hrange : ∀ c, |val c| ≤ 255) (hrange' : ∀ c, |val' c| ≤ 255) (hz2 : ∑ c : Fin d, (val c.val) ^ 2 ≤ 2 ^ 19)
    (hu : ∀ ju ∈ us, UnitOK C val d vq ju.2)
    (hreads : ∀ ju ∈ us, ∀ c : Fin d, ((ju.2.gate.lookup c.val).isSome ∨ (ju.2.up.lookup c.val).isSome) →
      c = a0 ∨ (c ∉ anchors ∧ c ∉ S))
    (hv0 : ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → c ∉ anchors ∧ c ∉ S ∧ val c.val = 0)
    (e : ℤ) (he : -126 ≤ e) (he2 : e ≤ 90)
    (hint : ∀ ju ∈ us, ∀ c : Fin d, ∃ z : ℤ, SUnit.contrib C.sig C.anchor ju.2 val c.val = z * pow2 e)
    (hsz : ∀ c : Fin d, (us.map fun ju => |SUnit.contrib C.sig C.anchor ju.2 val c.val|).sum ≤ 2 ^ 24 * pow2 e)
    (hrep : ∀ c : Fin d, |(us.map fun ju => SUnit.contrib C.sig C.anchor ju.2 val c.val).sum| ≤ 256 * pow2 e)
    (hstep : ∀ c : Fin d, (us.map fun ju => SUnit.contrib C.sig C.anchor ju.2 val c.val).sum =
      if c.val ∈ Rd.anchors ∨ c.val ∈ Rd.sepCols then 0 else ((val' c.val - val c.val : ℤ) : ℚ) * pow2 (-14))
    (hfresh : ∀ c : Fin d, val' c.val ≠ val c.val → val c.val = 0) :
    ∀ c, K.layer grp (Cert.layerOf (toBlock us) vq d H G m F) x p c = canonRow Rd r val' c := by
  have hp14 : ((pow2 (-14) : ℚ) : ℝ) = (2:ℝ) ^ (-14:ℤ) := pow2_toReal (-14)
  -- the row of the mark
  have hAS : ∀ c : Fin d, (c.val ∈ Rd.anchors ∨ c.val ∈ Rd.sepCols) ↔ (c ∈ anchors ∨ c ∈ S) := by
    intro c
    rw [hAn c, hSn c]
  have ha : ∀ a ∈ anchors, x p a = Cert.bv 16256 := by
    intro a h
    rw [hx a]
    unfold canonRow
    rw [if_pos ((hAS a).mpr (Or.inl h))]
    exact hrA a h
  have hcode : ∀ c, c ∉ anchors → c ∉ S → x p c = codeBits (val c.val) := by
    intro c h1 h2
    rw [hx c]
    unfold canonRow
    rw [if_neg (fun h => by rcases (hAS c).mp h with h' | h'; exact h1 h'; exact h2 h')]
  have hc : ∀ c, c ∉ anchors → c ∉ S → (x p c).fin ∧ (x p c).val = (val c.val : ℝ) * (2:ℝ) ^ (-14:ℤ) := by
    intro c h1 h2
    rw [hcode c h1 h2]
    exact ⟨(codeBits_spec _ (hrange _)).1, (codeBits_spec _ (hrange _)).2.1⟩
  have hsep : ∀ c ∈ S, x p c = r c := by
    intro c h
    rw [hx c]
    unfold canonRow
    rw [if_pos ((hAS c).mpr (Or.inr h))]
  have hs : ∀ c ∈ S, (x p c).fin ∧ |(x p c).val| ≤ σ c := by
    intro c h
    rw [hsep c h]
    exact ⟨(hrS c h).1, (hrS c h).2.1⟩
  have hone : (Cert.bv 16256).val ≠ 0 := by rw [Cert.bv_one.2]; norm_num
  have hpz : ∀ c, PZ (x p c) := by
    intro c
    by_cases h1 : c ∈ anchors
    · rw [ha c h1]
      exact Or.inr hone
    · by_cases h2 : c ∈ S
      · rw [hsep c h2]
        exact (hrS c h2).2.2
      · rw [hcode c h1 h2]
        exact (codeBits_spec _ (hrange _)).2.2
  -- the exact sums
  have hsumR : ∀ c : Fin d, (((us.map fun ju => SUnit.contrib C.sig C.anchor ju.2 val c.val).sum : ℚ) : ℝ) =
      if c.val ∈ Rd.anchors ∨ c.val ∈ Rd.sepCols then 0
      else ((val' c.val - val c.val : ℤ) : ℝ) * (2:ℝ) ^ (-14:ℤ) := by
    intro c
    rw [hstep c]
    split_ifs
    · simp
    · rw [Rat.cast_mul, hp14, Rat.cast_intCast]
  have hnew : ∀ c, ∃ b : B16, b.fin ∧
      b.val = (x p c).val + (((us.map fun ju => SUnit.contrib C.sig C.anchor ju.2 val c.val).sum : ℚ) : ℝ) ∧
      |b.val| ≤ (2:ℝ) ^ (120:ℤ) := by
    intro c
    rw [hsumR c]
    by_cases h : c.val ∈ Rd.anchors ∨ c.val ∈ Rd.sepCols
    · rw [if_pos h, add_zero]
      have hle := mark_row_le x p anchors S val σ ha hc hrange hs hσ c
      exact ⟨x p c, hle.1, rfl, hle.2.trans (by norm_num)⟩
    · rw [if_neg h]
      have h1 : c ∉ anchors := fun h' => h (Or.inl ((hAn c).mp h'))
      have h2 : c ∉ S := fun h' => h (Or.inr ((hSn c).mp h'))
      obtain ⟨b1, b2, -⟩ := codeBits_spec (val' c.val) (hrange' c.val)
      refine ⟨codeBits (val' c.val), b1, ?_, ?_⟩
      · rw [b2, (hc c h1 h2).2]
        push_cast
        ring
      · rw [b2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-14:ℤ))]
        have h3 : |(val' c.val : ℝ)| ≤ 255 := by exact_mod_cast hrange' c.val
        have h4 : (2:ℝ) ^ (-14:ℤ) ≤ 1 := by norm_num
        have h5 : (255:ℝ) ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
        nlinarith [abs_nonneg (val' c.val : ℝ), (by positivity : (0:ℝ) < (2:ℝ) ^ (-14:ℤ))]
  have hcancel : ∀ c, (x p c).val + (((us.map fun ju => SUnit.contrib C.sig C.anchor ju.2 val c.val).sum : ℚ) : ℝ) = 0 →
      x p c = 0#16 ∧ (us.map fun ju => SUnit.contrib C.sig C.anchor ju.2 val c.val).sum = 0 := by
    intro c h0
    rw [hsumR c] at h0
    by_cases h : c.val ∈ Rd.anchors ∨ c.val ∈ Rd.sepCols
    · rw [if_pos h, add_zero] at h0
      have hs0 : (us.map fun ju => SUnit.contrib C.sig C.anchor ju.2 val c.val).sum = 0 := by
        rw [hstep c, if_pos h]
      refine ⟨?_, hs0⟩
      rcases hpz c with hz | hz
      · exact hz
      · exact absurd h0 hz
    · rw [if_neg h] at h0
      have h1 : c ∉ anchors := fun h' => h (Or.inl ((hAn c).mp h'))
      have h2 : c ∉ S := fun h' => h (Or.inr ((hSn c).mp h'))
      rw [(hc c h1 h2).2] at h0
      have h3 : ((val' c.val : ℤ) : ℝ) * (2:ℝ) ^ (-14:ℤ) = 0 := by
        rw [← h0]
        push_cast
        ring
      have h4 : val' c.val = 0 := by
        have := (mul_eq_zero.mp h3).resolve_right (by positivity)
        exact_mod_cast this
      have h5 : val c.val = 0 := by
        by_cases hne : val' c.val = val c.val
        · rw [← hne, h4]
        · exact hfresh c hne
      refine ⟨?_, ?_⟩
      · rw [hcode c h1 h2, h5]
        exact codeBits_zero
      · rw [hstep c, if_neg h, h4, h5]
        simp
  -- one gate layer at the mark
  have hlay := gate_layer_file hK heps hd hsg hsd grp us hnd hF vq hgf huf hdf x p hattn anchors S sig hscale hsig σ C val
    a0 ha0 hCa hCs ha haS hc hpz hrange hz2 hs hσ hu hreads hv0 e he he2 hint hsz hrep hnew hcancel
  -- the canonical row of the new state
  have hrPZ : ∀ c : Fin d, (c.val ∈ Rd.anchors ∨ c.val ∈ Rd.sepCols) → PZ (r c) := by
    intro c h
    rcases (hAS c).mp h with h' | h'
    · rw [hrA c h']
      exact Or.inr hone
    · exact (hrS c h').2.2
  exact canon_step Rd r val val' (x p) (K.layer grp (Cert.layerOf (toBlock us) vq d H G m F) x p)
    (fun c => (((us.map fun ju => SUnit.contrib C.sig C.anchor ju.2 val c.val).sum : ℚ) : ℝ)) hx hrPZ hrange hrange' hlay
    hsumR

end VC
