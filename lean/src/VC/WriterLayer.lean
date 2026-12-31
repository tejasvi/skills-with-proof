/-
VC.WriterLayer: the last gate layer of a file at a mark (the writers of all programs stand there): the called program's writer
adds u_c 2^eZ where the answer vector u of the label of its final state is not 0, and every other entry of the row keeps its value,
+0 or nonzero (`writer_layer_mark`, with the value `writerVal`).  From the hidden values of the slots (`mark_hidden_all`), the writer
at the mark in bf16 (`TB.writer_mlp_mark`) and the residual addition (`TB.writer_res_ch`).
-/
import VC.MarkHidden
import VC.WriterBridge
import VC.TemplateBWriterGlue

open B16 NetSem NetSem2

namespace VC

/-- the value of entry c of the row at a mark after the writer, for the entry v before it: u_c 2^eZ where the label of the final
state sv has the answer vector u with u_c ≠ 0, otherwise v -/
noncomputable def writerVal (lib : AnsLib) (labels : List (Option String)) (sv : ℕ) (v : ℝ) (c : ℕ) : ℝ :=
  match labels.getD sv none with
  | none => v
  | some Lb => match lib.vec Lb with
    | none => v
    | some u => if u.getD c 0 = 0 then v else ((u.getD c 0 : ℤ) : ℝ) * (2:ℝ) ^ lib.eZ

theorem lookup_of_mem_nodup {β : Type} : ∀ (l : List (ℕ × β)) (k : ℕ) (b : β), (l.map (·.1)).Nodup → (k, b) ∈ l →
    l.lookup k = some b
  | [], _, _, _, h => by simp at h
  | (k', b') :: rest, k, b, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with h1 | h1
    · cases h1
      simp [List.lookup]
    · have hk : k ≠ k' := by
        intro hk
        apply hnd.1
        rw [← hk]
        exact List.mem_map.mpr ⟨(k, b), h1, rfl⟩
      have hb : (k == k') = false := beq_false_of_ne hk
      simp only [List.lookup, hb]
      exact lookup_of_mem_nodup rest k b hnd.2 h1

/-- every label of the writer has an answer vector (else the writer is refused) -/
theorem writer_vec_some (C : Ctx) (lib : AnsLib) (z : Lin) (labels : List (Option String)) (us : List SUnit)
    (hrun : writerUnits C lib z labels = .ok us) (sv : ℕ) (hsv : sv < labels.length) (L : String)
    (hL : labels.getD sv none = some L) : ∃ u, lib.vec L = some u := by
  unfold writerUnits at hrun
  obtain ⟨vecs, hvecs, _⟩ := bind_ok hrun
  have h1 := forall2_getD none [] (mapM_ok _ _ _ hvecs) sv hsv
  rw [hL] at h1
  cases hv : lib.vec L with
  | none =>
    exfalso
    simp only [hv] at h1
    cases h1
  | some u => exact ⟨u, rfl⟩

/-- **the writer layer at a mark**: the units of the last gate layer (us, with their slots) hold the called program's writer units
(wsP) and units of hidden value 0 (the other programs' writers, vetoed by their names); at a mark whose row is canonical for the
integer state val (whose final state sv picks the label), every entry after the layer is finite, +0 or nonzero, and has the value
`writerVal`: u_c 2^eZ where the label's answer vector u is not 0, the entry before elsewhere -/
theorem writer_layer_mark {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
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
    (hσ1 : ∀ c ∈ S, σ c ≤ 1)
    (hu : ∀ ju ∈ us, UnitOK C val d vq ju.2)
    (hreads : ∀ ju ∈ us, ∀ c : Fin d, ((ju.2.gate.lookup c.val).isSome ∨ (ju.2.up.lookup c.val).isSome) →
      c = a0 ∨ (c ∉ anchors ∧ c ∉ S))
    (hv0 : ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → c ∉ anchors ∧ c ∉ S ∧ val c.val = 0)
    (Cw : Ctx) (lib : AnsLib) (z : Lin) (labels : List (Option String)) (wsP : List (ℕ × SUnit))
    (hrun : writerUnits Cw lib z labels = .ok (wsP.map (·.2))) (hndP : (wsP.map (·.1)).Nodup)
    (hsub : ∀ e ∈ wsP, e ∈ us) (hoth : ∀ e ∈ us, e.1 ∉ wsP.map (·.1) → unitH C val e.2 = 0)
    (hCwa : Cw.anchor = C.anchor) (hCws : Cw.sig = C.sig) (hCd : Cw.d = d)
    (hna : Cw.nameCol ≠ Cw.anchor) (hca : Cw.constCol ≠ Cw.anchor) (hnexp : Cw.nameExp = CODE_EXP)
    (hname : val Cw.nameCol = 1) (hconst : val Cw.constCol = 1) (hz : FormOK Cw z)
    (sv : ℕ) (hzv : z.eval val = sv) (hzh : (sv : ℤ) ≤ z.hi.getD ((labels.length : ℤ) - 1)) (hsv : sv < labels.length)
    (heZ1 : 10 ≤ lib.eZ) (heZ2 : lib.eZ ≤ 90) :
    ∀ c, (K.layer grp (Cert.layerOf (toBlock us) vq d H G m F) x p c).fin ∧
      PZ (K.layer grp (Cert.layerOf (toBlock us) vq d H G m F) x p c) ∧
      (K.layer grp (Cert.layerOf (toBlock us) vq d H G m F) x p c).val = writerVal lib labels sv (x p c).val c.val := by
  classical
  obtain ⟨hres, hh⟩ := mark_hidden_all hK heps hd hsg grp us hnd vq hgf huf x p hattn anchors S sig hscale hsig σ C val a0 ha0
    hCa hCs ha haS hc hpz hrange hz2 hs hσ hu hreads hv0
  -- the row is at most 1 in size
  have hle : ∀ c, (x p c).fin ∧ |(x p c).val| ≤ 1 := by
    intro c
    by_cases hca' : c ∈ anchors
    · rw [ha c hca']
      exact ⟨Cert.bv_one.1, by rw [Cert.bv_one.2]; norm_num⟩
    by_cases hcs : c ∈ S
    · exact ⟨(hs c hcs).1, (hs c hcs).2.trans (hσ1 c hcs)⟩
    obtain ⟨h1, h2⟩ := hc c hca' hcs
    refine ⟨h1, ?_⟩
    rw [h2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-14:ℤ))]
    have h3 : |(val c.val : ℝ)| ≤ 255 := by exact_mod_cast hrange c.val
    have h4 : (2:ℝ) ^ (-14:ℤ) = 1 / 16384 := by norm_num
    rw [h4]
    linarith
  intro c
  obtain ⟨Ly, hLy⟩ : ∃ Ly, Ly = Cert.layerOf (toBlock us) vq d H G m F := ⟨_, rfl⟩
  rw [← hLy] at hres hh hdf ⊢
  obtain ⟨y, hy⟩ : ∃ y, y = K.res x (K.attnPart grp Ly x) := ⟨_, rfl⟩
  rw [← hy] at hres hh
  have hlayer : K.layer grp Ly x p c = K.res y (K.mlpPart Ly y) p c := by rw [hy]; rfl
  rw [hlayer]
  -- the products of the slots: the contribution of the called program's writer unit in the slot, 0 in every other slot
  have hprod : ∀ k : Fin F, (Ly.dn c k).val * (K.hidden Ly (K.norm Ly.n2 y) p k).val =
      ((wsP.lookup k.val).map fun w => ((SUnit.contrib Cw.sig Cw.anchor w val c.val : ℚ) : ℝ)).getD 0 := by
    intro k
    rw [(hh k).2.1]
    cases hl : us.lookup k.val with
    | none =>
      have hnone := lookup_none_nat us k.val hl
      have hwn : wsP.lookup k.val = none := by
        cases hw : wsP.lookup k.val with
        | none => rfl
        | some w => exact absurd (hsub _ (lookup_mem_nat wsP k.val w hw)) (hnone w)
      rw [hwn, hLy, (layer_empty (d := d) (H := H) (G := G) (m := m) us vq k hnone).2.2 c, val_zero16, zero_mul]
      rfl
    | some u =>
      have hm := lookup_mem_nat us k.val u hl
      rw [hLy, (layer_dn_val us hnd vq c k u hm (hu (k.val, u) hm).ok).2]
      show (((u.down.lookup c.val).getD 0 : ℚ) : ℝ) * ((unitH C val u : ℚ) : ℝ) = _
      rw [← Rat.cast_mul, ← contrib_unitH]
      by_cases hkw : k.val ∈ wsP.map (·.1)
      · obtain ⟨e, he, hek⟩ := List.mem_map.mp hkw
        have he' : (k.val, e.2) ∈ wsP := by rw [← hek]; exact he
        have hus := lookup_of_mem_nodup us k.val e.2 hnd (hsub _ he')
        rw [hl] at hus
        cases hus
        rw [lookup_of_mem_nodup wsP k.val _ hndP he']
        show ((SUnit.contrib C.sig C.anchor e.2 val c.val : ℚ) : ℝ) =
          ((SUnit.contrib Cw.sig Cw.anchor e.2 val c.val : ℚ) : ℝ)
        rw [hCws, hCwa]
      · rw [TB.lookup_none_of_not_mem k.val wsP hkw]
        show ((SUnit.contrib C.sig C.anchor u val c.val : ℚ) : ℝ) = 0
        rw [contrib_unitH, hoth (k.val, u) hm hkw, mul_zero, Rat.cast_zero]
  -- every product is 0 or of two normal numbers
  have hnrm : ∀ k : Fin F, (Ly.dn c k).val * (K.hidden Ly (K.norm Ly.n2 y) p k).val = 0 ∨
      (Nrm (Ly.dn c k) ∧ Nrm (K.hidden Ly (K.norm Ly.n2 y) p k)) := by
    intro k
    right
    refine ⟨?_, ?_⟩
    · rw [hLy]
      cases hl : us.lookup k.val with
      | none =>
        rw [(layer_empty (d := d) (H := H) (G := G) (m := m) us vq k (lookup_none_nat us k.val hl)).2.2 c]
        exact nrm_zero16
      | some u =>
        have hm := lookup_mem_nat us k.val u hl
        exact layer_dn_nrm us hnd vq c k u hm (hu (k.val, u) hm).ok
    · obtain ⟨kk, hk⟩ := (hh k).2.2
      unfold Nrm
      rw [hk]
      by_cases hk0 : kk = 0
      · left
        rw [hk0]
        simp
      · right
        have h1 : (1:ℝ) ≤ |(kk:ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        have h2 : (2:ℝ) ^ (-126:ℤ) ≤ 1 := by norm_num
        linarith
  have hlt : ∀ e ∈ wsP, e.1 < F := fun e he => hF e (hsub e he)
  have hcd : c.val < Cw.d := by rw [hCd]; exact c.isLt
  obtain ⟨hW1, hW2⟩ := TB.writer_mlp_mark hK hsd y p Cw lib z labels wsP hrun hndP hlt val hna hca hnexp hname hconst hz
    sv hzv hzh hsv (by linarith) heZ2 c hcd (hdf c) (fun k => (hh k).1) hprod hnrm
  have hy1 : (y p c).fin ∧ |(y p c).val| ≤ 1 := by rw [hres c]; exact hle c
  -- the entry where the writer adds 0
  have hzero : (K.mlpPart Ly y p c).fin → (K.mlpPart Ly y p c).val = 0 →
      (K.res y (K.mlpPart Ly y) p c).fin ∧ PZ (K.res y (K.mlpPart Ly y) p c) ∧
      (K.res y (K.mlpPart Ly y) p c).val = (x p c).val := by
    intro hf h0
    rcases hpz c with hx0 | hx0
    · have hy0 : y p c = 0#16 := by rw [hres c]; exact hx0
      have hr := M3.res_pz hK.toOk2 y (K.mlpPart Ly y) p c hy0 hf h0
      rw [hr, hx0]
      exact ⟨zero16_fin, Or.inl rfl, rfl⟩
    · have h120 : |(y p c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
        have h3 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
        rw [h3]
        have h4 : (1:ℝ) ≤ 2 ^ 120 := by norm_num
        linarith [hy1.2]
      obtain ⟨hr1, hr2⟩ := M3.res_exact hK.toOk2 y (K.mlpPart Ly y) p c hy1.1 hf hy1.1 (by rw [h0, add_zero]) h120
      refine ⟨hr1, Or.inr ?_, ?_⟩
      · rw [hr2, hres c]
        exact hx0
      · rw [hr2, hres c]
  cases hlab : labels.getD sv none with
  | none =>
    obtain ⟨hf, h0⟩ := hW2 hlab
    obtain ⟨r1, r2, r3⟩ := hzero hf h0
    refine ⟨r1, r2, ?_⟩
    rw [r3]
    simp only [writerVal, hlab]
  | some Lb =>
    obtain ⟨u, hvec⟩ := writer_vec_some Cw lib z labels _ hrun sv hsv Lb hlab
    obtain ⟨hf, hval⟩ := hW1 Lb u hlab hvec
    have hU : |u.getD c.val 0| ≤ 2 ^ 15 := by
      rcases TB.getD_default_or_mem u c.val 0 with h | h
      · rw [h]
        norm_num
      · have h2 := (TB.writer_vec_ok Cw lib z labels _ hrun sv hsv Lb hlab u hvec _ h).2
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h2
    by_cases hu0 : u.getD c.val 0 = 0
    · have h0 : (K.mlpPart Ly y p c).val = 0 := by
        rw [hval, hu0]
        simp
      obtain ⟨r1, r2, r3⟩ := hzero hf h0
      refine ⟨r1, r2, ?_⟩
      rw [r3]
      simp only [writerVal, hlab, hvec, hu0, eq_self_iff_true, if_true, ↓reduceIte]
    · have hch := TB.writer_res_ch hK y (K.mlpPart Ly y) p c hy1.1 hy1.2 hf (u.getD c.val 0) lib.eZ heZ1 (by linarith) hU
        hval
      have hv1 := hch.2.1 hu0
      refine ⟨hch.1, Or.inr ?_, ?_⟩
      · rw [hv1]
        exact mul_ne_zero (by exact_mod_cast hu0) (by positivity)
      · rw [hv1]
        simp only [writerVal, hlab, hvec, hu0, if_false, ↓reduceIte]

end VC
