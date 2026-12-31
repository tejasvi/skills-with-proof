/-
VC.FileRun: the last gate layer of a file at the marks of a text, and the rows after the added layers.
* `canon_facts`: a canonical row (VC.MarkRow) holds 1 at the anchors, the codes at 2^-14, the reading row's small separator entries,
  every entry +0 or nonzero;
* `writer_layer_canon`: the writer layer (`writer_layer_mark`) at a mark whose row is canonical, from the facts `WriterLayerOK`;
* `last_layer_run`: after the gate layers before the last every row is small; the last layer has no attention (G1), hands every
  ordinary row on (S2), keeps the canonical row of a mark whose layer facts hold (`mark_layer_step`) and writes the called program's
  answer at a mark whose writer facts hold;
* `afterAdded_eq`: the rows after the added layers are those after the gate layers on the rows after the reading layers;
* `layers_keep_rows`: a list of layers each of which hands on the rows of the ordinary positions (S2) hands them on, when the rows of
  the other positions stay small after every layer.
-/
import VC.FileMark
import VC.WriterLayer
import VC.Statement

open B16 NetSem NetSem2

namespace VC

/-- the entries of a canonical row: 1 at the anchors, the codes at 2^-14 elsewhere outside the separator columns, the reading row's
entries at the separator columns, every entry +0 or nonzero -/
theorem canon_facts {d T : ℕ} (Rd : Reading) (anchors S : Finset (Fin d)) (hAn : ∀ c : Fin d, c ∈ anchors ↔ c.val ∈ Rd.anchors)
    (hSn : ∀ c : Fin d, c ∈ S ↔ c.val ∈ Rd.sepCols) (σ : Fin d → ℝ) (r : Fin d → B16)
    (hrA : ∀ a ∈ anchors, r a = Cert.bv 16256) (hrS : ∀ c ∈ S, (r c).fin ∧ |(r c).val| ≤ σ c ∧ PZ (r c))
    (val : ℕ → ℤ) (hrange : ∀ c, |val c| ≤ 255) (x : Fin T → Fin d → B16) (p : Fin T)
    (hx : ∀ c, x p c = canonRow Rd r val c) :
    (∀ a ∈ anchors, x p a = Cert.bv 16256) ∧
    (∀ c, c ∉ anchors → c ∉ S → (x p c).fin ∧ (x p c).val = (val c.val : ℝ) * (2:ℝ) ^ (-14:ℤ)) ∧
    (∀ c ∈ S, (x p c).fin ∧ |(x p c).val| ≤ σ c) ∧ (∀ c, PZ (x p c)) := by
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
  have hsep : ∀ c ∈ S, x p c = r c := by
    intro c h
    rw [hx c]
    unfold canonRow
    rw [if_pos ((hAS c).mpr (Or.inr h))]
  have hone : (Cert.bv 16256).val ≠ 0 := by rw [Cert.bv_one.2]; norm_num
  refine ⟨ha, fun c h1 h2 => ?_, fun c h => ?_, fun c => ?_⟩
  · rw [hcode c h1 h2]
    exact ⟨(codeBits_spec _ (hrange _)).1, (codeBits_spec _ (hrange _)).2.1⟩
  · rw [hsep c h]
    exact ⟨(hrS c h).1, (hrS c h).2.1⟩
  · by_cases h1 : c ∈ anchors
    · rw [ha c h1]
      exact Or.inr hone
    · by_cases h2 : c ∈ S
      · rw [hsep c h2]
        exact (hrS c h2).2.2
      · rw [hcode c h1 h2]
        exact (codeBits_spec _ (hrange _)).2.2

/-- the facts of the last gate layer (units us with their slots) at a mark whose program is called, with the integer state val: the
called program's writer units (wsP, with their slots) among us, every other unit of hidden value 0 -/
structure WriterLayerOK (vq d : ℕ) (C : Ctx) (anchors S : Finset (Fin d)) (a0 : Fin d)
    (us : List (ℕ × SUnit)) (val : ℕ → ℤ) (lib : AnsLib) (labels : List (Option String)) (sv : ℕ) : Prop where
  range : ∀ c, |val c| ≤ 255
  sq : ∑ c : Fin d, (val c.val) ^ 2 ≤ 2 ^ 19
  units : ∀ ju ∈ us, UnitOK C val d vq ju.2
  reads : ∀ ju ∈ us, ∀ c : Fin d, ((ju.2.gate.lookup c.val).isSome ∨ (ju.2.up.lookup c.val).isSome) →
    c = a0 ∨ (c ∉ anchors ∧ c ∉ S)
  veto0 : ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → c ∉ anchors ∧ c ∉ S ∧ val c.val = 0
  writer : ∃ (Cw : Ctx) (z : Lin) (wsP : List (ℕ × SUnit)), writerUnits Cw lib z labels = .ok (wsP.map (·.2)) ∧
    (wsP.map (·.1)).Nodup ∧ (∀ e ∈ wsP, e ∈ us) ∧ (∀ e ∈ us, e.1 ∉ wsP.map (·.1) → unitH C val e.2 = 0) ∧
    Cw.anchor = C.anchor ∧ Cw.sig = C.sig ∧ Cw.d = d ∧ Cw.nameCol ≠ Cw.anchor ∧ Cw.constCol ≠ Cw.anchor ∧
    Cw.nameExp = CODE_EXP ∧ val Cw.nameCol = 1 ∧ val Cw.constCol = 1 ∧ FormOK Cw z ∧ z.eval val = sv ∧
    (sv : ℤ) ≤ z.hi.getD ((labels.length : ℤ) - 1) ∧ sv < labels.length
  eZ1 : 10 ≤ lib.eZ
  eZ2 : lib.eZ ≤ 90

/-- **the writer layer at a mark whose row is canonical** -/
theorem writer_layer_canon {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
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
    (σ : Fin d → ℝ) (hσ : ∑ c ∈ S, σ c ^ 2 ≤ (2:ℝ) ^ (-20:ℤ)) (hσ1 : ∀ c ∈ S, σ c ≤ 1)
    (C : Ctx) (a0 : Fin d) (ha0 : a0 ∈ anchors) (hCa : a0.val = C.anchor) (hCs : C.sig = sig)
    (r : Fin d → B16) (hrA : ∀ a ∈ anchors, r a = Cert.bv 16256) (haS : ∀ a ∈ anchors, a ∉ S)
    (hrS : ∀ c ∈ S, (r c).fin ∧ |(r c).val| ≤ σ c ∧ PZ (r c))
    (val : ℕ → ℤ) (hx : ∀ c, x p c = canonRow Rd r val c)
    (lib : AnsLib) (labels : List (Option String)) (sv : ℕ)
    (hW : WriterLayerOK vq d C anchors S a0 us val lib labels sv) :
    ∀ c, (K.layer grp (Cert.layerOf (toBlock us) vq d H G m F) x p c).fin ∧
      PZ (K.layer grp (Cert.layerOf (toBlock us) vq d H G m F) x p c) ∧
      (K.layer grp (Cert.layerOf (toBlock us) vq d H G m F) x p c).val =
        writerVal lib labels sv (canonRow Rd r val c).val c.val := by
  obtain ⟨ha, hc, hs, hpz⟩ := canon_facts Rd anchors S hAn hSn σ r hrA hrS val hW.range x p hx
  obtain ⟨Cw, z, wsP, hrun, hndP, hsub, hoth, hCwa, hCws, hCd, hna, hca, hnexp, hname, hconst, hz, hzv, hzh, hsv⟩ :=
    hW.writer
  intro c
  have h := writer_layer_mark hK heps hd hsg hsd grp us hnd hF vq hgf huf hdf x p hattn anchors S sig hscale hsig σ C val a0
    ha0 hCa hCs ha haS hc hpz hW.range hW.sq hs hσ hσ1 hW.units hW.reads hW.veto0 Cw lib z labels wsP hrun hndP hsub hoth
    hCwa hCws hCd hna hca hnexp hname hconst hz sv hzv hzh hsv hW.eZ1 hW.eZ2 c
  rw [← hx c]
  exact h

/-- **the last gate layer at the marks of a text**: on rows after the gate layers before it (ordinary rows as at the start, the
rows of the marks canonical), every ordinary row is handed on, every mark without a writer stays canonical, and every mark with the
called program's writer gets its answer -/
theorem last_layer_run {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    {d H G m F : ℕ} (hK : K.Ok3 eps base m Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns d)
    (hsg : Sh2 Ws (Fin F) (Fin d)) (hsd : Sh2 Ws (Fin d) (Fin F)) (grp : Fin H → Fin G)
    (hm : Sz2 Ns (2 * m)) (hm2 : 2 * m ≤ 1024) (hsq : Sh2 Ws (Fin H × HD m) (Fin d))
    (hsk : Sh2 Ws (Fin G × HD m) (Fin d)) (hso : Sh2 Ws (Fin d) (Fin H × HD m))
    (vq : ℕ) (us : List (ℕ × SUnit)) (hnd : (us.map (·.1)).Nodup) (hF : ∀ ju ∈ us, ju.1 < F)
    (hgf : ∀ j c, ((Cert.layerOf (toBlock us) vq d H G m F).g j c).fin)
    (huf : ∀ j c, ((Cert.layerOf (toBlock us) vq d H G m F).u j c).fin)
    (hdf : ∀ c j, ((Cert.layerOf (toBlock us) vq d H G m F).dn c j).fin)
    {T : ℕ} (hT : T ≤ Tmax) (x0 y : Fin T → Fin d → B16) (isMark : Fin T → Prop)
    (Rd : Reading) (anchors S : Finset (Fin d)) (hAn : ∀ c : Fin d, c ∈ anchors ↔ c.val ∈ Rd.anchors)
    (hSn : ∀ c : Fin d, c ∈ S ↔ c.val ∈ Rd.sepCols) (sig : ℕ) (hscale : d = anchors.card * 4 ^ sig) (hsig : sig ≤ 5)
    (σ : Fin d → ℝ) (hσ : ∑ c ∈ S, σ c ^ 2 ≤ (2:ℝ) ^ (-20:ℤ)) (hσ1 : ∀ c ∈ S, σ c ≤ 1)
    (C : Ctx) (a0 : Fin d) (ha0 : a0 ∈ anchors) (hCa : a0.val = C.anchor) (hCs : C.sig = sig)
    (haS : ∀ a ∈ anchors, a ∉ S)
    (hx0 : ∀ j, ¬ isMark j → ∀ c, (x0 j c).fin ∧ |(x0 j c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (hrA : ∀ q, isMark q → ∀ a ∈ anchors, x0 q a = Cert.bv 16256)
    (hrS : ∀ q, isMark q → ∀ c ∈ S, (x0 q c).fin ∧ |(x0 q c).val| ≤ σ c ∧ PZ (x0 q c))
    (hord : ∀ x : Fin T → Fin d → B16, (∀ j c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) →
      ∀ j, ¬ isMark j → x j = x0 j → K.layer grp (Cert.layerOf (toBlock us) vq d H G m F) x j = x0 j)
    (hy1 : ∀ j, ¬ isMark j → y j = x0 j)
    (st : Fin T → ℕ → ℤ) (hy2 : ∀ q, isMark q → ∀ c, y q c = canonRow Rd (x0 q) (st q) c)
    (lib : AnsLib) (wr : Fin T → Option (List (Option String) × ℕ)) (st' : Fin T → ℕ → ℤ)
    (hlay : ∀ q, isMark q → wr q = none → MarkLayerOK Rd vq d C anchors S a0 us (st q) (st' q))
    (hwr : ∀ q, isMark q → ∀ labels sv, wr q = some (labels, sv) →
      WriterLayerOK vq d C anchors S a0 us (st q) lib labels sv) :
    (∀ j, ¬ isMark j → K.layer grp (Cert.layerOf (toBlock us) vq d H G m F) y j = x0 j) ∧
    (∀ q, isMark q → wr q = none → ∀ c,
      K.layer grp (Cert.layerOf (toBlock us) vq d H G m F) y q c = canonRow Rd (x0 q) (st' q) c) ∧
    (∀ q, isMark q → ∀ labels sv, wr q = some (labels, sv) → ∀ c,
      (K.layer grp (Cert.layerOf (toBlock us) vq d H G m F) y q c).fin ∧
      PZ (K.layer grp (Cert.layerOf (toBlock us) vq d H G m F) y q c) ∧
      (K.layer grp (Cert.layerOf (toBlock us) vq d H G m F) y q c).val =
        writerVal lib labels sv (canonRow Rd (x0 q) (st q) c).val c.val) := by
  have hbound : ∀ j c, (y j c).fin ∧ |(y j c).val| ≤ (2:ℝ) ^ (56:ℤ) := by
    intro j c
    by_cases hj : isMark j
    · rw [hy2 j hj c]
      have hr : ∀ c, |st j c| ≤ 255 := by
        cases hw : wr j with
        | none => exact (hlay j hj hw).range
        | some ls => exact (hwr j hj ls.1 ls.2 hw).range
      have h := canonRow_le Rd (x0 j) (st j) hr (fun c hc => hrA j hj c ((hAn c).mpr hc))
        (fun c hc => ⟨(hrS j hj c ((hSn c).mpr hc)).1,
          (hrS j hj c ((hSn c).mpr hc)).2.1.trans (hσ1 c ((hSn c).mpr hc))⟩) c
      exact ⟨h.1, h.2.trans (by norm_num)⟩
    · rw [hy1 j hj]
      exact hx0 j hj c
  have hattn := gate_attn_zero (F := F) hK.toOk2 (by rw [heps]; norm_num) hd hm hm2 hsq hsk hso grp vq us hT y hbound
  refine ⟨fun j hj => hord y hbound j hj (hy1 j hj), fun q hq hw c => ?_, fun q hq labels sv hw c => ?_⟩
  · have hL := hlay q hq hw
    exact mark_layer_step hK heps hd hsg hsd grp us hnd hF vq hgf huf hdf y q (hattn q) Rd anchors S hAn hSn sig hscale hsig
      σ C a0 ha0 hCa hCs (x0 q) (hrA q hq) haS (hrS q hq) hσ (st q) (st' q) (hy2 q hq) hL.range hL.range' hL.sq hL.units
      hL.reads hL.veto0 (-14) (by norm_num) (by norm_num) hL.int hL.bud hL.rep hL.step hL.fresh c
  · exact writer_layer_canon hK heps hd hsg hsd grp us hnd hF vq hgf huf hdf y q (hattn q) Rd anchors S hAn hSn sig hscale
      hsig σ hσ hσ1 C a0 ha0 hCa hCs (x0 q) (hrA q hq) haS (hrS q hq) (st q) (hy2 q hq) lib labels sv
      (hwr q hq labels sv hw) c

/-- **the rows after the added layers** are those after the gate layers on the rows after the reading layers -/
theorem afterAdded_eq {V d H G m F : ℕ} (K : Kernel) (N : Net V d H G m F) (Rs : List (Layer d H G m F)) (mk : Fin V)
    (mrow : Fin d → B16) (vq : ℕ) (Fl : File) {T : ℕ} (ts : Fin T → Fin V) :
    Fl.afterAdded K N Rs mk mrow vq ts =
      gateRun K m F N.grp vq Fl.layerSlots (readOut K N Rs mk mrow ts) Fl.layerSlots.length := by
  unfold File.afterAdded File.added gateRun readOut
  rw [List.foldl_append, List.take_length]

/-- **a list of layers hands on the rows of the ordinary positions** when each layer does (on rows that are all small) and the rows
of the other positions stay small after every layer -/
theorem layers_keep_rows {d H G m F : ℕ} (K : Kernel) (grp : Fin H → Fin G) {T : ℕ} (isMark : Fin T → Prop)
    (E : Fin T → Fin d → B16) (hE : ∀ j, ¬ isMark j → ∀ c, (E j c).fin ∧ |(E j c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (Ls : List (Layer d H G m F)) (x0 : Fin T → Fin d → B16) (hx0 : ∀ j, ¬ isMark j → x0 j = E j)
    (hbd : ∀ i < Ls.length, ∀ q, isMark q → ∀ c,
      ((Ls.take i).foldl (fun y L => K.layer grp L y) x0 q c).fin ∧
      |((Ls.take i).foldl (fun y L => K.layer grp L y) x0 q c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (hkeep : ∀ L ∈ Ls, ∀ x : Fin T → Fin d → B16, (∀ j c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) →
      ∀ j, ¬ isMark j → x j = E j → K.layer grp L x j = E j) :
    ∀ i ≤ Ls.length, ∀ j, ¬ isMark j → (Ls.take i).foldl (fun y L => K.layer grp L y) x0 j = E j := by
  intro i
  induction i with
  | zero =>
    intro _ j hj
    simp only [List.take_zero, List.foldl_nil]
    exact hx0 j hj
  | succ i ih =>
    intro hi j hj
    have hil : i < Ls.length := by omega
    rw [List.take_succ, List.getElem?_eq_getElem hil, Option.toList_some, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    apply hkeep _ (List.getElem_mem hil)
    · intro j' c
      by_cases hj' : isMark j'
      · exact hbd i hil j' hj' c
      · rw [ih (by omega) j' hj']
        exact hE j' hj' c
    · exact hj
    · exact ih (by omega) j hj

end VC
