/-
VC.FileMark: the gate layers of a file at the marks of a text, on canonical rows.  The facts of one gate layer at a mark
(`MarkLayerOK`: the integer state, the units, the exact contributions) give the canonical row after the layer (`mark_layer_ok`);
over a list of gate layers, with every ordinary row handed on (S2) and every mark's facts, every mark's row stays canonical and every
ordinary row keeps its value (`file_marks_run`; the attention parts are 0 by G1 since every row stays small).
-/
import VC.MarkStep
import VC.FileSlots

open B16 NetSem NetSem2

namespace VC

/-- the facts of one gate layer (units us with their slots) at a mark whose integer state goes from val to val' -/
structure MarkLayerOK (Rd : Reading) (vq d : ℕ) (C : Ctx) (anchors S : Finset (Fin d)) (a0 : Fin d)
    (us : List (ℕ × SUnit)) (val val' : ℕ → ℤ) : Prop where
  range : ∀ c, |val c| ≤ 255
  range' : ∀ c, |val' c| ≤ 255
  sq : ∑ c : Fin d, (val c.val) ^ 2 ≤ 2 ^ 19
  units : ∀ ju ∈ us, UnitOK C val d vq ju.2
  reads : ∀ ju ∈ us, ∀ c : Fin d, ((ju.2.gate.lookup c.val).isSome ∨ (ju.2.up.lookup c.val).isSome) →
    c = a0 ∨ (c ∉ anchors ∧ c ∉ S)
  veto0 : ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → c ∉ anchors ∧ c ∉ S ∧ val c.val = 0
  int : ∀ ju ∈ us, ∀ c : Fin d, ∃ z : ℤ, SUnit.contrib C.sig C.anchor ju.2 val c.val = z * pow2 (-14)
  bud : ∀ c : Fin d, (us.map fun ju => |SUnit.contrib C.sig C.anchor ju.2 val c.val|).sum ≤ 2 ^ 24 * pow2 (-14)
  rep : ∀ c : Fin d, |(us.map fun ju => SUnit.contrib C.sig C.anchor ju.2 val c.val).sum| ≤ 256 * pow2 (-14)
  step : ∀ c : Fin d, (us.map fun ju => SUnit.contrib C.sig C.anchor ju.2 val c.val).sum =
    if c.val ∈ Rd.anchors ∨ c.val ∈ Rd.sepCols then 0 else ((val' c.val - val c.val : ℤ) : ℚ) * pow2 (-14)
  fresh : ∀ c : Fin d, val' c.val ≠ val c.val → val c.val = 0

/-- the entries of a canonical row are finite and at most 1 in size, when the reading row's separator entries are -/
theorem canonRow_le {d : ℕ} (Rd : Reading) (r : Fin d → B16) (val : ℕ → ℤ) (hrange : ∀ c, |val c| ≤ 255)
    (hrA : ∀ c : Fin d, c.val ∈ Rd.anchors → r c = Cert.bv 16256)
    (hrS : ∀ c : Fin d, c.val ∈ Rd.sepCols → (r c).fin ∧ |(r c).val| ≤ 1) (c : Fin d) :
    (canonRow Rd r val c).fin ∧ |(canonRow Rd r val c).val| ≤ 1 := by
  unfold canonRow
  split_ifs with h
  · rcases h with h | h
    · rw [hrA c h]
      exact ⟨Cert.bv_one.1, by rw [Cert.bv_one.2]; norm_num⟩
    · exact hrS c h
  · obtain ⟨h1, h2, -⟩ := codeBits_spec (val c.val) (hrange c.val)
    refine ⟨h1, ?_⟩
    rw [h2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-14:ℤ))]
    have h3 : |(val c.val : ℝ)| ≤ 255 := by exact_mod_cast hrange c.val
    have h4 : (2:ℝ) ^ (-14:ℤ) = 1 / 16384 := by norm_num
    rw [h4]
    linarith

/-- the rows after the first i gate layers of the slot lists GLs -/
def gateRun (K : Kernel) {d H G : ℕ} (m F : ℕ) (grp : Fin H → Fin G) (vq : ℕ) (GLs : List (List (ℕ × SUnit))) {T : ℕ}
    (x0 : Fin T → Fin d → B16) (i : ℕ) : Fin T → Fin d → B16 :=
  ((GLs.take i).map fun us => Cert.layerOf (toBlock us) vq d H G m F).foldl (fun y L => K.layer grp L y) x0

theorem gateRun_succ (K : Kernel) {d H G : ℕ} (m F : ℕ) (grp : Fin H → Fin G) (vq : ℕ) (GLs : List (List (ℕ × SUnit)))
    {T : ℕ} (x0 : Fin T → Fin d → B16) (i : ℕ) (hi : i < GLs.length) :
    gateRun K m F grp vq GLs x0 (i + 1) =
      K.layer grp (Cert.layerOf (toBlock (GLs.getD i [])) vq d H G m F) (gateRun K m F grp vq GLs x0 i) := by
  unfold gateRun
  rw [List.take_succ, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.foldl_append,
    List.map_singleton, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hi]

theorem gateRun_zero (K : Kernel) {d H G : ℕ} (m F : ℕ) (grp : Fin H → Fin G) (vq : ℕ) (GLs : List (List (ℕ × SUnit)))
    {T : ℕ} (x0 : Fin T → Fin d → B16) : gateRun K m F grp vq GLs x0 0 = x0 := by
  unfold gateRun
  simp

/-- **the gate layers of a file at the marks of a text**: every mark's row stays canonical for its integer states, every ordinary
row keeps its value -/
theorem file_marks_run {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    {d H G m F : ℕ} (hK : K.Ok3 eps base m Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns d)
    (hsg : Sh2 Ws (Fin F) (Fin d)) (hsd : Sh2 Ws (Fin d) (Fin F)) (grp : Fin H → Fin G)
    (hm : Sz2 Ns (2 * m)) (hm2 : 2 * m ≤ 1024) (hsq : Sh2 Ws (Fin H × HD m) (Fin d))
    (hsk : Sh2 Ws (Fin G × HD m) (Fin d)) (hso : Sh2 Ws (Fin d) (Fin H × HD m))
    (vq : ℕ) (GLs : List (List (ℕ × SUnit))) (n : ℕ) (hn : n ≤ GLs.length)
    (hstat : ∀ i < n, ((GLs.getD i []).map (·.1)).Nodup ∧ (∀ ju ∈ GLs.getD i [], ju.1 < F) ∧
      (∀ j c, ((Cert.layerOf (toBlock (GLs.getD i [])) vq d H G m F).g j c).fin) ∧
      (∀ j c, ((Cert.layerOf (toBlock (GLs.getD i [])) vq d H G m F).u j c).fin) ∧
      (∀ c j, ((Cert.layerOf (toBlock (GLs.getD i [])) vq d H G m F).dn c j).fin))
    {T : ℕ} (hT : T ≤ Tmax) (x0 : Fin T → Fin d → B16) (isMark : Fin T → Prop)
    (Rd : Reading) (anchors S : Finset (Fin d)) (hAn : ∀ c : Fin d, c ∈ anchors ↔ c.val ∈ Rd.anchors)
    (hSn : ∀ c : Fin d, c ∈ S ↔ c.val ∈ Rd.sepCols) (sig : ℕ) (hscale : d = anchors.card * 4 ^ sig) (hsig : sig ≤ 5)
    (σ : Fin d → ℝ) (hσ : ∑ c ∈ S, σ c ^ 2 ≤ (2:ℝ) ^ (-20:ℤ)) (hσ1 : ∀ c ∈ S, σ c ≤ 1)
    (C : Ctx) (a0 : Fin d) (ha0 : a0 ∈ anchors) (hCa : a0.val = C.anchor) (hCs : C.sig = sig)
    (haS : ∀ a ∈ anchors, a ∉ S)
    (hx0 : ∀ j, ¬ isMark j → ∀ c, (x0 j c).fin ∧ |(x0 j c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (hrA : ∀ q, isMark q → ∀ a ∈ anchors, x0 q a = Cert.bv 16256)
    (hrS : ∀ q, isMark q → ∀ c ∈ S, (x0 q c).fin ∧ |(x0 q c).val| ≤ σ c ∧ PZ (x0 q c))
    (hord : ∀ i < n, ∀ x : Fin T → Fin d → B16, (∀ j c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) →
      ∀ j, ¬ isMark j → x j = x0 j → K.layer grp (Cert.layerOf (toBlock (GLs.getD i [])) vq d H G m F) x j = x0 j)
    (st : Fin T → ℕ → ℕ → ℤ) (hst0 : ∀ q, isMark q → ∀ c, x0 q c = canonRow Rd (x0 q) (st q 0) c)
    (hlay : ∀ i < n, ∀ q, isMark q → MarkLayerOK Rd vq d C anchors S a0 (GLs.getD i []) (st q i) (st q (i + 1))) :
    (∀ j, ¬ isMark j → gateRun K m F grp vq GLs x0 n j = x0 j) ∧
    (∀ q, isMark q → ∀ c, gateRun K m F grp vq GLs x0 n q c = canonRow Rd (x0 q) (st q n) c) := by
  have key : ∀ k, k ≤ n → (∀ j, ¬ isMark j → gateRun K m F grp vq GLs x0 k j = x0 j) ∧
      (∀ q, isMark q → ∀ c, gateRun K m F grp vq GLs x0 k q c = canonRow Rd (x0 q) (st q k) c) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [gateRun_zero]
      exact ⟨fun j _ => rfl, fun q hq c => hst0 q hq c⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hkn : k < GLs.length := by omega
      rw [gateRun_succ K m F grp vq GLs x0 k hkn]
      have hbound : ∀ j c, (gateRun K m F grp vq GLs x0 k j c).fin ∧
          |(gateRun K m F grp vq GLs x0 k j c).val| ≤ (2:ℝ) ^ (56:ℤ) := by
        intro j c
        by_cases hj : isMark j
        · rw [ih2 j hj c]
          have h := canonRow_le Rd (x0 j) (st j k) (hlay k (by omega) j hj).range
            (fun c hc => hrA j hj c ((hAn c).mpr hc))
            (fun c hc => ⟨(hrS j hj c ((hSn c).mpr hc)).1,
              (hrS j hj c ((hSn c).mpr hc)).2.1.trans (hσ1 c ((hSn c).mpr hc))⟩) c
          exact ⟨h.1, h.2.trans (by norm_num)⟩
        · rw [ih1 j hj]
          exact hx0 j hj c
      obtain ⟨hs1, hs2, hgf, huf, hdf⟩ := hstat k (by omega)
      have hattn := gate_attn_zero (F := F) hK.toOk2 (by rw [heps]; norm_num) hd hm hm2 hsq hsk hso grp vq (GLs.getD k []) hT
        (gateRun K m F grp vq GLs x0 k) hbound
      refine ⟨fun j hj => hord k (by omega) _ hbound j hj (ih1 j hj), fun q hq c => ?_⟩
      have hL := hlay k (by omega) q hq
      exact mark_layer_step hK heps hd hsg hsd grp (GLs.getD k []) hs1 hs2 vq hgf huf hdf (gateRun K m F grp vq GLs x0 k) q
        (hattn q) Rd anchors S hAn hSn sig hscale hsig σ C a0 ha0 hCa hCs (x0 q) (hrA q hq) haS (hrS q hq) hσ
        (st q k) (st q (k + 1)) (ih2 q hq) hL.range hL.range' hL.sq hL.units hL.reads hL.veto0 (-14) (by norm_num)
        (by norm_num) hL.int hL.bud hL.rep hL.step hL.fresh c
  exact key n le_rfl

end VC
