/-
VC.FileAll: the gate layers of a valid file at all positions of a text.  On the rows after the reading layers (ordinary rows handed
on by every layer, S2; at every mark a canonical row for an integer state val0 whose name columns say which program is called):
every ordinary row is handed on, a mark that calls no program keeps its row, and at a mark that calls a program (`CalledOK`, the
writer `WriterOf` with the labels and the final value sv) the row after the gate layers holds `writerVal` of the canonical row of the
program's final state (`file_all`).
-/
import VC.FileCalled

open B16 NetSem NetSem2

namespace VC

theorem layerSlots_length (Fl : File) : Fl.layerSlots.length = Fl.depth + 1 - Fl.first := by
  unfold File.layerSlots
  rw [List.length_map, List.length_range]

theorem layerSlots_getD (Fl : File) (i : ℕ) (hi : i < Fl.depth + 1 - Fl.first) :
    Fl.layerSlots.getD i [] = Fl.slotsAt (Fl.first + i) := by
  unfold File.layerSlots
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- **the gate layers of a valid file at all positions of a text** -/
theorem file_all {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    {vq Kn Ks d H G m F : ℕ} (hK : K.Ok3 eps base m Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns d)
    (hsg : Sh2 Ws (Fin F) (Fin d)) (hsd : Sh2 Ws (Fin d) (Fin F)) (grp : Fin H → Fin G)
    (hm : Sz2 Ns (2 * m)) (hm2 : 2 * m ≤ 1024) (hsq : Sh2 Ws (Fin H × HD m) (Fin d))
    (hsk : Sh2 Ws (Fin G × HD m) (Fin d)) (hso : Sh2 Ws (Fin d) (Fin H × HD m))
    {Rd : Reading} {lib : AnsLib} {Fl : File}
    (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hRd : Rd.wfB vq d = true) (hfd : Fl.first ≤ Fl.depth)
    (hst : ∀ i < Fl.progs.length, ∀ st ∈ Fl.stages.getD i [], ∀ u ∈ st,
      UnitStatic Rd d vq (nameColOf Rd (Fl.progs.getD i default)) u)
    (hnc : ∀ i < Fl.progs.length, nameColOf Rd (Fl.progs.getD i default) ≠ Rd.anchor)
    (hncp : ∀ i < Fl.progs.length, nameColOf Rd (Fl.progs.getD i default) ∉ poolOf (hostC vq Kn Ks d F) Rd)
    (hfin : ∀ L, Fl.first ≤ L → L ≤ Fl.depth → (∀ j c, ((Cert.layerOf (toBlock (Fl.slotsAt L)) vq d H G m F).g j c).fin) ∧
      (∀ j c, ((Cert.layerOf (toBlock (Fl.slotsAt L)) vq d H G m F).u j c).fin) ∧
      (∀ c j, ((Cert.layerOf (toBlock (Fl.slotsAt L)) vq d H G m F).dn c j).fin))
    {T : ℕ} (hT : T ≤ Tmax) (x0 : Fin T → Fin d → B16) (isMark : Fin T → Prop)
    (anchors S : Finset (Fin d)) (hAn : ∀ c : Fin d, c ∈ anchors ↔ c.val ∈ Rd.anchors)
    (hSn : ∀ c : Fin d, c ∈ S ↔ c.val ∈ Rd.sepCols) (hscale : d = anchors.card * 4 ^ Rd.sig) (hsig : Rd.sig ≤ 5)
    (σ : Fin d → ℝ) (hσ : ∑ c ∈ S, σ c ^ 2 ≤ (2:ℝ) ^ (-20:ℤ)) (hσ1 : ∀ c ∈ S, σ c ≤ 1)
    (a0 : Fin d) (ha0 : a0 ∈ anchors) (ha0v : a0.val = Rd.anchor) (haS : ∀ a ∈ anchors, a ∉ S)
    (hx0 : ∀ j, ¬ isMark j → ∀ c, (x0 j c).fin ∧ |(x0 j c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (hrA : ∀ q, isMark q → ∀ a ∈ anchors, x0 q a = Cert.bv 16256)
    (hrS : ∀ q, isMark q → ∀ c ∈ S, (x0 q c).fin ∧ |(x0 q c).val| ≤ σ c ∧ PZ (x0 q c))
    (hord : ∀ L, Fl.first ≤ L → L ≤ Fl.depth → ∀ x : Fin T → Fin d → B16, (∀ j c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) →
      ∀ j, ¬ isMark j → x j = x0 j → K.layer grp (Cert.layerOf (toBlock (Fl.slotsAt L)) vq d H G m F) x j = x0 j)
    (val0 : Fin T → ℕ → ℤ) (hst0 : ∀ q, isMark q → ∀ c, x0 q c = canonRow Rd (x0 q) (val0 q) c)
    (hv1 : ∀ q, isMark q → ∀ c, |val0 q c| ≤ 1) (hvsq : ∀ q, isMark q → ∑ c : Fin d, (val0 q c.val) ^ 2 ≤ 2 ^ 19)
    (hvc : ∀ q, isMark q → val0 q Rd.constCol = 1)
    (hvv : ∀ q, isMark q → ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → val0 q c.val = 0)
    (callee : Fin T → Option ℕ) (hcl : ∀ q i, callee q = some i → i < Fl.progs.length)
    (hvn : ∀ q, isMark q → ∀ i < Fl.progs.length, callee q ≠ some i → val0 q (nameColOf Rd (Fl.progs.getD i default)) = 0)
    (hvn1 : ∀ q, isMark q → ∀ i, callee q = some i → val0 q (nameColOf Rd (Fl.progs.getD i default)) = 1)
    (clsF : Fin T → ℕ → String) (stF : Fin T → ℕ → ℕ → ℤ)
    (hC : ∀ q, isMark q → ∀ i, callee q = some i →
      CalledOK (hostC vq Kn Ks d F) Rd lib d vq (Fl.progs.getD i default) (Fl.stages.getD i []) (val0 q) (clsF q) (stF q))
    (labF : Fin T → List (Option String)) (svF : Fin T → ℕ)
    (hW : ∀ q, isMark q → ∀ i, callee q = some i →
      WriterOf Rd lib d (Fl.progs.getD i default) (Fl.stages.getD i []) (stF q ((Fl.stages.getD i []).length - 1))
        (labF q) (svF q))
    (heZ1 : 10 ≤ lib.eZ) (heZ2 : lib.eZ ≤ 90) :
    (∀ j, ¬ isMark j → gateRun K m F grp vq Fl.layerSlots x0 Fl.layerSlots.length j = x0 j) ∧
    (∀ q, isMark q → callee q = none → ∀ c,
      gateRun K m F grp vq Fl.layerSlots x0 Fl.layerSlots.length q c = canonRow Rd (x0 q) (val0 q) c) ∧
    (∀ q, isMark q → ∀ i, callee q = some i → ∀ c,
      (gateRun K m F grp vq Fl.layerSlots x0 Fl.layerSlots.length q c).fin ∧
      PZ (gateRun K m F grp vq Fl.layerSlots x0 Fl.layerSlots.length q c) ∧
      (gateRun K m F grp vq Fl.layerSlots x0 Fl.layerSlots.length q c).val =
        writerVal lib (labF q) (svF q) (canonRow Rd (x0 q) (stF q ((Fl.stages.getD i []).length - 1)) c).val c.val) := by
  obtain ⟨-, -, hlen1, hlen2, -, -, hpl, hdis⟩ := validB_spec hF
  have hlen : Fl.stages.length = Fl.place.length := by rw [hlen1, hlen2]
  have hca : (ctxR (hostC vq Kn Ks d F) Rd).anchor = Rd.anchor := rfl
  have hcs : (ctxR (hostC vq Kn Ks d F) Rd).sig = Rd.sig := rfl
  -- the gate layers
  have hN : Fl.layerSlots.length = Fl.depth - Fl.first + 1 := by rw [layerSlots_length]; omega
  have hGL : ∀ i, i ≤ Fl.depth - Fl.first → Fl.layerSlots.getD i [] = Fl.slotsAt (Fl.first + i) :=
    fun i hi => layerSlots_getD Fl i (by omega)
  have hstat : ∀ L, ((Fl.slotsAt L).map (·.1)).Nodup ∧ (∀ ju ∈ Fl.slotsAt L, ju.1 < F) :=
    fun L => ⟨slotsAt_nodup Fl hdis L, slotsAt_lt Fl F (blocks_fit hF) L⟩
  -- the states of the marks, by layer
  obtain ⟨st, hstd⟩ : ∃ st : Fin T → ℕ → ℕ → ℤ, ∀ q i, st q i = (match callee q with
      | none => val0 q
      | some i0 => stF q (cntL ((Fl.place.getD i0 []).map (·.1)) (Fl.first + i))) := ⟨_, fun _ _ => rfl⟩
  have hstN : ∀ q, callee q = none → ∀ i, st q i = val0 q := fun q h i => by simp only [hstd, h]
  have hstS : ∀ q i0, callee q = some i0 → ∀ i,
      st q i = stF q (cntL ((Fl.place.getD i0 []).map (·.1)) (Fl.first + i)) := fun q i0 h i => by simp only [hstd, h]
  -- the facts of the placement of a called program
  have hplace : ∀ i0, i0 < Fl.progs.length → cntL ((Fl.place.getD i0 []).map (·.1)) Fl.first = 0 ∧
      cntL ((Fl.place.getD i0 []).map (·.1)) Fl.depth = (Fl.stages.getD i0 []).length - 1 := by
    intro i0 hi0
    obtain ⟨hl, hlast, hinc, hge, -⟩ := hpl i0 hi0
    have hlast' : ((Fl.place.getD i0 []).map (·.1)).getLast? = some Fl.depth := by rw [List.getLast?_map]; exact hlast
    obtain ⟨-, hcd, -, -, -, -⟩ := place_facts _ hinc Fl.depth hlast'
    refine ⟨cntL_zero _ _ (fun b hb => ?_), by rw [hcd, List.length_map, hl]⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    exact hge e he
  -- the gate layers before the last
  have hrun := file_marks_run (C := ctxR (hostC vq Kn Ks d F) Rd) hK heps hd hsg hsd grp hm hm2 hsq hsk hso vq
    Fl.layerSlots (Fl.depth - Fl.first) (by omega)
    (fun i hi => by
      rw [hGL i (by omega)]
      exact ⟨(hstat _).1, (hstat _).2, (hfin _ (by omega) (by omega)).1, (hfin _ (by omega) (by omega)).2.1,
        (hfin _ (by omega) (by omega)).2.2⟩)
    hT x0 isMark Rd anchors S hAn hSn Rd.sig hscale hsig σ hσ hσ1 a0 ha0 ha0v rfl haS hx0 hrA hrS
    (fun i hi x hx j hj hxj => by rw [hGL i (by omega)]; exact hord _ (by omega) (by omega) x hx j hj hxj)
    st
    (fun q hq c => by
      cases hcq : callee q with
      | none => rw [hstN q hcq 0]; exact hst0 q hq c
      | some i0 =>
        rw [hstS q i0 hcq 0, Nat.add_zero, (hplace i0 (hcl q i0 hcq)).1, (hC q hq i0 hcq).start]
        exact hst0 q hq c)
    (fun i hi q hq => by
      rw [hGL i (by omega)]
      cases hcq : callee q with
      | none =>
        rw [hstN q hcq i, hstN q hcq (i + 1)]
        exact layers_none hF hRd hst hnc anchors S hAn hSn a0 ha0v (val0 q)
          (fun c => (hv1 q hq c).trans (by norm_num)) (hvsq q hq) (hvc q hq)
          (fun i' hi' => hvn q hq i' hi' (by rw [hcq]; simp)) (hvv q hq) _
      | some i0 =>
        rw [hstS q i0 hcq i, hstS q i0 hcq (i + 1), show Fl.first + (i + 1) = Fl.first + i + 1 by omega]
        exact layers_called hF hRd hst hnc hncp anchors S hAn hSn a0 ha0v i0 (hcl q i0 hcq) (val0 q) (clsF q) (stF q)
          (hC q hq i0 hcq) (hvc q hq)
          (fun i' hi' hne => hvn q hq i' hi' (fun h => hne (Option.some.inj (hcq.symm.trans h)).symm)) (hvv q hq) _
          (by omega))
  obtain ⟨hr1, hr2⟩ := hrun
  -- the last gate layer
  have hlastL : Fl.layerSlots.getD (Fl.depth - Fl.first) [] = Fl.slotsAt Fl.depth := by
    rw [hGL _ le_rfl, show Fl.first + (Fl.depth - Fl.first) = Fl.depth by omega]
  have hsucc := gateRun_succ K m F grp vq Fl.layerSlots x0 (Fl.depth - Fl.first) (by omega)
  rw [hlastL] at hsucc
  rw [hN, hsucc]
  obtain ⟨hl1, hl2, hl3⟩ := (hfin Fl.depth hfd le_rfl)
  have hlast := last_layer_run (C := ctxR (hostC vq Kn Ks d F) Rd) hK heps hd hsg hsd grp hm hm2 hsq hsk hso vq
    (Fl.slotsAt Fl.depth) (hstat _).1 (hstat _).2 hl1 hl2 hl3 hT x0
    (gateRun K m F grp vq Fl.layerSlots x0 (Fl.depth - Fl.first)) isMark Rd anchors S hAn hSn Rd.sig hscale hsig σ hσ hσ1
    a0 ha0 ha0v rfl haS hx0 hrA hrS (hord Fl.depth hfd le_rfl) hr1 (fun q => st q (Fl.depth - Fl.first)) hr2 lib
    (fun q => match callee q with
      | none => none
      | some _ => some (labF q, svF q)) val0
    (fun q hq hw => by
      cases hcq : callee q with
      | none =>
        rw [hstN q hcq]
        exact layers_none hF hRd hst hnc anchors S hAn hSn a0 ha0v (val0 q)
          (fun c => (hv1 q hq c).trans (by norm_num)) (hvsq q hq) (hvc q hq)
          (fun i' hi' => hvn q hq i' hi' (by rw [hcq]; simp)) (hvv q hq) _
      | some i0 => simp [hcq] at hw)
    (fun q hq labels sv hw => by
      cases hcq : callee q with
      | none => simp [hcq] at hw
      | some i0 =>
        simp only [hcq, Option.some.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        rw [hstS q i0 hcq, show Fl.first + (Fl.depth - Fl.first) = Fl.depth by omega, (hplace i0 (hcl q i0 hcq)).2]
        exact last_called hF hRd hst hnc hncp anchors S hAn hSn a0 ha0v i0 (hcl q i0 hcq) (val0 q) (clsF q) (stF q)
          (hC q hq i0 hcq) (hvc q hq) (hvn1 q hq i0 hcq)
          (fun i' hi' hne => hvn q hq i' hi' (by rw [hcq]; exact fun h => hne (Option.some.inj h).symm)) (hvv q hq)
          (labF q) (svF q) (hW q hq i0 hcq) heZ1 heZ2)
  obtain ⟨hL1, hL2, hL3⟩ := hlast
  refine ⟨fun j hj => hL1 j hj, fun q hq hcq c => ?_, fun q hq i0 hcq c => ?_⟩
  · exact hL2 q hq (by simp only [hcq]) c
  · have h := hL3 q hq (labF q) (svF q) (by simp only [hcq]) c
    rw [hstS q i0 hcq, show Fl.first + (Fl.depth - Fl.first) = Fl.depth by omega, (hplace i0 (hcl q i0 hcq)).2] at h
    exact h

end VC
