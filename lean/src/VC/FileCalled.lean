/-
VC.FileCalled: the facts of every gate layer of a valid file at a mark, by the program that the mark calls.
* `place_facts`: the layers of a program's stages are strictly increasing, the last one the file's last gate layer, so the stage in
  layer x is the one counted by the layers below x (`cntL`), an automaton stage below the last layer and the writer in it;
* `layers_called`: at a mark that calls the program of index i0, whose stages run through the integer states stA k (`CalledOK`),
  every gate layer x below the last has the facts `MarkLayerOK` from stA (cntL x) to stA (cntL (x + 1));
* `layers_none`: at a mark that calls no program of the file, every gate layer keeps the integer state.
-/
import VC.FileLayers
import VC.WriterBridge

open B16 NetSem NetSem2

namespace VC

theorem cntL_mono (l : List ℕ) {x y : ℕ} (h : x ≤ y) : cntL l x ≤ cntL l y := by
  unfold cntL
  apply List.countP_mono_left
  intro a _ ha
  simp only [decide_eq_true_eq] at ha ⊢
  omega

/-- the layers of the stages of a program of a valid file -/
theorem place_facts (ls : List ℕ) (hinc : incr ls = true) (depth : ℕ) (hlast : ls.getLast? = some depth) :
    0 < ls.length ∧ cntL ls depth = ls.length - 1 ∧ depth ∈ ls ∧
    (∀ x, x ∈ ls → cntL ls x < ls.length ∧ ls.getD (cntL ls x) 0 = x) ∧
    (∀ x, x ∈ ls → x < depth → cntL ls x + 1 < ls.length) ∧
    (∀ x, x ≤ depth → cntL ls x ≤ ls.length - 1) := by
  have hpos : 0 < ls.length := by
    cases ls with
    | nil => simp at hlast
    | cons a l => simp
  rw [List.getLast?_eq_getElem?] at hlast
  have hlt : ls.length - 1 < ls.length := by omega
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hlast
  have hcd : cntL ls depth = ls.length - 1 := by
    rw [← hlast]
    exact cntL_getElem ls hinc _ hlt
  have hmem : ∀ x, x ∈ ls → cntL ls x < ls.length ∧ ls.getD (cntL ls x) 0 = x := by
    intro x hx
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    have h1 := cntL_getElem ls hinc k hk
    rw [hkx] at h1
    rw [h1, List.getD_eq_getElem _ _ hk]
    exact ⟨hk, hkx⟩
  refine ⟨hpos, hcd, ?_, hmem, ?_, ?_⟩
  · rw [← hlast]
    exact List.getElem_mem hlt
  · intro x hx hxd
    obtain ⟨h1, h2⟩ := hmem x hx
    by_contra hcon
    have hk : cntL ls x = ls.length - 1 := by omega
    rw [hk, List.getD_eq_getElem _ _ hlt, hlast] at h2
    omega
  · intro x hx
    rw [← hcd]
    exact cntL_mono ls hx

/-- **the gate layers of a valid file below the last at a mark that calls the program of index i0** -/
theorem layers_called {vq Kn Ks d F : ℕ} {Rd : Reading} {lib : AnsLib} {Fl : File}
    (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hRd : Rd.wfB vq d = true)
    (hst : ∀ i < Fl.progs.length, ∀ st ∈ Fl.stages.getD i [], ∀ u ∈ st,
      UnitStatic Rd d vq (nameColOf Rd (Fl.progs.getD i default)) u)
    (hnc : ∀ i < Fl.progs.length, nameColOf Rd (Fl.progs.getD i default) ≠ Rd.anchor)
    (hncp : ∀ i < Fl.progs.length, nameColOf Rd (Fl.progs.getD i default) ∉ poolOf (hostC vq Kn Ks d F) Rd)
    (anchors S : Finset (Fin d)) (hAn : ∀ c : Fin d, c ∈ anchors ↔ c.val ∈ Rd.anchors)
    (hSn : ∀ c : Fin d, c ∈ S ↔ c.val ∈ Rd.sepCols) (a0 : Fin d) (ha0 : a0.val = Rd.anchor)
    (i0 : ℕ) (hi0 : i0 < Fl.progs.length) (val0 : ℕ → ℤ) (cls : ℕ → String) (stA : ℕ → ℕ → ℤ)
    (hC : CalledOK (hostC vq Kn Ks d F) Rd lib d vq (Fl.progs.getD i0 default) (Fl.stages.getD i0 []) val0 cls stA)
    (hconst : val0 Rd.constCol = 1)
    (hname : ∀ i < Fl.progs.length, i ≠ i0 → val0 (nameColOf Rd (Fl.progs.getD i default)) = 0)
    (hv0 : ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → val0 c.val = 0)
    (x : ℕ) (hx : x < Fl.depth) :
    MarkLayerOK Rd vq d (ctxR (hostC vq Kn Ks d F) Rd) anchors S a0 (Fl.slotsAt x)
      (stA (cntL ((Fl.place.getD i0 []).map (·.1)) x)) (stA (cntL ((Fl.place.getD i0 []).map (·.1)) (x + 1))) := by
  obtain ⟨-, -, hlen1, hlen2, -, -, hpl, -⟩ := validB_spec hF
  obtain ⟨hl, hlast, hinc, -, -⟩ := hpl i0 hi0
  obtain ⟨-, -, hnd, hcols, -, hsep⟩ := wfB_spec hRd
  obtain ⟨ls, hls⟩ : ∃ ls, ls = (Fl.place.getD i0 []).map (·.1) := ⟨_, rfl⟩
  have hlast' : ls.getLast? = some Fl.depth := by rw [hls, List.getLast?_map]; exact hlast
  rw [← hls] at hinc ⊢
  have hlsl : ls.length = (Fl.stages.getD i0 []).length := by rw [hls, List.length_map, hl]
  obtain ⟨-, -, -, hmem, hauto, hle⟩ := place_facts ls hinc Fl.depth hlast'
  have hnd' : ls.Nodup := incr_nodup ls hinc
  -- the pool holds no anchor, separator, constant or name column, and only columns with veto entry 0
  have hpoolA : ∀ c, c ∈ Rd.anchors ∨ c ∈ Rd.sepCols → c ∉ poolOf (hostC vq Kn Ks d F) Rd := by
    intro c hc hp
    simp only [poolOf, List.mem_filter] at hp
    obtain ⟨-, hp⟩ := hp
    rcases hc with hc | hc
    · have h1 : Rd.anchors.contains c = true := List.contains_iff_mem.mpr hc
      rw [h1] at hp
      simp at hp
    · have h1 : (Rd.cols ++ Rd.codes.flatMap fun cp => cp.cols.map (·.2)).contains c = true :=
        List.contains_iff_mem.mpr (List.mem_append_left _ (hsep c hc))
      rw [h1] at hp
      simp at hp
  have hpoolC : Rd.constCol ∉ poolOf (hostC vq Kn Ks d F) Rd := by
    intro hp
    simp only [poolOf, List.mem_filter] at hp
    obtain ⟨-, hp⟩ := hp
    obtain ⟨-, -, -, -, hcc, -⟩ := wfB_spec hRd
    have h1 : (Rd.cols ++ Rd.codes.flatMap fun cp => cp.cols.map (·.2)).contains Rd.constCol = true :=
      List.contains_iff_mem.mpr (List.mem_append_left _ hcc)
    rw [h1] at hp
    simp at hp
  have hpoolV : ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → c.val ∉ poolOf (hostC vq Kn Ks d F) Rd := by
    intro c hc hp
    simp only [poolOf, List.mem_filter] at hp
    obtain ⟨-, hp⟩ := hp
    have h1 : (hostC vq Kn Ks d F).vetoZero c.val = false := by
      show (Cert.fld vq c.val % 32768 == 0) = false
      simp [hc]
    rw [h1] at hp
    simp at hp
  -- the states keep every column outside the pool
  have hkeep : ∀ k, k < (Fl.stages.getD i0 []).length → ∀ c, c ∉ poolOf (hostC vq Kn Ks d F) Rd → stA k c = val0 c := by
    intro k hk c hc
    by_contra hne
    exact hc (hC.pool k hk c hne)
  have hk0 : cntL ls x < (Fl.stages.getD i0 []).length := by
    have := hle x hx.le
    have hpos : 0 < ls.length := (place_facts ls hinc Fl.depth hlast').1
    omega
  have hv0' : ∀ k, k < (Fl.stages.getD i0 []).length → ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → stA k c.val = 0 := by
    intro k hk c hc
    rw [hkeep k hk c.val (hpoolV c hc)]
    exact hv0 c hc
  have hname' : ∀ k, k < (Fl.stages.getD i0 []).length → ∀ i < Fl.progs.length, some i0 ≠ some i →
      stA k (nameColOf Rd (Fl.progs.getD i default)) = 0 := by
    intro k hk i hi hne
    have hii : i ≠ i0 := fun h => hne (by rw [h])
    rw [hkeep k hk _ (hncp i hi)]
    exact hname i hi hii
  by_cases hxl : x ∈ ls
  · -- the stage cntL x stands in layer x
    obtain ⟨hk1, -⟩ := hmem x hxl
    have hk2 := hauto x hxl hx
    have hsucc : cntL ls (x + 1) = cntL ls x + 1 := by rw [cntL_succ ls hnd' x, if_pos hxl]
    rw [hsucc]
    have hus : unitsAtL (Fl.stages.getD i0 []) (Fl.place.getD i0 []) x = (Fl.stages.getD i0 []).getD (cntL ls x) [] := by
      rw [unitsAtL_eq _ _ hl (by rw [← hls]; exact hinc) x, ← hls, if_pos hxl]
    exact layer_markOK hF hRd hst hnc anchors S hAn hSn a0 ha0 x (stA (cntL ls x)) (stA (cntL ls x + 1)) (some i0)
      ((Fl.stages.getD i0 []).getD (cntL ls x) []) (fun i h => by rw [← Option.some.inj h, hus]) (fun h => by cases h)
      (fun i h => by rw [← Option.some.inj h]; exact hi0) (hC.range _ hk0) (hC.range _ (by rw [← hlsl]; omega))
      (hC.sq _ hk0) (by rw [hkeep _ hk0 _ hpoolC]; exact hconst) (hname' _ hk0) (hv0' _ hk0)
      (hC.units _ (by rw [← hlsl]; omega)) (hC.int _ (by rw [← hlsl]; omega)) (hC.bud _ (by rw [← hlsl]; omega))
      (hC.step _ (by rw [← hlsl]; omega)) (hC.fresh _ (by rw [← hlsl]; omega))
      (fun ch hch => by
        rw [hkeep _ (by rw [← hlsl]; omega) ch (hpoolA ch hch), hkeep _ hk0 ch (hpoolA ch hch)])
  · -- no stage in layer x: nothing changes
    have hsucc : cntL ls (x + 1) = cntL ls x := by rw [cntL_succ ls hnd' x, if_neg hxl, add_zero]
    rw [hsucc]
    have hus : unitsAtL (Fl.stages.getD i0 []) (Fl.place.getD i0 []) x = [] := by
      rw [unitsAtL_eq _ _ hl (by rw [← hls]; exact hinc) x, ← hls, if_neg hxl]
    exact layer_markOK hF hRd hst hnc anchors S hAn hSn a0 ha0 x (stA (cntL ls x)) (stA (cntL ls x)) (some i0) []
      (fun i h => by rw [← Option.some.inj h, hus]) (fun h => by cases h)
      (fun i h => by rw [← Option.some.inj h]; exact hi0) (hC.range _ hk0) (hC.range _ hk0)
      (hC.sq _ hk0) (by rw [hkeep _ hk0 _ hpoolC]; exact hconst) (hname' _ hk0) (hv0' _ hk0)
      (fun u hu => by simp at hu) (fun u hu => by simp at hu) (fun ch => by simp only [List.map_nil, List.sum_nil]; exact mul_nonneg (by norm_num) (pow2_pos _).le)
      (fun ch => by simp) (fun ch h => absurd rfl h) (fun ch _ => rfl)

/-- **the gate layers of a valid file at a mark that calls no program of the file**: the integer state stays -/
theorem layers_none {vq Kn Ks d F : ℕ} {Rd : Reading} {lib : AnsLib} {Fl : File}
    (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hRd : Rd.wfB vq d = true)
    (hst : ∀ i < Fl.progs.length, ∀ st ∈ Fl.stages.getD i [], ∀ u ∈ st,
      UnitStatic Rd d vq (nameColOf Rd (Fl.progs.getD i default)) u)
    (hnc : ∀ i < Fl.progs.length, nameColOf Rd (Fl.progs.getD i default) ≠ Rd.anchor)
    (anchors S : Finset (Fin d)) (hAn : ∀ c : Fin d, c ∈ anchors ↔ c.val ∈ Rd.anchors)
    (hSn : ∀ c : Fin d, c ∈ S ↔ c.val ∈ Rd.sepCols) (a0 : Fin d) (ha0 : a0.val = Rd.anchor)
    (val0 : ℕ → ℤ) (hrange : ∀ c, |val0 c| ≤ 255) (hsq : ∑ c : Fin d, (val0 c.val) ^ 2 ≤ 2 ^ 19)
    (hconst : val0 Rd.constCol = 1)
    (hname : ∀ i < Fl.progs.length, val0 (nameColOf Rd (Fl.progs.getD i default)) = 0)
    (hv0 : ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → val0 c.val = 0) (x : ℕ) :
    MarkLayerOK Rd vq d (ctxR (hostC vq Kn Ks d F) Rd) anchors S a0 (Fl.slotsAt x) val0 val0 :=
  layer_markOK hF hRd hst hnc anchors S hAn hSn a0 ha0 x val0 val0 none [] (fun i h => by cases h) (fun _ => rfl)
    (fun i h => by cases h) hrange hrange hsq hconst (fun i hi _ => hname i hi) hv0 (fun u hu => by simp at hu)
    (fun u hu => by simp at hu)
    (fun ch => by simp only [List.map_nil, List.sum_nil]; exact mul_nonneg (by norm_num) (pow2_pos _).le)
    (fun ch => by simp) (fun ch h => absurd rfl h) (fun ch _ => rfl)

theorem pool_not_AS {vq Kn Ks d F : ℕ} (Rd : Reading) (hRd : Rd.wfB vq d = true) :
    ∀ c, c ∈ Rd.anchors ∨ c ∈ Rd.sepCols → c ∉ poolOf (hostC vq Kn Ks d F) Rd := by
  obtain ⟨-, -, -, -, -, hsep⟩ := wfB_spec hRd
  intro c hc hp
  simp only [poolOf, List.mem_filter] at hp
  obtain ⟨-, hp⟩ := hp
  rcases hc with hc | hc
  · have h1 : Rd.anchors.contains c = true := List.contains_iff_mem.mpr hc
    rw [h1] at hp
    simp at hp
  · have h1 : (Rd.cols ++ Rd.codes.flatMap fun cp => cp.cols.map (·.2)).contains c = true :=
      List.contains_iff_mem.mpr (List.mem_append_left _ (hsep c hc))
    rw [h1] at hp
    simp at hp

theorem pool_not_const {vq Kn Ks d F : ℕ} (Rd : Reading) (hRd : Rd.wfB vq d = true) :
    Rd.constCol ∉ poolOf (hostC vq Kn Ks d F) Rd := by
  obtain ⟨-, -, -, -, hcc, -⟩ := wfB_spec hRd
  intro hp
  simp only [poolOf, List.mem_filter] at hp
  obtain ⟨-, hp⟩ := hp
  have h1 : (Rd.cols ++ Rd.codes.flatMap fun cp => cp.cols.map (·.2)).contains Rd.constCol = true :=
    List.contains_iff_mem.mpr (List.mem_append_left _ hcc)
  rw [h1] at hp
  simp at hp

theorem pool_veto {vq Kn Ks d F : ℕ} (Rd : Reading) :
    ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → c.val ∉ poolOf (hostC vq Kn Ks d F) Rd := by
  intro c hc hp
  simp only [poolOf, List.mem_filter] at hp
  obtain ⟨-, hp⟩ := hp
  have h1 : (hostC vq Kn Ks d F).vetoZero c.val = false := by
    show (Cert.fld vq c.val % 32768 == 0) = false
    simp [hc]
  rw [h1] at hp
  simp at hp

/-- every slot of a layer of a valid file holds a unit of a stage of a program placed there, with its static facts and checks -/
theorem slot_info {vq Kn Ks d F : ℕ} {Rd : Reading} {lib : AnsLib} {Fl : File}
    (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true)
    (hst : ∀ i < Fl.progs.length, ∀ st ∈ Fl.stages.getD i [], ∀ u ∈ st,
      UnitStatic Rd d vq (nameColOf Rd (Fl.progs.getD i default)) u) (L : ℕ) (ju : ℕ × SUnit)
    (hju : ju ∈ Fl.slotsAt L) :
    ∃ i < Fl.progs.length, ju ∈ slotsOf (Fl.stages.getD i []) (Fl.place.getD i []) L ∧
      ju.2 ∈ unitsAtL (Fl.stages.getD i []) (Fl.place.getD i []) L ∧
      UnitStatic Rd d vq (nameColOf Rd (Fl.progs.getD i default)) ju.2 ∧ ju.2.ok = true ∧
      SUnit.gateBudgetOK Rd.sig Rd.anchor (nameColOf Rd (Fl.progs.getD i default)) Rd.constCol ju.2 = true ∧
      SUnit.upBudgetOK Rd.sig Rd.anchor ju.2 = true ∧
      SUnit.readsOK (readCols (hostC vq Kn Ks d F) Rd) ju.2 = true := by
  obtain ⟨-, -, hlen1, -, -, hps, -, -⟩ := validB_spec hF
  obtain ⟨i, hi, -, hjs⟩ := mem_slotsAt_idx Fl L ju hju
  have hu := mem_slotsOf_units _ _ L ju hjs
  have hip : i < Fl.progs.length := by omega
  obtain ⟨s, hs, hus⟩ := mem_unitsAtL _ _ L ju.2 hu
  obtain ⟨c1, c2, c3, c4⟩ := progStages_checks (hps i hip) s hs ju.2 hus
  exact ⟨i, hip, hjs, hu, hst i hip s hs ju.2 hus, c1, c2, c3, c4⟩

/-- **the last gate layer of a valid file at a mark that calls the program of index i0**: its writer writes -/
theorem last_called {vq Kn Ks d F : ℕ} {Rd : Reading} {lib : AnsLib} {Fl : File}
    (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hRd : Rd.wfB vq d = true)
    (hst : ∀ i < Fl.progs.length, ∀ st ∈ Fl.stages.getD i [], ∀ u ∈ st,
      UnitStatic Rd d vq (nameColOf Rd (Fl.progs.getD i default)) u)
    (hnc : ∀ i < Fl.progs.length, nameColOf Rd (Fl.progs.getD i default) ≠ Rd.anchor)
    (hncp : ∀ i < Fl.progs.length, nameColOf Rd (Fl.progs.getD i default) ∉ poolOf (hostC vq Kn Ks d F) Rd)
    (anchors S : Finset (Fin d)) (hAn : ∀ c : Fin d, c ∈ anchors ↔ c.val ∈ Rd.anchors)
    (hSn : ∀ c : Fin d, c ∈ S ↔ c.val ∈ Rd.sepCols) (a0 : Fin d) (ha0 : a0.val = Rd.anchor)
    (i0 : ℕ) (hi0 : i0 < Fl.progs.length) (val0 : ℕ → ℤ) (cls : ℕ → String) (stA : ℕ → ℕ → ℤ)
    (hC : CalledOK (hostC vq Kn Ks d F) Rd lib d vq (Fl.progs.getD i0 default) (Fl.stages.getD i0 []) val0 cls stA)
    (hconst : val0 Rd.constCol = 1) (hname1 : val0 (nameColOf Rd (Fl.progs.getD i0 default)) = 1)
    (hname : ∀ i < Fl.progs.length, i ≠ i0 → val0 (nameColOf Rd (Fl.progs.getD i default)) = 0)
    (hv0 : ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → val0 c.val = 0)
    (labels : List (Option String)) (sv : ℕ)
    (hW : WriterOf Rd lib d (Fl.progs.getD i0 default) (Fl.stages.getD i0 [])
      (stA ((Fl.stages.getD i0 []).length - 1)) labels sv)
    (heZ1 : 10 ≤ lib.eZ) (heZ2 : lib.eZ ≤ 90) :
    WriterLayerOK vq d (ctxR (hostC vq Kn Ks d F) Rd) anchors S a0 (Fl.slotsAt Fl.depth)
      (stA ((Fl.stages.getD i0 []).length - 1)) lib labels sv := by
  obtain ⟨-, -, hlen1, hlen2, -, -, hpl, -⟩ := validB_spec hF
  obtain ⟨hl, hlast, hinc, -, -⟩ := hpl i0 hi0
  obtain ⟨hanc, -, hnd, hcols, -, -⟩ := wfB_spec hRd
  obtain ⟨ls, hls⟩ : ∃ ls, ls = (Fl.place.getD i0 []).map (·.1) := ⟨_, rfl⟩
  have hlast' : ls.getLast? = some Fl.depth := by rw [hls, List.getLast?_map]; exact hlast
  have hinc' : incr ls = true := by rw [hls]; exact hinc
  have hlsl : ls.length = (Fl.stages.getD i0 []).length := by rw [hls, List.length_map, hl]
  obtain ⟨hpos, hcd, hdm, -, -, -⟩ := place_facts ls hinc' Fl.depth hlast'
  have hk : (Fl.stages.getD i0 []).length - 1 < (Fl.stages.getD i0 []).length := by omega
  have hca : Rd.constCol ≠ Rd.anchor := by
    intro h
    rw [List.nodup_append] at hnd
    exact hnd.2.2 _ hanc _ (List.mem_cons_self) h.symm
  have hkeep : ∀ c, c ∉ poolOf (hostC vq Kn Ks d F) Rd → stA ((Fl.stages.getD i0 []).length - 1) c = val0 c := by
    intro c hc
    by_contra hne
    exact hc (hC.pool _ hk c hne)
  have hus : unitsAtL (Fl.stages.getD i0 []) (Fl.place.getD i0 []) Fl.depth =
      (Fl.stages.getD i0 []).getD ((Fl.stages.getD i0 []).length - 1) [] := by
    rw [unitsAtL_eq _ _ hl hinc Fl.depth, ← hls, if_pos hdm, hcd, hlsl]
  have hdm' : Fl.depth ∈ (Fl.place.getD i0 []).map (·.1) := by rw [← hls]; exact hdm
  obtain ⟨Cw, z, hrun, hCa, hCs, hCd, hCn, hCc, hCe, hz, hzv, hzh, hsv⟩ := hW
  refine ⟨hC.range _ hk, hC.sq _ hk, fun ju hju => ?_, fun ju hju => ?_, fun c hc => ?_, ?_, heZ1, heZ2⟩
  · -- units
    obtain ⟨i, hip, -, hu, hsu, c1, c2, c3, -⟩ := slot_info hF hst Fl.depth ju hju
    by_cases hii : i = i0
    · subst hii
      rw [hus] at hu
      exact hC.wunits ju.2 hu
    · exact unitOK_vetoed _ Rd hsu c1 c2 c3 (hnc i hip) hca _ (hC.range _ hk)
        (by rw [hkeep _ (hncp i hip)]; exact hname i hip hii) (by rw [hkeep _ (pool_not_const Rd hRd)]; exact hconst)
  · -- reads
    obtain ⟨i, -, -, -, -, -, -, -, c4⟩ := slot_info hF hst Fl.depth ju hju
    exact reads_of_check Rd hRd anchors S hAn hSn a0 ha0 ju.2 c4
  · -- veto
    refine ⟨fun ha => hc ?_, fun hs => hc ?_, ?_⟩
    · exact (hcols c.val (List.mem_append_left _ ((hAn c).mp ha))).2
    · exact (hcols c.val (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ ((hSn c).mp hs))))).2
    · rw [hkeep _ (pool_veto Rd c hc)]
      exact hv0 c hc
  · -- the writer
    refine ⟨Cw, z, slotsOf (Fl.stages.getD i0 []) (Fl.place.getD i0 []) Fl.depth, ?_, ?_, ?_, ?_, hCa, hCs, hCd,
      by rw [hCn, hCa]; exact hnc i0 hi0, by rw [hCc, hCa]; exact hca, hCe,
      by rw [hCn, hkeep _ (hncp i0 hi0)]; exact hname1,
      by rw [hCc, hkeep _ (pool_not_const Rd hRd)]; exact hconst, hz, hzv, hzh, hsv⟩
    · rw [unitsAtL_slotsOf _ _ hl hinc Fl.depth, hus]
      exact hrun
    · -- the writer's slots are distinct
      rw [slotsOf_eq _ _ hl hinc Fl.depth, if_pos hdm']
      have h := nodup_contL Fl.depth
        ((Fl.stages.getD i0 []).getD (cntL ((Fl.place.getD i0 []).map (·.1)) Fl.depth) [],
          (Fl.depth, ((Fl.place.getD i0 []).getD (cntL ((Fl.place.getD i0 []).map (·.1)) Fl.depth) (0, 0)).2))
      unfold contL at h
      rw [if_pos (by simp)] at h
      exact h
    · -- the writer's slots are slots of the layer
      intro e he
      rw [slotsAt_eq, List.mem_flatMap]
      refine ⟨(Fl.stages.getD i0 [], Fl.place.getD i0 []), ?_, he⟩
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact List.mem_iff_getElem.mpr ⟨i0, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩
    · -- every other unit of the layer is vetoed
      intro e he hne
      obtain ⟨i, hip, hes, -, hsu, -, -, -, -⟩ := slot_info hF hst Fl.depth e he
      by_cases hii : i = i0
      · subst hii
        exact absurd (List.mem_map_of_mem hes) hne
      · obtain ⟨Cu, gL, uL, down, hmk, -, -, hnc', hcc', hca', hcs', -⟩ := hsu.made
        exact unitH_vetoed (ctxR (hostC vq Kn Ks d F) Rd) _ e.2 Cu gL uL down hmk (by rw [hnc', hca']; exact hnc i hip)
          (by rw [hcc', hca']; exact hca) hca' hcs' (hC.range _ hk)
          (by rw [hnc', hkeep _ (hncp i hip)]; exact hname i hip hii)
          (by rw [hcc', hkeep _ (pool_not_const Rd hRd)]; exact hconst)

end VC
