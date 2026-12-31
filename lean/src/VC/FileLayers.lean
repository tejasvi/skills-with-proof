/-
VC.FileLayers: the facts of one gate layer of a valid file at a mark.
* `progStages_checks`, `wfB_spec`: what `progStages` checks of every unit, and what `Reading.wfB` says;
* `hN_le`, `budG_of_check`, `budU_of_check`: the 24-bit budgets of a unit at a mark from the checks;
* `unitOK_vetoed`: `UnitOK` of a unit whose program is not called (its name column holds 0);
* `reads_of_check`: a unit reads only the anchor and columns off the anchors and the separator columns;
* `layer_markOK`: `MarkLayerOK` of a layer of the file at a mark where at most one program (index i0) runs, from the static facts of
  every program and the facts of the called program's units in the layer.
-/
import VC.FileStatic
import VC.NameVeto

open B16 NetSem NetSem2

namespace VC

/-- the checks that `progStages` makes of every unit -/
theorem progStages_checks {M : HostC} {Rd : Reading} {lib : AnsLib} {P : Prog} {stages : List (List SUnit)}
    (h : progStages M Rd lib P = .ok stages) :
    ∀ st ∈ stages, ∀ u ∈ st, u.ok = true ∧ SUnit.gateBudgetOK Rd.sig Rd.anchor (nameColOf Rd P) Rd.constCol u = true ∧
      SUnit.upBudgetOK Rd.sig Rd.anchor u = true ∧ SUnit.readsOK (readCols M Rd) u = true := by
  unfold progStages at h
  obtain ⟨⟨st0, s⟩, hb, h2⟩ := bind_ok h
  dsimp only at h2
  split_ifs at h2 with c1 c2 c3 c4 c5 c6 <;> try (cases h2; done)
  cases h2
  have k3 : ∀ st ∈ stages, ∀ u ∈ st, u.ok = true := by simpa using c3
  have k4 : ∀ st ∈ stages, ∀ u ∈ st, SUnit.gateBudgetOK Rd.sig Rd.anchor (nameColOf Rd P) Rd.constCol u = true := by
    simpa [nameColOf] using c4
  have k5 : ∀ st ∈ stages, ∀ u ∈ st, SUnit.upBudgetOK Rd.sig Rd.anchor u = true := by simpa using c5
  have k6 : ∀ st ∈ stages, ∀ u ∈ st, SUnit.readsOK (readCols M Rd) u = true := by simpa using c6
  intro st hst u hu
  exact ⟨k3 st hst u hu, k4 st hst u hu, k5 st hst u hu, k6 st hst u hu⟩

/-- the check of distinct columns that `progStages` makes of every unit -/
theorem progStages_keys {M : HostC} {Rd : Reading} {lib : AnsLib} {P : Prog} {stages : List (List SUnit)}
    (h : progStages M Rd lib P = .ok stages) :
    ∀ st ∈ stages, ∀ u ∈ st, (u.gate.map (·.1)).Nodup ∧ (u.up.map (·.1)).Nodup := by
  unfold progStages at h
  obtain ⟨⟨st0, s⟩, hb, h2⟩ := bind_ok h
  dsimp only at h2
  split_ifs at h2 with c1 c2 c3 c4 c5 c6 c7 <;> try (cases h2; done)
  cases h2
  have k7 : ∀ st ∈ stages, ∀ u ∈ st, SUnit.keysOK u = true := by simpa using c7
  intro st hst u hu
  have h := k7 st hst u hu
  unfold SUnit.keysOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- the stages and the builder's state of a program that `progStages` accepts, with the added bound of Template A -/
theorem progStages_build {M : HostC} {Rd : Reading} {lib : AnsLib} {P : Prog} {stages : List (List SUnit)}
    (h : progStages M Rd lib P = .ok stages) : ∃ s, buildProgramP M Rd lib (poolOf M Rd) P = .ok (stages, s) ∧
      ∀ Pa, P = .A Pa → Rd.codes.length + 1 + s.used.length * (Pa.S - 1) ^ 2 ≤ 2 ^ 19 := by
  unfold progStages at h
  obtain ⟨⟨st0, s⟩, hb, h2⟩ := bind_ok h
  dsimp only at h2
  split_ifs at h2 with c1 c2 c3 c4 c5 c6 c7 <;> try (cases h2; done)
  cases h2
  refine ⟨s, hb, fun Pa hPa => ?_⟩
  subst hPa
  simpa using c2

/-- what a well-formed reading interface says -/
theorem wfB_spec {Rd : Reading} {vq d : ℕ} (h : Rd.wfB vq d = true) :
    Rd.anchor ∈ Rd.anchors ∧ (∀ cp ∈ Rd.codes, cp.exp = -14 ∧ (cp.cols.map (·.1)).Nodup) ∧
    (Rd.anchors ++ Rd.constCol :: (Rd.allCodeCols ++ Rd.sepCols)).Nodup ∧
    (∀ c ∈ Rd.anchors ++ Rd.constCol :: (Rd.allCodeCols ++ Rd.sepCols), c < d ∧ Cert.fld vq c % 32768 = 0) ∧
    Rd.constCol ∈ Rd.cols ∧ (∀ c ∈ Rd.sepCols, c ∈ Rd.cols) := by
  unfold Reading.wfB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, h3⟩, h4⟩, -⟩, h6⟩, h7⟩, h8⟩, h9⟩, -⟩ := h
  refine ⟨h3, h4, h6, fun c hc => ?_, h8, h9⟩
  have := h7 c hc
  simpa using this

/-- the reading row alone meets uniform bound 1 -/
theorem wfB_codes {Rd : Reading} {vq d : ℕ} (h : Rd.wfB vq d = true) : Rd.codes.length + 1 ≤ 2 ^ 19 := by
  unfold Reading.wfB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- the normalised entry of a column at a mark is at most the factor of the gate budget -/
theorem hN_le (M : HostC) (Rd : Reading) (val : ℕ → ℤ) (nc : ℕ) (hrange : ∀ c, |val c| ≤ 255)
    (hname : |val nc| ≤ 1) (hconst : |val Rd.constCol| ≤ 1) (c : ℕ) :
    |hN (ctxR M Rd) val c| ≤ (if c = Rd.anchor then pow2 Rd.sig else if c = nc ∨ c = Rd.constCol then
      pow2 ((Rd.sig : ℤ) - 14) else 255 * pow2 ((Rd.sig : ℤ) - 14)) := by
  have hp := pow2_pos ((Rd.sig : ℤ) - 14)
  unfold hN
  rw [show (ctxR M Rd).anchor = Rd.anchor from rfl, show (ctxR M Rd).sig = Rd.sig from rfl]
  by_cases ha : c = Rd.anchor
  · rw [if_pos ha, if_pos ha, abs_of_pos (pow2_pos _)]
  · rw [if_neg ha, if_neg ha, abs_mul, abs_of_pos hp]
    by_cases hnc : c = nc ∨ c = Rd.constCol
    · rw [if_pos hnc]
      have h1 : |(val c : ℚ)| ≤ 1 := by
        rcases hnc with h | h
        · rw [h]; exact_mod_cast hname
        · rw [h]; exact_mod_cast hconst
      nlinarith [abs_nonneg (val c : ℚ)]
    · rw [if_neg hnc]
      have h1 : |(val c : ℚ)| ≤ 255 := by exact_mod_cast hrange c
      nlinarith [abs_nonneg (val c : ℚ)]

/-- the gate budget of a unit at a mark, from the check -/
theorem budG_of_check (M : HostC) (Rd : Reading) (val : ℕ → ℤ) (nc : ℕ) (hrange : ∀ c, |val c| ≤ 255)
    (hname : |val nc| ≤ 1) (hconst : |val Rd.constCol| ≤ 1) (u : SUnit)
    (hgb : SUnit.gateBudgetOK Rd.sig Rd.anchor nc Rd.constCol u = true) :
    (u.gate.map fun e => |e.2 * hN (ctxR M Rd) val e.1|).sum ≤ 2 ^ 31 := by
  unfold SUnit.gateBudgetOK at hgb
  have h := of_decide_eq_true hgb
  refine le_trans (TB.sum_le_sumW _ _ u.gate fun e _ => ?_) h
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hN_le M Rd val nc hrange hname hconst e.1) (abs_nonneg _)

/-- the up budget of a unit at a mark, from the check -/
theorem budU_of_check (M : HostC) (Rd : Reading) (val : ℕ → ℤ) (hrange : ∀ c, |val c| ≤ 255) (u : SUnit)
    (hub : SUnit.upBudgetOK Rd.sig Rd.anchor u = true) :
    (u.up.map fun e => |e.2 * hN (ctxR M Rd) val e.1|).sum ≤ 2 ^ 24 := by
  unfold SUnit.upBudgetOK at hub
  have h := of_decide_eq_true hub
  refine le_trans (TB.sum_le_sumW _ _ u.up fun e _ => ?_) h
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hp := pow2_pos ((Rd.sig : ℤ) - 14)
  unfold hN
  rw [show (ctxR M Rd).anchor = Rd.anchor from rfl, show (ctxR M Rd).sig = Rd.sig from rfl]
  by_cases ha : e.1 = Rd.anchor
  · rw [if_pos ha, if_pos ha, abs_of_pos (pow2_pos _)]
  · rw [if_neg ha, if_neg ha, abs_mul, abs_of_pos hp]
    have h1 : |(val e.1 : ℚ)| ≤ 255 := by exact_mod_cast hrange e.1
    nlinarith [abs_nonneg (val e.1 : ℚ)]

/-- **`UnitOK` of a unit whose program is not called at the mark** (its name column holds 0) -/
theorem unitOK_vetoed (M : HostC) (Rd : Reading) {d vq nc : ℕ} {u : SUnit} (hs : UnitStatic Rd d vq nc u)
    (hok : u.ok = true) (hgb : SUnit.gateBudgetOK Rd.sig Rd.anchor nc Rd.constCol u = true)
    (hub : SUnit.upBudgetOK Rd.sig Rd.anchor u = true) (hna : nc ≠ Rd.anchor) (hca : Rd.constCol ≠ Rd.anchor)
    (val : ℕ → ℤ) (hrange : ∀ c, |val c| ≤ 255) (hname : val nc = 0) (hconst : val Rd.constCol = 1) :
    UnitOK (ctxR M Rd) val d vq u := by
  obtain ⟨Cu, gL, uL, down, hmk, hg, hu', hnc, hcc, hca', hcs, hne⟩ := hs.made
  refine ⟨⟨Cu, gL, uL, down, hmk, hg, hu', by rw [hnc, hca']; exact hna, by rw [hcc, hca']; exact hca, hne, hca', hcs,
    by rw [hcc]; exact hconst, Or.inl (by rw [hnc]; exact hname)⟩, hok, hs.gk, hs.uk, hs.gc, hs.uc, ?_, ?_⟩
  · exact budG_of_check M Rd val nc hrange (by rw [hname]; norm_num) (by rw [hconst]; norm_num) u hgb
  · exact budU_of_check M Rd val hrange u hub

/-- a unit whose program is not called adds 0 at every channel -/
theorem contrib_vetoed (Rd : Reading) {d vq nc : ℕ} {u : SUnit} (hs : UnitStatic Rd d vq nc u)
    (hna : nc ≠ Rd.anchor) (hca : Rd.constCol ≠ Rd.anchor)
    (val : ℕ → ℤ) (hrange : ∀ c, |val c| ≤ 255) (hname : val nc = 0) (hconst : val Rd.constCol = 1) (ch : ℕ) :
    SUnit.contrib Rd.sig Rd.anchor u val ch = 0 := by
  obtain ⟨Cu, gL, uL, down, hmk, -, -, hnc, hcc, hca', hcs, -⟩ := hs.made
  have h := contrib_veto Cu gL uL down u hmk val (fun c _ => hrange c) (by rw [hnc, hca']; exact hna)
    (by rw [hcc, hca']; exact hca) (by rw [hnc]; exact hname) (by rw [hcc]; exact hconst) ch
  rw [hcs, hca'] at h
  exact h

/-- **a unit reads only the anchor and columns off the anchors and the separator columns** -/
theorem reads_of_check {vq Kn Ks d F : ℕ} (Rd : Reading) (hRd : Rd.wfB vq d = true) (anchors S : Finset (Fin d))
    (hAn : ∀ c : Fin d, c ∈ anchors ↔ c.val ∈ Rd.anchors) (hSn : ∀ c : Fin d, c ∈ S ↔ c.val ∈ Rd.sepCols)
    (a0 : Fin d) (ha0 : a0.val = Rd.anchor) (u : SUnit)
    (hr : SUnit.readsOK (readCols (hostC vq Kn Ks d F) Rd) u = true) :
    ∀ c : Fin d, ((u.gate.lookup c.val).isSome ∨ (u.up.lookup c.val).isSome) → c = a0 ∨ (c ∉ anchors ∧ c ∉ S) := by
  obtain ⟨-, -, hnd, -, -, hsep⟩ := wfB_spec hRd
  intro c hc
  -- the column is one the unit may read
  have hrc : readCols (hostC vq Kn Ks d F) Rd c.val = true := by
    unfold SUnit.readsOK at hr
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hr
    rcases hc with hc | hc
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hc
      exact hr.1 (c.val, b) (lookup_mem_nat _ _ _ hb)
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hc
      exact hr.2 (c.val, b) (lookup_mem_nat _ _ _ hb)
  unfold readCols at hrc
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hrc
  rw [List.nodup_append] at hnd
  obtain ⟨-, hnd2, hdis⟩ := hnd
  rcases hrc with ((h | h) | h) | h
  · left
    exact Fin.ext (by rw [h, ha0])
  · -- the constant column
    right
    refine ⟨fun ha => hdis _ ((hAn c).mp ha) _ (List.mem_cons_self) (by rw [h]), fun hs => ?_⟩
    rw [List.nodup_cons] at hnd2
    exact hnd2.1 (by rw [← h]; exact List.mem_append_right _ ((hSn c).mp hs))
  · -- a code column
    right
    refine ⟨fun ha => hdis _ ((hAn c).mp ha) _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)) rfl, fun hs => ?_⟩
    rw [List.nodup_cons, List.nodup_append] at hnd2
    exact hnd2.2.2.2 _ h _ ((hSn c).mp hs) rfl
  · -- a column of the pool
    right
    simp only [poolOf, List.mem_filter] at h
    obtain ⟨-, h2⟩ := h
    have hA : Rd.anchors.contains c.val = false := by
      revert h2
      cases Rd.anchors.contains c.val <;> simp
    have hR : (Rd.cols ++ Rd.codes.flatMap fun cp => cp.cols.map (·.2)).contains c.val = false := by
      revert h2
      cases (Rd.cols ++ Rd.codes.flatMap fun cp => cp.cols.map (·.2)).contains c.val <;> simp
    refine ⟨fun ha => ?_, fun hs => ?_⟩
    · have h3 : Rd.anchors.contains c.val = true := List.contains_iff_mem.mpr ((hAn c).mp ha)
      rw [hA] at h3
      exact absurd h3 (by decide)
    · have h3 : (Rd.cols ++ Rd.codes.flatMap fun cp => cp.cols.map (·.2)).contains c.val = true :=
        List.contains_iff_mem.mpr (List.mem_append_left _ (hsep _ ((hSn c).mp hs)))
      rw [hR] at h3
      exact absurd h3 (by decide)

theorem mem_unitsAtL (st : List (List SUnit)) (pl : List (ℕ × ℕ)) (L : ℕ) (u : SUnit) (h : u ∈ unitsAtL st pl L) :
    ∃ s ∈ st, u ∈ s := by
  unfold unitsAtL at h
  rw [List.mem_flatMap] at h
  obtain ⟨e, he, hu⟩ := h
  split_ifs at hu
  · exact ⟨e.1, (List.of_mem_zip he).1, hu⟩
  · simp at hu

theorem mem_slotsOf_units (st : List (List SUnit)) (pl : List (ℕ × ℕ)) (L : ℕ) (ju : ℕ × SUnit)
    (h : ju ∈ slotsOf st pl L) : ju.2 ∈ unitsAtL st pl L := by
  unfold slotsOf at h
  unfold unitsAtL
  rw [List.mem_flatMap] at h ⊢
  obtain ⟨e, he, hju⟩ := h
  refine ⟨e, he, ?_⟩
  by_cases hL : (e.2.1 == L) = true
  · rw [if_pos hL] at hju
    rw [if_pos hL]
    rw [List.mem_map] at hju
    obtain ⟨jv, hjv, rfl⟩ := hju
    unfold withIdx at hjv
    exact (List.of_mem_zip hjv).2
  · rw [if_neg hL] at hju
    simp at hju

/-- a sum over the slots of a layer where only the units of the program i0 (us0, [] for none) can add anything -/
theorem layer_sum (Fl : File) (hlen : Fl.stages.length = Fl.place.length) (L : ℕ) (g : SUnit → ℚ) (i0 : Option ℕ)
    (us0 : List SUnit) (hus0 : ∀ i, i0 = some i → us0 = unitsAtL (Fl.stages.getD i []) (Fl.place.getD i []) L)
    (hus0' : i0 = none → us0 = []) (hi0 : ∀ i, i0 = some i → i < Fl.stages.length)
    (hz : ∀ i < Fl.stages.length, i0 ≠ some i → ∀ u ∈ unitsAtL (Fl.stages.getD i []) (Fl.place.getD i []) L, g u = 0) :
    ((Fl.slotsAt L).map fun ju => g ju.2).sum = (us0.map g).sum := by
  rw [slotsAt_sum_idx Fl hlen L g]
  have hzero : ∀ i < Fl.stages.length, i0 ≠ some i →
      ((unitsAtL (Fl.stages.getD i []) (Fl.place.getD i []) L).map g).sum = 0 := by
    intro i hi hne
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact hz i hi hne u hu
  cases hi : i0 with
  | none =>
    rw [hus0' hi, List.map_nil, List.sum_nil]
    apply Finset.sum_eq_zero
    intro i hir
    exact hzero i (Finset.mem_range.mp hir) (by rw [hi]; simp)
  | some i1 =>
    rw [Finset.sum_eq_single_of_mem i1 (Finset.mem_range.mpr (hi0 i1 hi)), hus0 i1 hi]
    intro i hir hne
    exact hzero i (Finset.mem_range.mp hir) (by rw [hi]; exact fun h => hne (Option.some.inj h).symm)

/-- **the facts of one gate layer of a valid file at a mark** where at most the program of index i0 runs (us0: its units in the
layer, [] when no program runs; every other program's name column holds 0) -/
theorem layer_markOK {vq Kn Ks d F : ℕ} {Rd : Reading} {lib : AnsLib} {Fl : File}
    (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hRd : Rd.wfB vq d = true)
    (hst : ∀ i < Fl.progs.length, ∀ st ∈ Fl.stages.getD i [], ∀ u ∈ st,
      UnitStatic Rd d vq (nameColOf Rd (Fl.progs.getD i default)) u)
    (hnc : ∀ i < Fl.progs.length, nameColOf Rd (Fl.progs.getD i default) ≠ Rd.anchor)
    (anchors S : Finset (Fin d)) (hAn : ∀ c : Fin d, c ∈ anchors ↔ c.val ∈ Rd.anchors)
    (hSn : ∀ c : Fin d, c ∈ S ↔ c.val ∈ Rd.sepCols) (a0 : Fin d) (ha0 : a0.val = Rd.anchor)
    (L : ℕ) (val val' : ℕ → ℤ) (i0 : Option ℕ) (us0 : List SUnit)
    (hus0 : ∀ i, i0 = some i → us0 = unitsAtL (Fl.stages.getD i []) (Fl.place.getD i []) L)
    (hus0' : i0 = none → us0 = []) (hi0 : ∀ i, i0 = some i → i < Fl.progs.length)
    (hrange : ∀ c, |val c| ≤ 255) (hrange' : ∀ c, |val' c| ≤ 255) (hsq : ∑ c : Fin d, (val c.val) ^ 2 ≤ 2 ^ 19)
    (hconst : val Rd.constCol = 1)
    (hname : ∀ i < Fl.progs.length, i0 ≠ some i → val (nameColOf Rd (Fl.progs.getD i default)) = 0)
    (hv0 : ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → val c.val = 0)
    (hU : ∀ u ∈ us0, UnitOK (ctxR (hostC vq Kn Ks d F) Rd) val d vq u)
    (hI : ∀ u ∈ us0, ∀ ch, ∃ z : ℤ, SUnit.contrib Rd.sig Rd.anchor u val ch = z * pow2 (-14))
    (hB : ∀ ch, (us0.map fun u => |SUnit.contrib Rd.sig Rd.anchor u val ch|).sum ≤ 2 ^ 24 * pow2 (-14))
    (hS : ∀ ch, (us0.map fun u => SUnit.contrib Rd.sig Rd.anchor u val ch).sum =
      ((val' ch - val ch : ℤ) : ℚ) * pow2 (-14))
    (hFr : ∀ ch, val' ch ≠ val ch → val ch = 0)
    (hAS : ∀ ch, ch ∈ Rd.anchors ∨ ch ∈ Rd.sepCols → val' ch = val ch) :
    MarkLayerOK Rd vq d (ctxR (hostC vq Kn Ks d F) Rd) anchors S a0 (Fl.slotsAt L) val val' := by
  obtain ⟨-, -, hlen1, hlen2, -, hps, -, -⟩ := validB_spec hF
  obtain ⟨hanc, -, hnd, hcols, -, -⟩ := wfB_spec hRd
  have hlen : Fl.stages.length = Fl.place.length := by rw [hlen1, hlen2]
  have hca : Rd.constCol ≠ Rd.anchor := by
    intro h
    rw [List.nodup_append] at hnd
    exact hnd.2.2 _ hanc _ (List.mem_cons_self) h.symm
  -- every slot's unit: a unit of a stage of a program placed in L, with the checks
  have hslot : ∀ ju ∈ Fl.slotsAt L, ∃ i < Fl.progs.length,
      ju.2 ∈ unitsAtL (Fl.stages.getD i []) (Fl.place.getD i []) L ∧
      UnitStatic Rd d vq (nameColOf Rd (Fl.progs.getD i default)) ju.2 ∧ ju.2.ok = true ∧
      SUnit.gateBudgetOK Rd.sig Rd.anchor (nameColOf Rd (Fl.progs.getD i default)) Rd.constCol ju.2 = true ∧
      SUnit.upBudgetOK Rd.sig Rd.anchor ju.2 = true ∧
      SUnit.readsOK (readCols (hostC vq Kn Ks d F) Rd) ju.2 = true := by
    intro ju hju
    obtain ⟨i, hi, -, hjs⟩ := mem_slotsAt_idx Fl L ju hju
    have hu := mem_slotsOf_units _ _ L ju hjs
    have hip : i < Fl.progs.length := by omega
    obtain ⟨s, hs, hus⟩ := mem_unitsAtL _ _ L ju.2 hu
    obtain ⟨c1, c2, c3, c4⟩ := progStages_checks (hps i hip) s hs ju.2 hus
    exact ⟨i, hip, hu, hst i hip s hs ju.2 hus, c1, c2, c3, c4⟩
  -- the units of the programs that are not called add 0
  have hz : ∀ i < Fl.stages.length, i0 ≠ some i → ∀ u ∈ unitsAtL (Fl.stages.getD i []) (Fl.place.getD i []) L,
      ∀ ch, SUnit.contrib Rd.sig Rd.anchor u val ch = 0 := by
    intro i hi hne u hu ch
    have hip : i < Fl.progs.length := by omega
    obtain ⟨s, hs, hus⟩ := mem_unitsAtL _ _ L u hu
    exact contrib_vetoed Rd (hst i hip s hs u hus) (hnc i hip) hca val hrange (hname i hip hne) hconst ch
  have hi0' : ∀ i, i0 = some i → i < Fl.stages.length := fun i h => by have := hi0 i h; omega
  have hsumS : ∀ ch, ((Fl.slotsAt L).map fun ju => SUnit.contrib Rd.sig Rd.anchor ju.2 val ch).sum =
      ((val' ch - val ch : ℤ) : ℚ) * pow2 (-14) := by
    intro ch
    rw [layer_sum Fl hlen L (fun u => SUnit.contrib Rd.sig Rd.anchor u val ch) i0 us0 hus0 hus0' hi0'
      (fun i hi hne u hu => hz i hi hne u hu ch)]
    exact hS ch
  refine ⟨hrange, hrange', hsq, fun ju hju => ?_, fun ju hju => ?_, fun c hc => ?_, fun ju hju c => ?_,
    fun c => ?_, fun c => ?_, fun c => ?_, fun c => hFr c.val⟩
  · -- units
    obtain ⟨i, hip, hu, hsu, c1, c2, c3, -⟩ := hslot ju hju
    by_cases hii : i0 = some i
    · rw [hus0 i hii] at hU
      exact hU ju.2 hu
    · exact unitOK_vetoed _ Rd hsu c1 c2 c3 (hnc i hip) hca val hrange (hname i hip hii) hconst
  · -- reads
    obtain ⟨i, -, -, -, -, -, -, c4⟩ := hslot ju hju
    exact reads_of_check Rd hRd anchors S hAn hSn a0 ha0 ju.2 c4
  · -- veto: the anchors and the separator columns have veto entry 0
    refine ⟨fun ha => hc ?_, fun hs => hc ?_, hv0 c hc⟩
    · exact (hcols c.val (List.mem_append_left _ ((hAn c).mp ha))).2
    · exact (hcols c.val (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ ((hSn c).mp hs))))).2
  · -- int
    obtain ⟨i, hip, hu, -, -, -, -, -⟩ := hslot ju hju
    by_cases hii : i0 = some i
    · rw [hus0 i hii] at hI
      exact hI ju.2 hu c.val
    · exact ⟨0, by rw [show (ctxR (hostC vq Kn Ks d F) Rd).sig = Rd.sig from rfl,
        show (ctxR (hostC vq Kn Ks d F) Rd).anchor = Rd.anchor from rfl, hz i (by omega) hii ju.2 hu c.val]; simp⟩
  · -- bud
    show ((Fl.slotsAt L).map fun ju => |SUnit.contrib Rd.sig Rd.anchor ju.2 val c.val|).sum ≤ 2 ^ 24 * pow2 (-14)
    rw [layer_sum Fl hlen L (fun u => |SUnit.contrib Rd.sig Rd.anchor u val c.val|) i0 us0 hus0 hus0' hi0'
      (fun i hi hne u hu => by rw [hz i hi hne u hu c.val, abs_zero])]
    exact hB c.val
  · -- rep
    show |((Fl.slotsAt L).map fun ju => SUnit.contrib Rd.sig Rd.anchor ju.2 val c.val).sum| ≤ 256 * pow2 (-14)
    rw [hsumS c.val, abs_mul, abs_of_pos (pow2_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (pow2_pos _).le
    have h1 : |val' c.val - val c.val| ≤ 255 := by
      by_cases hne : val' c.val = val c.val
      · rw [hne, sub_self, abs_zero]; norm_num
      · rw [hFr c.val hne, sub_zero]; exact hrange' c.val
    have h2 : |((val' c.val - val c.val : ℤ) : ℚ)| ≤ 255 := by exact_mod_cast h1
    linarith
  · -- step
    show ((Fl.slotsAt L).map fun ju => SUnit.contrib Rd.sig Rd.anchor ju.2 val c.val).sum = _
    rw [hsumS c.val]
    split_ifs with h
    · rw [hAS c.val h, sub_self]
      simp
    · rfl

end VC
