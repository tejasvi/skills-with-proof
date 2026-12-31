/-
VC.WriterBridge: the units of the answer writer (`writerUnits`) at a mark where the program is called and its final state z holds a
state (at most 16): each unit is made by `mkUnit` with the gate 1 or z - x and the up 1, so it meets M2 (`writer_unitsAt`); a unit of
any program whose name column holds 0 has the exact hidden value 0 (`unitH_vetoed`).
-/
import VC.LayerMark
import VC.EvalBridge2
import VC.Writer

open B16 NetSem NetSem2

namespace VC

/-- **the writer's units meet M2** at a mark where the final state holds a state of at most 16 -/
theorem writer_unitsAt (C : Ctx) (lib : AnsLib) (z : Lin) (labels : List (Option String)) (us : List SUnit)
    (hrun : writerUnits C lib z labels = .ok us) (val : ℕ → ℤ) (hz : FormOK C z) (hz16 : z.eval val ≤ 16) :
    ∀ u ∈ us, ∃ (gL uL : Lin) (down : List (ℕ × ℚ)), mkUnit C gL uL down = .ok u ∧ FormOK C gL ∧ FormOK C uL ∧
      gL.eval val ≤ 256 ∧ (∃ (mb : ℤ) (tb : ℕ), uL.eval val = mb * 2 ^ tb ∧ |mb| ≤ 256 ∧ tb ≤ 100) ∧
      (0 < gL.eval val → ∃ (mm : ℤ) (t : ℕ), gL.eval val * uL.eval val = mm * 2 ^ t ∧ |mm| ≤ 256 ∧ t ≤ 100) := by
  have hone : ∀ (gL : Lin) (down : List (ℕ × ℚ)) (u : SUnit), mkUnit C gL (Lin.ofConst 1) down = .ok u → FormOK C gL →
      gL.eval val ≤ 16 → ∃ (gL' uL : Lin) (down' : List (ℕ × ℚ)), mkUnit C gL' uL down' = .ok u ∧ FormOK C gL' ∧
        FormOK C uL ∧ gL'.eval val ≤ 256 ∧ (∃ (mb : ℤ) (tb : ℕ), uL.eval val = mb * 2 ^ tb ∧ |mb| ≤ 256 ∧ tb ≤ 100) ∧
        (0 < gL'.eval val → ∃ (mm : ℤ) (t : ℕ), gL'.eval val * uL.eval val = mm * 2 ^ t ∧ |mm| ≤ 256 ∧ t ≤ 100) :=
    fun gL down u hu hg hle => ⟨gL, Lin.ofConst 1, down, hu, hg, FormOK.ofConst C 1, by omega,
      ⟨1, 0, by rw [Lin.eval_ofConst]; norm_num, by norm_num, by norm_num⟩,
      fun hpos => ⟨gL.eval val, 0, by rw [Lin.eval_ofConst]; ring, by rw [abs_of_pos hpos]; omega, by norm_num⟩⟩
  have hramp : ∀ x : ℕ, (z.plus (Lin.ofConst (-(x : ℤ)))).eval val ≤ 16 := by
    intro x
    rw [Lin.eval_plus _ _ hz.2, Lin.eval_ofConst]
    omega
  unfold writerUnits at hrun
  obtain ⟨vecs, hvecs, h2⟩ := bind_ok hrun
  simp only at h2
  by_cases hv : ((vecs.getD 0 []).any fun (x : ℤ) => decide (x ≠ 0)) = true
  · rw [if_pos hv] at h2
    obtain ⟨c0, hc0, h3⟩ := bind_ok h2
    obtain ⟨u0, hu0, rfl⟩ := fmap_ok hc0
    obtain ⟨rs, hrs, h4⟩ := bind_ok h3
    split_ifs at h4 with hmx
    · obtain ⟨r, hr, _⟩ := bind_ok h4
      cases hr
    · cases h4
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · rw [List.mem_singleton] at h
        rw [h]
        exact hone _ _ _ hu0 (FormOK.ofConst C 1) (by rw [Lin.eval_ofConst]; norm_num)
      · obtain ⟨x, _, hxu⟩ := f2_mem_right (mapM_ok _ _ _ hrs) u h
        exact hone _ _ _ hxu (FormOK.plus hz (FormOK.ofConst C _)) (hramp x)
  · rw [if_neg hv] at h2
    obtain ⟨c0, hc0, h3⟩ := bind_ok h2
    cases hc0
    obtain ⟨rs, hrs, h4⟩ := bind_ok h3
    split_ifs at h4 with hmx
    · obtain ⟨r, hr, _⟩ := bind_ok h4
      cases hr
    · cases h4
      intro u hu
      rw [List.nil_append] at hu
      obtain ⟨x, _, hxu⟩ := f2_mem_right (mapM_ok _ _ _ hrs) u hu
      exact hone _ _ _ hxu (FormOK.plus hz (FormOK.ofConst C _)) (hramp x)

/-- a unit of a program whose name column holds 0 has the exact hidden value 0 -/
theorem unitH_vetoed (C : Ctx) (val : ℕ → ℤ) (u : SUnit) (Cu : Ctx) (gL uL : Lin) (down : List (ℕ × ℚ))
    (hmk : mkUnit Cu gL uL down = .ok u) (hna : Cu.nameCol ≠ Cu.anchor) (hca : Cu.constCol ≠ Cu.anchor)
    (hCa : Cu.anchor = C.anchor) (hCs : Cu.sig = C.sig) (hrange : ∀ c, |val c| ≤ 255)
    (hname : val Cu.nameCol = 0) (hconst : val Cu.constCol = 1) : unitH C val u = 0 := by
  have hveto := name_veto Cu gL uL down u hmk val (fun c _ => hrange c) hna hca hname hconst
  rw [hN_congr hCa hCs val] at hveto
  unfold unitH
  rw [max_eq_right (by unfold unitG; linarith), zero_mul]

end VC
