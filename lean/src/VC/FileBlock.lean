/-
VC.FileBlock: every unit of a valid file meets the bounds of the block check of lemma S1 (`TB.UnitBlockOK`), from the checks of
`progStages` (SUnit.ok and SUnit.blockOK): the hypothesis `hunits` of `TB.gate_block_ok'` (`validB_unitBlockOK`).
-/
import VC.FileLayers
import VC.TemplateBBlock

namespace VC

/-- the check of the block bounds that `progStages` makes of every unit -/
theorem progStages_block {M : HostC} {Rd : Reading} {lib : AnsLib} {P : Prog} {stages : List (List SUnit)}
    (h : progStages M Rd lib P = .ok stages) : ∀ st ∈ stages, ∀ u ∈ st, SUnit.blockOK M.d M.Kv u = true := by
  unfold progStages at h
  obtain ⟨⟨st0, s⟩, hb, h2⟩ := bind_ok h
  dsimp only at h2
  split_ifs at h2 with c1 c2 c3 c4 c5 c6 c7 c8 <;> try (cases h2; done)
  cases h2
  simpa using c8

/-- the block bounds of a unit from the two checks -/
theorem unitBlockOK_of_checks {Kn Ks d : ℕ} (u : SUnit) (hok : u.ok = true)
    (hb : SUnit.blockOK d ((Kn : ℚ) / 2 ^ Ks) u = true) : TB.UnitBlockOK d Kn Ks u := by
  unfold SUnit.blockOK at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hb
  exact ⟨hok, h1, h2, h3, h4, h5, h6⟩

/-- **every unit of a valid file meets the block bounds of lemma S1** (the hypothesis `hunits` of `TB.gate_block_ok'`) -/
theorem validB_unitBlockOK {vq Kn Ks d F : ℕ} {Rd : Reading} {lib : AnsLib} {Fl : File}
    (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) :
    ∀ st ∈ Fl.stages, ∀ s ∈ st, ∀ u ∈ s, TB.UnitBlockOK d Kn Ks u := by
  obtain ⟨-, -, hlen1, -, -, hps, -, -⟩ := validB_spec hF
  intro st hst s hs u hu
  obtain ⟨i, hi, hsti⟩ := List.mem_iff_getElem.mp hst
  have hip : i < Fl.progs.length := by omega
  have hps' := hps i hip
  rw [List.getD_eq_getElem _ _ hi, hsti] at hps'
  exact unitBlockOK_of_checks u (progStages_checks hps' s hs u hu).1 (progStages_block hps' s hs u hu)

end VC
