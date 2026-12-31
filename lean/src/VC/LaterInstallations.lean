/-
VC.LaterInstallations: the corollary `later_installations` of VC.Statement (non-interference over a sequence of installations), word
for word.  The files of the whole list and of a first part of it are valid (C1, `buildFile_valid'`, VC.BuildValid); every program of
the second is a program of the first (both hold exactly the programs of their lists that the templates build); a program of the first
file missing from the second is not in the first part, so a text that calls none of the later programs calls none of the missing
ones; behavioural removal (`removal_any'`, VC.Corollaries, with the facts of Template B from `templateB_ok_all`) gives the same logits.
-/
import VC.BuildValid
import VC.Corollaries
import VC.TemplateBOk

open NetSem NetSem2

namespace VC

namespace BV

theorem mem_builtOf_of {M : HostC} {Rd : Reading} {lib : AnsLib} {progs : List Prog} {P : Prog} {st : List (List SUnit)}
    (hP : P ∈ progs) (h : progStages M Rd lib P = .ok st) : (P, st) ∈ BF.builtOf M Rd lib progs := by
  unfold BF.builtOf
  rw [List.mem_filterMap]
  exact ⟨(P, progStages M Rd lib P), List.mem_map.mpr ⟨P, hP, rfl⟩, by simp [h]⟩

end BV

variable {V d H G m F : ℕ} {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
  {N : Net V d H G m F} {ord : Fin V → Prop} {mk : Fin V} {vq tq Kn Ks : ℕ} {Rs : List (Layer d H G m F)} {Rd : Reading}
  {mrow : Fin d → B16} {sepBd : ℕ → ℝ} {lib : AnsLib} {umax : ℕ} {dom : ∀ {T : ℕ}, (Fin T → Fin V) → Prop}

/-- **(Corollary) Non-interference over a sequence of installations**: the statement of `VC.later_installations`
(VC.Statement), word for word -/
theorem later_installations' (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    {progs : List Prog} {B Bj : Built} (hb : buildFile (hostC vq Kn Ks d F) Rd lib progs = .ok B)
    (hwf : ∀ P ∈ progs, P.wfB Rd = true) (j : ℕ) (hbj : buildFile (hostC vq Kn Ks d F) Rd lib (progs.take j) = .ok Bj) :
    (∀ P ∈ Bj.file.progs, P ∈ B.file.progs) ∧
      ∀ (T : ℕ) (ts : Fin T → Fin V), MarkText ord mk ts → dom ts → (∀ P ∈ progs.drop j, ¬ Calls Rd mk P ts) →
        K.logits (B.file.net N Rs mk mrow vq) ts = K.logits (Bj.file.net N Rs mk mrow vq) ts := by
  have hfirst : 1 ≤ Rd.first := first_pos_of_wfB A.reading_wf
  obtain ⟨hvB, hpB⟩ := buildFile_valid' hb hfirst
  obtain ⟨hvJ, -⟩ := buildFile_valid' hbj hfirst
  obtain ⟨-, L0, pl0, -, hB0⟩ := BF.buildWith_none hb
  obtain ⟨-, LJ, plJ, -, hBj⟩ := BF.buildWith_none hbj
  have hsub : ∀ P ∈ Bj.file.progs, P ∈ B.file.progs := by
    intro P hP
    rw [hBj] at hP
    rw [hB0]
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hP
    obtain ⟨hmem, hst⟩ := BF.mem_builtOf hb'
    exact List.mem_map.mpr ⟨(b.1, b.2), BV.mem_builtOf_of (List.mem_of_mem_take hmem) hst, rfl⟩
  refine ⟨hsub, fun T ts hts hdom hno => ?_⟩
  have hwfB : ∀ P ∈ B.file.progs, P.wfB Rd = true := fun P hP => hwf P (hpB P hP)
  refine ((removal_any' A (templateB_ok_all A.reading_wf) hvB hwfB).2 Bj.file hvJ hsub T ts hts hdom ?_).symm
  intro P hP hPJ
  apply hno P
  rw [hB0] at hP
  obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hP
  obtain ⟨hmem, hst⟩ := BF.mem_builtOf hb'
  have hnt : b.1 ∉ progs.take j := by
    intro ht
    apply hPJ
    rw [hBj]
    exact List.mem_map.mpr ⟨(b.1, b.2), BV.mem_builtOf_of ht hst, rfl⟩
  rw [← List.take_append_drop j progs, List.mem_append] at hmem
  exact hmem.resolve_left hnt

end VC
