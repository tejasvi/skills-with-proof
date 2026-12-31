/-
VC.Final: the general theorem and its corollaries, stated word for word as they stood in VC.Statement and proved with every input:
`main`, `correct` (T1), `uncalled` (T1'), `silence` (T0), `no_call`, `later_installations`, `removal_any` (T3a), `install_step`,
`removal_last` and `removal_last_fixed` (T3b), `silence_public`.  The proofs: VC.MainFinal (`main_final`), VC.Corollaries,
VC.Correct, VC.BuildFacts and VC.LaterInstallations, with the facts of Template B discharged by `templateB_ok_all` (VC.TemplateBOk).
The only hypotheses are those of the statements: the assumptions on the host and the reading layers (`Assumptions`), and the
decidable facts of the files and their programs.
-/
import VC.Correct
import VC.TemplateBOk
import VC.BuildFacts
import VC.LaterInstallations

open NetSem NetSem2

namespace VC

variable {V d H G m F : ℕ} {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
  {N : Net V d H G m F} {ord : Fin V → Prop} {mk : Fin V} {vq tq Kn Ks : ℕ} {Rs : List (Layer d H G m F)} {Rd : Reading}
  {mrow : Fin d → B16} {sepBd : ℕ → ℝ} {lib : AnsLib} {umax : ℕ} {dom : ∀ {T : ℕ}, (Fin T → Fin V) → Prop}

/-- **The main theorem: the outputs depend only on the set of programs called.**  For any two valid files with the same host and
reading layers, and every text of the reading's domain with at most 4,096 tokens and ordinary tokens besides its marks: if the text
calls the same set of programs in both files, the two files give the same logits, bit for bit, at every position.  The placements,
the depths and the programs that the text does not call are arbitrary. -/
theorem main (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    {Fl Fl' : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hF' : Fl'.validB (hostC vq Kn Ks d F) Rd lib = true)
    (hwf : ∀ P ∈ Fl.progs, P.wfB Rd = true) (hwf' : ∀ P ∈ Fl'.progs, P.wfB Rd = true)
    {T : ℕ} (ts : Fin T → Fin V) (hts : MarkText ord mk ts) (hdom : dom ts)
    (hset : ∀ P : Prog, (P ∈ Fl.progs ∧ Calls Rd mk P ts) ↔ (P ∈ Fl'.progs ∧ Calls Rd mk P ts)) :
    K.logits (Fl.net N Rs mk mrow vq) ts = K.logits (Fl'.net N Rs mk mrow vq) ts :=
  main_final A (templateB_ok_all A.reading_wf) hF hF' hwf hwf' ts hts hdom hset

/-- **(T1) Correctness, at every mark.**  On every text of the reading's domain with at most 4,096 tokens and ordinary tokens besides
its marks, at every mark p at which the text calls the program P of a valid file: if P answers L, then L is in the certified library
(an entry (L, tok, u)) and the answer token tok has the strictly largest logit at p, all logits finite; if P gives no answer, nothing
is written: every entry at p at the input of the host's layers is finite and at most 1 in size. -/
theorem correct (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    {Fl : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hwf : ∀ P ∈ Fl.progs, P.wfB Rd = true)
    {T : ℕ} (ts : Fin T → Fin V) (hts : MarkText ord mk ts) (hdom : dom ts) (p : Fin T) (hp : ts p = mk)
    {P : Prog} (hP : Fl.callee Rd ts p = some P) :
    (∀ L, P.answerAt Rd ts p = some L → ∃ tok u, (L, tok, u) ∈ lib.ans ∧ ∃ htok : tok < V, ∀ t : Fin V, t ≠ ⟨tok, htok⟩ →
      (K.logits (Fl.net N Rs mk mrow vq) ts p t).fin ∧ (K.logits (Fl.net N Rs mk mrow vq) ts p ⟨tok, htok⟩).fin ∧
      (K.logits (Fl.net N Rs mk mrow vq) ts p t).val < (K.logits (Fl.net N Rs mk mrow vq) ts p ⟨tok, htok⟩).val) ∧
    (P.answerAt Rd ts p = none → ∀ c, (Fl.afterAdded K N Rs mk mrow vq ts p c).fin ∧
      |(Fl.afterAdded K N Rs mk mrow vq ts p c).val| ≤ 1) :=
  correct' A (templateB_ok_all A.reading_wf) hF hwf ts hts hdom p hp hP

/-- **(T1') No program called.**  At every mark of such a text whose token just before it is the name of no program of the file,
nothing is written: every entry at the mark at the input of the host's layers is finite and at most 1 in size. -/
theorem uncalled (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    {Fl : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hwf : ∀ P ∈ Fl.progs, P.wfB Rd = true)
    {T : ℕ} (ts : Fin T → Fin V) (hts : MarkText ord mk ts) (hdom : dom ts) (p : Fin T) (hp : ts p = mk)
    (hP : Fl.callee Rd ts p = none) :
    ∀ c, (Fl.afterAdded K N Rs mk mrow vq ts p c).fin ∧ |(Fl.afterAdded K N Rs mk mrow vq ts p c).val| ≤ 1 :=
  uncalled' A (templateB_ok_all A.reading_wf) hF hwf ts hts hdom p hp hP

/-- **(T0) Silence.**  On every text without the mark (every token ordinary, at most Tmax tokens) a valid file gives the host's
logits, bit for bit, at every position. -/
theorem silence (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    {Fl : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hwf : ∀ P ∈ Fl.progs, P.wfB Rd = true)
    {T : ℕ} (hT : T ≤ Tmax) (ts : Fin T → Fin V) (hord : ∀ j, ord (ts j)) :
    K.logits (Fl.net N Rs mk mrow vq) ts = K.logits N ts :=
  silence' A hF hwf hT ts hord

/-- **(Corollary: the empty set.)**  On a text of the domain that calls no program of a valid file, the file gives the logits of the
file without programs (the host with the reading layers and the marker row); on a text without marks those are the host's own
logits (`silence`). -/
theorem no_call (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    {Fl : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hwf : ∀ P ∈ Fl.progs, P.wfB Rd = true)
    {T : ℕ} (ts : Fin T → Fin V) (hts : MarkText ord mk ts) (hdom : dom ts) (hnone : ∀ P ∈ Fl.progs, ¬ Calls Rd mk P ts) :
    K.logits (Fl.net N Rs mk mrow vq) ts = K.logits ((File.empty Rd.first).net N Rs mk mrow vq) ts :=
  no_call' A (templateB_ok_all A.reading_wf) hF hwf ts hts hdom hnone

/-- **(Corollary) Non-interference over a sequence of installations.**  The files that the compiler makes of P1, ..., Pk and of
P1, ..., Pj (each installs the programs of its list that the templates accept) give the same logits, bit for bit, at every position,
on every text of the domain (at most 4,096 tokens, ordinary tokens besides its marks) that calls none of P(j+1), ..., Pk; and every
program of the second file is in the first.  So every certificate of P1, ..., Pj stays valid after the later installations. -/
theorem later_installations (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    {progs : List Prog} {B Bj : Built} (hb : buildFile (hostC vq Kn Ks d F) Rd lib progs = .ok B)
    (hwf : ∀ P ∈ progs, P.wfB Rd = true) (j : ℕ) (hbj : buildFile (hostC vq Kn Ks d F) Rd lib (progs.take j) = .ok Bj) :
    (∀ P ∈ Bj.file.progs, P ∈ B.file.progs) ∧
      ∀ (T : ℕ) (ts : Fin T → Fin V), MarkText ord mk ts → dom ts → (∀ P ∈ progs.drop j, ¬ Calls Rd mk P ts) →
        K.logits (B.file.net N Rs mk mrow vq) ts = K.logits (Bj.file.net N Rs mk mrow vq) ts :=
  later_installations' A hb hwf j hbj

/-- **(T3a) Behavioural removal of any program.**  Zeroing the slots of any program of a valid file gives a valid file; and any two
valid files, the second holding some of the programs of the first, give the same logits, bit for bit, at every position, on every
text of the domain (as in `main`) that calls none of the programs of the first file missing from the second.  In particular removing
the third of fifty programs, by zeroing its slots or by rebuilding the file without it, keeps the bits of every text that does not
call it. -/
theorem removal_any (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    {Fl : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hwf : ∀ P ∈ Fl.progs, P.wfB Rd = true) :
    (∀ i, (Fl.zero i).validB (hostC vq Kn Ks d F) Rd lib = true) ∧
    ∀ (Fl' : File), Fl'.validB (hostC vq Kn Ks d F) Rd lib = true → (∀ P ∈ Fl'.progs, P ∈ Fl.progs) →
      ∀ (T : ℕ) (ts : Fin T → Fin V), MarkText ord mk ts → dom ts →
        (∀ P ∈ Fl.progs, P ∉ Fl'.progs → ¬ Calls Rd mk P ts) →
        K.logits (Fl'.net N Rs mk mrow vq) ts = K.logits (Fl.net N Rs mk mrow vq) ts :=
  removal_any' A (templateB_ok_all A.reading_wf) hF hwf

/-- **(Installation step.)**  A valid file and the check `File.addOK` of ONE new program and its slots (which compiles that program
only and compares its slots with the file's slot ranges) give a valid file.  So the n-th installation costs one check of the new
program, not a check of the whole file, and every theorem above applies to the new file. -/
theorem install_step {M : HostC} {Rd : Reading} {lib : AnsLib} {Fl : File} {P : Prog} {st : List (List SUnit)}
    {pl : List (ℕ × ℕ)} (hF : Fl.validB M Rd lib = true) (hadd : Fl.addOK M Rd lib P st pl = true) :
    (Fl.add P st pl).validB M Rd lib = true :=
  install_step' hF hadd

/-- **(T3b) Byte-identical removal of the last program.**  If the compiler installs P after the list Ps and needs no further layer
for it, zeroing P's slots (the last program of the file) gives exactly the file of Ps: no unit of Ps moves when P is installed, and
the units of every gate layer, with their slots, are those of the file of Ps (hence every written block is byte-identical).  When P
needs a further layer, the least-depth mode moves every writer into the new last layer and this identity does not hold; use the
fixed-depth mode (`removal_last_fixed`). -/
theorem removal_last {M : HostC} {Rd : Reading} {lib : AnsLib} {Ps : List Prog} {P : Prog} {B1 B0 : Built}
    (hb1 : buildFile M Rd lib (Ps ++ [P]) = .ok B1) (hb0 : buildFile M Rd lib Ps = .ok B0) (hP : P ∈ B1.file.progs)
    (hd : B1.file.depth = B0.file.depth) :
    B1.file.zero (B1.file.progs.length - 1) = B0.file ∧
      (B1.file.zero (B1.file.progs.length - 1)).layerSlots = B0.file.layerSlots :=
  removal_last' hb1 hb0 hP hd

/-- **(T3b, fixed depth) Byte-identical removal at every installation.**  In the fixed-depth mode (writer layer W fixed for the file),
installing P after Ps moves no unit and only fills free slots: if P is installed, zeroing its slots (the last program of the file)
gives exactly the file of Ps; if P is refused (the templates refuse it, or it does not fit), the file is that of Ps. -/
theorem removal_last_fixed {M : HostC} {Rd : Reading} {lib : AnsLib} {W : ℕ} {Ps : List Prog} {P : Prog} {B1 B0 : Built}
    (hb1 : buildFileAt W M Rd lib (Ps ++ [P]) = .ok B1) (hb0 : buildFileAt W M Rd lib Ps = .ok B0) :
    (P ∈ B1.file.progs → B1.file.zero (B1.file.progs.length - 1) = B0.file) ∧ (P ∉ B1.file.progs → B1.file = B0.file) :=
  removal_last_fixed' hb1 hb0

/-- **(T0, public file).**  On every text without the new tokens (every token ordinary and not new, at most Tmax tokens), every logit
of every token that is not new has the bits of the host's own logit, at every position, provided the machine's matrix product is
row-local for the head's shape (an added assumption, `RowLocalW`, for this corollary only; T0 for the host's own head rows does not
need it). -/
theorem silence_public (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    {Fl : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hwf : ∀ P ∈ Fl.progs, P.wfB Rd = true)
    (isNew : Fin V → Prop) [DecidablePred isNew] (rowsE rowsH : Fin V → Fin d → B16) (hmkNew : isNew mk)
    (hrow : rowsE mk = mrow) (hRL : RowLocalW K Ws Tmax) (hhd : Sh2 Ws (Fin V) (Fin d))
    {T : ℕ} (hT : T ≤ Tmax) (ts : Fin T → Fin V) (hord : ∀ j, ord (ts j) ∧ ¬ isNew (ts j)) :
    ∀ j t, ¬ isNew t → K.logits (Fl.pub N Rs isNew rowsE rowsH vq) ts j t = K.logits N ts j t :=
  silence_public' A hF hwf isNew rowsE rowsH hmkNew hrow hRL hhd hT ts hord

end VC

#print axioms VC.main
#print axioms VC.correct
#print axioms VC.uncalled
#print axioms VC.silence
#print axioms VC.no_call
#print axioms VC.later_installations
#print axioms VC.removal_any
#print axioms VC.install_step
#print axioms VC.removal_last
#print axioms VC.removal_last_fixed
#print axioms VC.silence_public
