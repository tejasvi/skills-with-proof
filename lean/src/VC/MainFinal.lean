/-
VC.MainFinal: the main theorem from its parts.  (S1) every gate layer of a valid file meets BlockOK: the file's own check
(`validB_unitBlockOK`), the block check of a layer from its units (`TB.gate_block_ok'`) and the earlier paper's `blockOK_of_chk`;
(S2) a layer with BlockOK hands on the rows of ordinary positions (`layer_keeps_ordinary'`); the templates' facts (Template A:
`templateA_ok`; Template B: the hypothesis `hB`, the statement of `templateB_ok`); and `main'`.
The host's veto enters through `Assumptions.veto_bits` (VC.Statement, `VetoBits`).
-/
import VC.MainProof
import VC.FileBlock
import VC.LayerKeepsOrdinary

open NetSem NetSem2

namespace VC

variable {V d H G m F : ℕ}

/-- the width is positive: the reading's constant column lies below it -/
theorem d_pos_of_wfB {Rd : Reading} {vq d : ℕ} (h : Rd.wfB vq d = true) : 0 < d := by
  obtain ⟨-, -, -, hcol, -, -⟩ := wfB_spec h
  have := (hcol Rd.constCol (List.mem_append_right _ (List.mem_cons_self))).1
  omega

section Parts

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {N : Net V d H G m F}
  {ord : Fin V → Prop} {mk : Fin V} {vq tq Kn Ks : ℕ} {Rs : List (Layer d H G m F)} {Rd : Reading} {mrow : Fin d → B16}
  {sepBd : ℕ → ℝ} {lib : AnsLib} {umax : ℕ} {dom : ∀ {T : ℕ}, (Fin T → Fin V) → Prop}

/-- **(S2) in the form `main'` uses**: a layer with BlockOK for the host's veto, margin and thresholds hands on the row of every
ordinary position (`layer_keeps_ordinary'`, with the contract, eps = 10^-6 and the table certificate of the assumptions) -/
theorem keeps_ordinary_of (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom) :
    ∀ (L : Layer d H G m F) (β : ℝ), BlockOK Ws Ns L β (Cert.vecV vq d) ((Kn : ℝ) / 2 ^ Ks) (Cert.rowE tq d) →
      ∀ {T : ℕ}, T ≤ Tmax → ∀ x : Fin T → Fin d → B16, (∀ j c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) →
      ∀ j t, ord t → x j = N.emb t → K.layer N.grp L x j = N.emb t := by
  intro L β hB T hT x hx
  exact layer_keeps_ordinary' A.contract.toOk2 (by rw [A.eps_eq]; norm_num) A.table N.grp hB hT x hx

/-- **(S1) in the form `main'` uses**: every gate layer of a valid file meets BlockOK (with beta 1): the units of a valid file meet
`UnitBlockOK` (the file's check), so with the host's veto (`veto_bits`) the layer passes the block check (`TB.gate_block_ok'`), so it
meets BlockOK (`blockOK_of_chk`, with the sizes and shapes of the assumptions) -/
theorem blocks_of_validB (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    {Fl : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) :
    ∀ us ∈ Fl.layerSlots, ∃ β, BlockOK Ws Ns (Cert.layerOf (toBlock us) vq d H G m F) β (Cert.vecV vq d)
      ((Kn : ℝ) / 2 ^ Ks) (Cert.rowE tq d) := by
  obtain ⟨Kc, hKc, h8, hsum⟩ := A.veto_bits
  intro us hus
  have hchk : Cert.blockChkB (toBlock us) vq tq d Kn Ks Kc = true :=
    TB.gate_block_ok' h8 hsum (A.sz_d.1.trans (by norm_num)) (validB_unitBlockOK hF) us hus
  exact ⟨_, Cert.blockOK_of_chk hchk hKc (d_pos_of_wfB A.reading_wf) A.sz_d A.sz_m A.head_le A.sh_q A.sh_k A.sh_o A.sh_g
    A.sh_dn⟩

end Parts

/-- **the templates' facts for every well-formed program**: Template A's from `templateA_ok`, Template B's from `hB` -/
theorem templates_ok {vq Kn Ks d F : ℕ} {Rd : Reading} {lib : AnsLib} (hRd : Rd.wfB vq d = true)
    (hB : ∀ P : ProgB, (Prog.B P).wfB Rd = true → TemplateOK (hostC vq Kn Ks d F) Rd lib d vq (.B P)) :
    ∀ P : Prog, P.wfB Rd = true → TemplateOK (hostC vq Kn Ks d F) Rd lib d vq P
  | .A P, h => templateA_ok Rd lib hRd P h
  | .B P, h => hB P h

/-- **The main theorem** (the statement of `VC.main`, VC.Statement), with the facts of Template B (`hB`, the statement of
`templateB_ok`): for any two valid files with the same host and reading layers, and every text of the reading's domain with at most
4,096 tokens and ordinary tokens besides its marks, if the text calls the same set of programs in both files, the two files give the
same logits, bit for bit, at every position. -/
theorem main_final {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    {N : Net V d H G m F} {ord : Fin V → Prop} {mk : Fin V} {vq tq Kn Ks : ℕ}
    {Rs : List (Layer d H G m F)} {Rd : Reading} {mrow : Fin d → B16} {sepBd : ℕ → ℝ} {lib : AnsLib} {umax : ℕ}
    {dom : ∀ {T : ℕ}, (Fin T → Fin V) → Prop}
    (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    (hB : ∀ P : ProgB, (Prog.B P).wfB Rd = true → TemplateOK (hostC vq Kn Ks d F) Rd lib d vq (.B P))
    {Fl Fl' : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hF' : Fl'.validB (hostC vq Kn Ks d F) Rd lib = true)
    (hwf : ∀ P ∈ Fl.progs, P.wfB Rd = true) (hwf' : ∀ P ∈ Fl'.progs, P.wfB Rd = true)
    {T : ℕ} (ts : Fin T → Fin V) (hts : MarkText ord mk ts) (hdom : dom ts)
    (hset : ∀ P : Prog, (P ∈ Fl.progs ∧ Calls Rd mk P ts) ↔ (P ∈ Fl'.progs ∧ Calls Rd mk P ts)) :
    K.logits (Fl.net N Rs mk mrow vq) ts = K.logits (Fl'.net N Rs mk mrow vq) ts :=
  main' A (keeps_ordinary_of A) (templates_ok A.reading_wf hB) hF hF' hwf hwf'
    (blocks_of_validB A hF) (blocks_of_validB A hF') ts hts hdom hset

end VC

#print axioms VC.d_pos_of_wfB
#print axioms VC.keeps_ordinary_of
#print axioms VC.blocks_of_validB
#print axioms VC.templates_ok
#print axioms VC.main_final
