/-
VC.MainProof: the main theorem (the outputs depend only on the set of programs called), from S1 (BlockOK of every gate layer of the
two files), S2 and `TemplateOK` of every well-formed program: the logits are the host's tail on the rows after the added layers
(`logits_net`); at every mark the two files call the same program (`callee_eq_of_calls`), so M9 gives the same row; at every other
position both rows are the reading layers' (`main'`).
-/
import VC.TemplateAFacts

open B16 NetSem NetSem2

namespace VC

/-- the logits of a file's network are the host's tail on the rows after the added layers -/
theorem logits_net {V d H G m F : ℕ} (K : Kernel) (N : Net V d H G m F) (Rs : List (Layer d H G m F)) (mk : Fin V)
    (mrow : Fin d → B16) (vq : ℕ) (Fl : File) {T : ℕ} (ts : Fin T → Fin V) :
    K.logits (Fl.net N Rs mk mrow vq) ts = K.tail N (Fl.afterAdded K N Rs mk mrow vq ts) := by
  unfold Kernel.logits Kernel.tail File.net File.afterAdded inRows
  simp only [List.foldl_append]

/-- the name tokens of two programs agree only when their names do -/
theorem nameTok_inj {vq d : ℕ} {Rd : Reading} (hRd : Rd.wfB vq d = true) {P P' : Prog} {x : ℕ}
    (h : P.nameTok Rd = some x) (h' : P'.nameTok Rd = some x) : P.name = P'.name := by
  unfold Prog.nameTok at h h'
  have hm := lookup_mem _ _ _ h
  have hm' := lookup_mem _ _ _ h'
  have hlen : 0 < Rd.codes.length := by
    obtain ⟨hlt, -⟩ := wfB_toks hRd
    rcases Nat.eq_zero_or_pos Rd.codes.length with h0 | h0
    · exfalso
      have h1 : Rd.toks = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [h1] at hm
      simp at hm
    · exact h0
  have htoks := ((wfB_toks hRd).2 0 hlen).2
  have h2 := eq_of_nodup_map (·.2) htoks hm hm' rfl
  exact (Prod.mk.inj h2).1

/-- two lists in which the same elements have the property, and at most one in the first, find the same element -/
theorem find_eq_of_iff {α : Type} (pr : α → Bool) (l l' : List α)
    (hiff : ∀ x, (x ∈ l ∧ pr x = true) ↔ (x ∈ l' ∧ pr x = true))
    (huniq : ∀ x ∈ l, ∀ y ∈ l, pr x = true → pr y = true → x = y) : l.find? pr = l'.find? pr := by
  cases h : l.find? pr with
  | none =>
    cases h' : l'.find? pr with
    | none => rfl
    | some y =>
      exfalso
      have hy := (hiff y).mpr ⟨List.mem_of_find?_eq_some h', List.find?_some h'⟩
      rw [List.find?_eq_none] at h
      exact h y hy.1 hy.2
  | some x =>
    have hx := (hiff x).mp ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩
    cases h' : l'.find? pr with
    | none =>
      rw [List.find?_eq_none] at h'
      exact absurd hx.2 (h' x hx.1)
    | some y =>
      have hy := (hiff y).mpr ⟨List.mem_of_find?_eq_some h', List.find?_some h'⟩
      rw [huniq x (List.mem_of_find?_eq_some h) y hy.1 (List.find?_some h) hy.2]

/-- **two valid files that the text calls with the same set of programs call the same program at every mark** -/
theorem callee_eq_of_calls {M : HostC} {Rd : Reading} {lib : AnsLib} {vq d : ℕ} (hRd : Rd.wfB vq d = true)
    {Fl Fl' : File} (hF : Fl.validB M Rd lib = true) {V T : ℕ} {mk : Fin V} (ts : Fin T → Fin V)
    (hset : ∀ P : Prog, (P ∈ Fl.progs ∧ Calls Rd mk P ts) ↔ (P ∈ Fl'.progs ∧ Calls Rd mk P ts))
    (p : Fin T) (hp : ts p = mk) : Fl.callee Rd ts p = Fl'.callee Rd ts p := by
  obtain ⟨-, -, -, -, hnames, -, -, -⟩ := validB_spec hF
  -- a program that matches the token before p is called
  have hcall : ∀ P : Prog, (match P.nameTok Rd, tokAt ts p 1 with
      | some n, some t => n == t.val
      | _, _ => false) = true → Calls Rd mk P ts := by
    intro P h
    cases hn : P.nameTok Rd with
    | none => rw [hn] at h; cases tokAt ts p 1 <;> simp at h
    | some n =>
      cases ht : tokAt ts p 1 with
      | none => rw [hn, ht] at h; simp at h
      | some t =>
        rw [hn, ht] at h
        simp only [beq_iff_eq] at h
        exact ⟨p, hp, t, ht, by rw [hn, h]⟩
  -- the tokens of two matching programs are the same
  have hmatch : ∀ P : Prog, (match P.nameTok Rd, tokAt ts p 1 with
      | some n, some t => n == t.val
      | _, _ => false) = true → ∃ t, tokAt ts p 1 = some t ∧ P.nameTok Rd = some t.val := by
    intro P h
    cases hn : P.nameTok Rd with
    | none => rw [hn] at h; cases tokAt ts p 1 <;> simp at h
    | some n =>
      cases ht : tokAt ts p 1 with
      | none => rw [hn, ht] at h; simp at h
      | some t =>
        rw [hn, ht] at h
        simp only [beq_iff_eq] at h
        exact ⟨t, rfl, by rw [h]⟩
  unfold File.callee
  apply find_eq_of_iff
  · intro x
    constructor
    · rintro ⟨hx, hpx⟩
      exact ⟨((hset x).mp ⟨hx, hcall x hpx⟩).1, hpx⟩
    · rintro ⟨hx, hpx⟩
      exact ⟨((hset x).mpr ⟨hx, hcall x hpx⟩).1, hpx⟩
  · intro x hx y hy hpx hpy
    obtain ⟨t, ht, hxt⟩ := hmatch x hpx
    obtain ⟨t', ht', hyt⟩ := hmatch y hpy
    rw [ht] at ht'
    cases ht'
    exact List.inj_on_of_nodup_map hnames hx hy (nameTok_inj hRd hxt hyt)

/-- **the main theorem**, from S1 (BlockOK of every gate layer of the two files), S2 and `TemplateOK` of every well-formed program:
for any two valid files and every text of the reading's domain that calls the same set of programs in both, the two files give the
same logits, bit for bit, at every position -/
theorem main' {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    {V d H G m F : ℕ} {N : Net V d H G m F} {ord : Fin V → Prop} {mk : Fin V} {vq tq Kn Ks : ℕ}
    {Rs : List (Layer d H G m F)} {Rd : Reading} {mrow : Fin d → B16} {sepBd : ℕ → ℝ} {lib : AnsLib} {umax : ℕ}
    {dom : ∀ {T : ℕ}, (Fin T → Fin V) → Prop}
    (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    (hS2 : ∀ (L : Layer d H G m F) (β : ℝ), BlockOK Ws Ns L β (Cert.vecV vq d) ((Kn : ℝ) / 2 ^ Ks) (Cert.rowE tq d) →
      ∀ {T : ℕ}, T ≤ Tmax → ∀ x : Fin T → Fin d → B16, (∀ j c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) →
      ∀ j t, ord t → x j = N.emb t → K.layer N.grp L x j = N.emb t)
    (hTpl : ∀ P : Prog, P.wfB Rd = true → TemplateOK (hostC vq Kn Ks d F) Rd lib d vq P)
    {Fl Fl' : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hF' : Fl'.validB (hostC vq Kn Ks d F) Rd lib = true)
    (hwf : ∀ P ∈ Fl.progs, P.wfB Rd = true) (hwf' : ∀ P ∈ Fl'.progs, P.wfB Rd = true)
    (hS1 : ∀ us ∈ Fl.layerSlots, ∃ β, BlockOK Ws Ns (Cert.layerOf (toBlock us) vq d H G m F) β (Cert.vecV vq d)
      ((Kn : ℝ) / 2 ^ Ks) (Cert.rowE tq d))
    (hS1' : ∀ us ∈ Fl'.layerSlots, ∃ β, BlockOK Ws Ns (Cert.layerOf (toBlock us) vq d H G m F) β (Cert.vecV vq d)
      ((Kn : ℝ) / 2 ^ Ks) (Cert.rowE tq d))
    {T : ℕ} (ts : Fin T → Fin V) (hts : MarkText ord mk ts) (hdom : dom ts)
    (hset : ∀ P : Prog, (P ∈ Fl.progs ∧ Calls Rd mk P ts) ↔ (P ∈ Fl'.progs ∧ Calls Rd mk P ts)) :
    K.logits (Fl.net N Rs mk mrow vq) ts = K.logits (Fl'.net N Rs mk mrow vq) ts := by
  rw [logits_net, logits_net]
  congr 1
  funext j
  by_cases hj : ts j = mk
  · exact mark_row_canonical' A hS2 hTpl hF hF' hwf hwf' hS1 hS1' ts hts hdom j hj
      (callee_eq_of_calls A.reading_wf hF ts hset j hj)
  · rw [(file_mark_row A hS2 hTpl hF hwf hS1 ts hts hdom).2.2.1 j hj,
      (file_mark_row A hS2 hTpl hF' hwf' hS1' ts hts hdom).2.2.1 j hj]

end VC
