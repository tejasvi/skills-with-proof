/-
VC.Correct: correctness at every mark (T1, `correct`) and nothing written where no program is called (T1', `uncalled`), from M9
(`file_mark_row`: the row at a called mark is the writer's value of the label of the program's answer over the canonical row; at a
mark without a callee it is the reading's row), the bounds of every row (at most 1 off the answer, the answer's entries at most
umax 2^eZ, the ordinary rows those of the host), and the answer certificates of the library (`AnsCert`, through `Held`).  Template
B's facts (`hB`, the statement of `templateB_ok`) are the one hypothesis besides those of the statements.
-/
import VC.Corollaries

open NetSem NetSem2

namespace VC

/-! ## The answer library -/

/-- a label with an answer vector is in the library, with some token -/
theorem vec_mem {lib : AnsLib} {L : String} {u : List ℤ} (h : lib.vec L = some u) : ∃ tok, (L, tok, u) ∈ lib.ans := by
  unfold AnsLib.vec at h
  cases hf : lib.ans.find? (·.1 == L) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h
    obtain ⟨a, b, c⟩ := e
    have he := List.mem_of_find?_eq_some hf
    have hL := List.find?_some hf
    have h1 : a = L := by simpa using hL
    have h2 : c = u := by simpa using h
    subst h1 h2
    exact ⟨b, he⟩

/-- an element of a list of nonnegative numbers is at most its sum -/
theorem le_sum_of_mem_nonneg {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) {a : ℝ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.sum_cons]
    have hl : ∀ x ∈ l, 0 ≤ x := fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
    rcases List.mem_cons.mp ha with hab | hm
    · rw [hab]
      have : 0 ≤ l.sum := List.sum_nonneg hl
      linarith
    · have := ih hl hm
      linarith [h b (List.mem_cons.mpr (Or.inl rfl))]

/-- the entries of a list bounded by B give entries bounded by B, also beyond its end -/
theorem getD_bound {u : List ℤ} {B : ℤ} (hB0 : 0 ≤ B) (h : ∀ x ∈ u, |x| ≤ B) (c : ℕ) : |u.getD c 0| ≤ B := by
  rcases Nat.lt_or_ge c u.length with hc | hc
  · rw [List.getD_eq_getElem _ _ hc]
    exact h _ (List.getElem_mem hc)
  · rw [List.getD_eq_default _ _ hc]
    simpa using hB0

variable {V d H G m F : ℕ}

section T1

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {N : Net V d H G m F}
  {ord : Fin V → Prop} {mk : Fin V} {vq tq Kn Ks : ℕ} {Rs : List (Layer d H G m F)} {Rd : Reading} {mrow : Fin d → B16}
  {sepBd : ℕ → ℝ} {lib : AnsLib} {umax : ℕ} {dom : ∀ {T : ℕ}, (Fin T → Fin V) → Prop}

/-! ## Bounds of the rows -/

/-- the ordinary rows after the reading layers are the host's rows -/
theorem readOut_ord (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    {T : ℕ} (ts : Fin T → Fin V) (hts : MarkText ord mk ts) (hdom : dom ts) :
    ∀ j, ts j ≠ mk → readOut K N Rs mk mrow ts j = N.emb (ts j) := by
  have hTT : T ≤ Tmax := le_trans hts.1 A.Tmax_ge
  have h := layers_keep_rows K N.grp (fun q => ts q = mk) (fun j => N.emb (ts j))
    (fun j hj c => by
      have h1 := A.table.emb (ts j) (hts.2 j hj) c
      refine ⟨h1.1, h1.2.2.1.trans ?_⟩
      norm_num)
    Rs (inRows N mk mrow ts) (fun j hj => by unfold inRows; rw [if_neg hj])
    (fun i hi q hq c => A.reading.inner T ts hts hdom i hi q hq c)
    (fun L hL x hx j hj hxj => by
      obtain ⟨β, hB⟩ := A.reading_block L hL
      exact keeps_ordinary_of A L β hB hTT x hx j (ts j) (hts.2 j hj) hxj)
    Rs.length le_rfl
  intro j hj
  have := h j hj
  rw [List.take_length] at this
  exact this

/-- every entry of the reading's row at a mark is finite and at most 1 in size -/
theorem readOut_le_one (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    {T : ℕ} (ts : Fin T → Fin V) (hts : MarkText ord mk ts) (hdom : dom ts) (p : Fin T) (hp : ts p = mk) (c : Fin d) :
    (readOut K N Rs mk mrow ts p c).fin ∧ |(readOut K N Rs mk mrow ts p c).val| ≤ 1 := by
  have h0 := codeBits_spec 0 (by norm_num)
  rw [codeBits_zero] at h0
  have h1 := codeBits_spec 1 (by norm_num)
  rw [← b14_eq] at h1
  by_cases hs : c.val ∈ Rd.sepCols
  · obtain ⟨hf, hle, -⟩ := A.reading.sep T ts hts hdom p hp c hs
    refine ⟨hf, hle.trans ?_⟩
    have hnn : 0 ≤ sepBd c.val := (abs_nonneg _).trans hle
    have hsq : sepBd c.val ^ 2 ≤ (2:ℝ) ^ (-20:ℤ) :=
      le_trans (le_sum_of_mem_nonneg (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; positivity)
        (List.mem_map.mpr ⟨c.val, hs, rfl⟩)) A.sep_small
    have h2 : (2:ℝ) ^ (-20:ℤ) ≤ 1 := by norm_num
    nlinarith
  · rw [A.reading.exact T ts hts hdom p hp c hs]
    unfold readRow
    split_ifs with ha
    · rw [A.marker_row c, if_pos ha]
      exact ⟨Cert.bv_one.1, by rw [Cert.bv_one.2]; norm_num⟩
    · exact ⟨h1.1, by rw [h1.2.1]; norm_num⟩
    · exact ⟨h1.1, by rw [h1.2.1]; norm_num⟩
    · exact ⟨h0.1, by rw [h0.2.1]; norm_num⟩

/-- every entry of the canonical row of a mark, for a state of whole numbers at most 255, is finite and at most 1 in size -/
theorem canon_le_one (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    {T : ℕ} (ts : Fin T → Fin V) (hts : MarkText ord mk ts) (hdom : dom ts) (p : Fin T) (hp : ts p = mk)
    (st : ℕ → ℤ) (hst : ∀ c, |st c| ≤ 255) (c : Fin d) :
    (canonRow Rd (readOut K N Rs mk mrow ts p) st c).fin ∧
      |(canonRow Rd (readOut K N Rs mk mrow ts p) st c).val| ≤ 1 := by
  unfold canonRow
  split_ifs with h
  · exact readOut_le_one A ts hts hdom p hp c
  · obtain ⟨h1, h2, -⟩ := codeBits_spec (st c.val) (hst c.val)
    refine ⟨h1, ?_⟩
    rw [h2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ (-14:ℤ))]
    have h3 : |(st c.val : ℝ)| ≤ 255 := by exact_mod_cast hst c.val
    have h4 : (0:ℝ) < 2 ^ (-14:ℤ) := by positivity
    have h5 : (255:ℝ) * 2 ^ (-14:ℤ) ≤ 1 := by norm_num
    exact (mul_le_mul_of_nonneg_right h3 h4.le).trans h5

/-- the writer's value at a column is at most umax 2^eZ + 2^20 in size, when the entry before it is at most 1 -/
theorem writerVal_bound (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    (labels : List (Option String)) (sv : ℕ) (v : ℝ) (c : ℕ) (hv : |v| ≤ 1) :
    |writerVal lib labels sv v c| ≤ (umax : ℝ) * 2 ^ lib.eZ + 2 ^ 20 := by
  have hE : (0:ℝ) < 2 ^ lib.eZ := by positivity
  have hU : (0:ℝ) ≤ (umax : ℝ) * 2 ^ lib.eZ := by positivity
  have hX : (1:ℝ) ≤ (umax : ℝ) * 2 ^ lib.eZ + 2 ^ 20 := by
    have : (1:ℝ) ≤ 2 ^ 20 := by norm_num
    linarith
  unfold writerVal
  cases hl : labels.getD sv none with
  | none => exact hv.trans hX
  | some Lb =>
    dsimp only
    cases hu : lib.vec Lb with
    | none => exact hv.trans hX
    | some u =>
      dsimp only
      split_ifs with hc
      · exact hv.trans hX
      · obtain ⟨tok, hmem⟩ := vec_mem hu
        have hu' : |u.getD c 0| ≤ (umax : ℤ) := getD_bound (by positivity) (A.lib_umax _ hmem) c
        have h3 : |((u.getD c 0 : ℤ) : ℝ)| ≤ (umax : ℝ) := by exact_mod_cast hu'
        rw [abs_mul, abs_of_pos hE]
        have h4 : (0:ℝ) ≤ 2 ^ 20 := by positivity
        exact (mul_le_mul_of_nonneg_right h3 hE.le).trans (by linarith)

/-! ## T1 and T1' -/

/-- **(T1') No program called** (the statement of `VC.uncalled`): at every mark of a text of the domain whose token just before it is
the name of no program of a valid file, nothing is written: every entry at the mark at the input of the host's layers is finite and
at most 1 in size -/
theorem uncalled' (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    (hB : ∀ P : ProgB, (Prog.B P).wfB Rd = true → TemplateOK (hostC vq Kn Ks d F) Rd lib d vq (.B P))
    {Fl : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hwf : ∀ P ∈ Fl.progs, P.wfB Rd = true)
    {T : ℕ} (ts : Fin T → Fin V) (hts : MarkText ord mk ts) (hdom : dom ts) (p : Fin T) (hp : ts p = mk)
    (hP : Fl.callee Rd ts p = none) :
    ∀ c, (Fl.afterAdded K N Rs mk mrow vq ts p c).fin ∧ |(Fl.afterAdded K N Rs mk mrow vq ts p c).val| ≤ 1 := by
  intro c
  rw [(file_mark_row A (keeps_ordinary_of A) (templates_ok A.reading_wf hB) hF hwf (blocks_of_validB A hF) ts hts
    hdom).1 p hp hP]
  exact readOut_le_one A ts hts hdom p hp c

/-- **(T1) Correctness, at every mark** (the statement of `VC.correct`): at every mark p of a text of the domain at which the text calls
the program P of a valid file: if P answers L, then L is in the certified library (an entry (L, tok, u)) and the answer token tok
has the strictly largest logit at p, all logits finite; if P gives no answer, nothing is written: every entry at p at the input of
the host's layers is finite and at most 1 in size -/
theorem correct' (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    (hB : ∀ P : ProgB, (Prog.B P).wfB Rd = true → TemplateOK (hostC vq Kn Ks d F) Rd lib d vq (.B P))
    {Fl : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hwf : ∀ P ∈ Fl.progs, P.wfB Rd = true)
    {T : ℕ} (ts : Fin T → Fin V) (hts : MarkText ord mk ts) (hdom : dom ts) (p : Fin T) (hp : ts p = mk)
    {P : Prog} (hP : Fl.callee Rd ts p = some P) :
    (∀ L, P.answerAt Rd ts p = some L → ∃ tok u, (L, tok, u) ∈ lib.ans ∧ ∃ htok : tok < V, ∀ t : Fin V, t ≠ ⟨tok, htok⟩ →
      (K.logits (Fl.net N Rs mk mrow vq) ts p t).fin ∧ (K.logits (Fl.net N Rs mk mrow vq) ts p ⟨tok, htok⟩).fin ∧
      (K.logits (Fl.net N Rs mk mrow vq) ts p t).val < (K.logits (Fl.net N Rs mk mrow vq) ts p ⟨tok, htok⟩).val) ∧
    (P.answerAt Rd ts p = none → ∀ c, (Fl.afterAdded K N Rs mk mrow vq ts p c).fin ∧
      |(Fl.afterAdded K N Rs mk mrow vq ts p c).val| ≤ 1) := by
  obtain ⟨f1, f2, f3, f4⟩ := file_mark_row A (keeps_ordinary_of A) (templates_ok A.reading_wf hB) hF hwf
    (blocks_of_validB A hF) ts hts hdom
  obtain ⟨hlab, hW, hst⟩ := f4 p hp P hP
  have hX1 : (1:ℝ) ≤ (umax : ℝ) * 2 ^ lib.eZ + 2 ^ 20 := by
    have : (0:ℝ) ≤ (umax : ℝ) * 2 ^ lib.eZ := by positivity
    have : (1:ℝ) ≤ 2 ^ 20 := by norm_num
    linarith
  -- every entry at every position: finite and at most umax 2^eZ + 2^20
  have hall : ∀ j c, (Fl.afterAdded K N Rs mk mrow vq ts j c).fin ∧
      |(Fl.afterAdded K N Rs mk mrow vq ts j c).val| ≤ (umax : ℝ) * 2 ^ lib.eZ + 2 ^ 20 := by
    intro j c
    by_cases hj : ts j = mk
    · cases hc : Fl.callee Rd ts j with
      | none =>
        rw [f1 j hj hc]
        obtain ⟨h1, h2⟩ := readOut_le_one A ts hts hdom j hj c
        exact ⟨h1, h2.trans hX1⟩
      | some P' =>
        obtain ⟨h1, -, h3⟩ := f2 j hj P' hc c
        refine ⟨h1, ?_⟩
        rw [h3]
        exact writerVal_bound A _ _ _ _ (canon_le_one A ts hts hdom j hj _ (f4 j hj P' hc).2.2 c).2
    · rw [f3 j hj, readOut_ord A ts hts hdom j hj]
      obtain ⟨h1, -, h3, -⟩ := A.table.emb (ts j) (hts.2 j hj) c
      refine ⟨h1, h3.trans ?_⟩
      have : (0:ℝ) ≤ (umax : ℝ) * 2 ^ lib.eZ := by positivity
      linarith
  refine ⟨fun L hL => ?_, fun hnone c => ?_⟩
  · rw [← hlab] at hL
    obtain ⟨Cw, z, hrun, -, -, -, -, -, -, -, -, -, hsv⟩ := hW
    obtain ⟨u, hu⟩ := writer_vec_some Cw lib z _ _ hrun _ hsv L hL
    obtain ⟨tok, hmem⟩ := vec_mem hu
    obtain ⟨-, htok, hcert⟩ := A.answers L tok u hmem
    have hon : ∀ c : Fin d, u.getD c.val 0 ≠ 0 →
        (Fl.afterAdded K N Rs mk mrow vq ts p c).val = ((u.getD c.val 0 : ℤ) : ℝ) * (2:ℝ) ^ lib.eZ := by
      intro c hc
      obtain ⟨-, -, h3⟩ := f2 p hp P hP c
      rw [h3]
      unfold writerVal
      rw [hL]
      simp only [hu]
      rw [if_neg hc]
    have hoff : ∀ c : Fin d, u.getD c.val 0 = 0 → |(Fl.afterAdded K N Rs mk mrow vq ts p c).val| ≤ 1 := by
      intro c hc
      obtain ⟨-, -, h3⟩ := f2 p hp P hP c
      rw [h3]
      unfold writerVal
      rw [hL]
      simp only [hu]
      rw [if_pos hc]
      exact (canon_le_one A ts hts hdom p hp _ hst c).2
    refine ⟨tok, u, hmem, htok, fun t ht => ?_⟩
    rw [logits_net]
    exact hcert T (Fl.afterAdded K N Rs mk mrow vq ts) p hts.1 ⟨hall, hon, hoff⟩ t ht
  · rw [← hlab] at hnone
    obtain ⟨h1, -, h3⟩ := f2 p hp P hP c
    refine ⟨h1, ?_⟩
    rw [h3]
    unfold writerVal
    rw [hnone]
    exact (canon_le_one A ts hts hdom p hp _ hst c).2

end T1

end VC

#print axioms VC.uncalled'
#print axioms VC.correct'
