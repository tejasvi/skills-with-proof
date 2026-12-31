/-
VC.Corollaries: the corollaries of the main theorem (VC.Statement): the empty set (`no_call`) and behavioural removal of any program
(`removal_any`: zeroing the slots of a program keeps a file valid; two valid files, the second holding some of the programs of the
first, agree on every text that calls none of the missing programs), each from `main_final`, with the facts of Template B (`hB`,
the statement of `templateB_ok`) as its one hypothesis besides those of the statement; and silence on texts without marks (T0,
`silence`, and `silence_public` for the public file with new input and head rows), from S1 and S2 alone.
-/
import VC.MainFinal

open NetSem NetSem2

namespace VC

/-! ## Lists -/

theorem zip_eraseIdx {α β : Type} : ∀ (l₁ : List α) (l₂ : List β) (i : ℕ), l₁.length = l₂.length →
    (l₁.zip l₂).eraseIdx i = (l₁.eraseIdx i).zip (l₂.eraseIdx i)
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by simp at h
  | _ :: _, _ :: _, 0, _ => by simp
  | _ :: l₁, _ :: l₂, i + 1, h => by
    simp only [List.zip_cons_cons, List.eraseIdx_cons_succ]
    rw [zip_eraseIdx l₁ l₂ i (by simpa using h)]

theorem sublist_flatMap {α β : Type} {l₁ l₂ : List α} (h : l₁.Sublist l₂) (f : α → List β) :
    (l₁.flatMap f).Sublist (l₂.flatMap f) := by
  induction h with
  | slnil => simp
  | cons a _ ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right ..)
  | cons_cons a _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact ih.append_left (f a)

/-- no two stages share a slot, as a pairwise property -/
theorem disjointRanges_iff (l : List (ℕ × ℕ × ℕ)) : disjointRanges l = true ↔
    l.Pairwise (fun r q => (q.1 != r.1 || decide (r.2.2 ≤ q.2.1) || decide (q.2.2 ≤ r.2.1)) = true) := by
  induction l with
  | nil => simp [disjointRanges]
  | cons r rs ih => simp only [disjointRanges, Bool.and_eq_true, List.pairwise_cons, List.all_eq_true, ih]

/-! ## Files -/

/-- the first gate layer of a well-formed reading is at least 1 -/
theorem first_pos_of_wfB {Rd : Reading} {vq d : ℕ} (h : Rd.wfB vq d = true) : 1 ≤ Rd.first := by
  unfold Reading.wfB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact h1

/-- the file without programs is valid -/
theorem empty_validB {M : HostC} {Rd : Reading} {lib : AnsLib} (h1 : 1 ≤ Rd.first) :
    (File.empty Rd.first).validB M Rd lib = true := by
  simp [File.validB, File.empty, File.ranges, disjointRanges, h1]

/-- **zeroing the slots of any program keeps a file valid** (the first half of `removal_any`) -/
theorem zero_validB {M : HostC} {Rd : Reading} {lib : AnsLib} {Fl : File} (hF : Fl.validB M Rd lib = true) (i : ℕ) :
    (Fl.zero i).validB M Rd lib = true := by
  unfold File.validB at hF ⊢
  simp only [Bool.and_eq_true] at hF ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hF
  have hl3 : Fl.stages.length = Fl.progs.length := by simpa using h3
  have hl4 : Fl.place.length = Fl.progs.length := by simpa using h4
  have hl34 : Fl.stages.length = Fl.place.length := hl3.trans hl4.symm
  refine ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [File.zero, List.length_eraseIdx, hl3]
  · simp [File.zero, List.length_eraseIdx, hl4]
  · simp only [decide_eq_true_eq] at h5
    exact decide_eq_true (h5.sublist ((List.eraseIdx_sublist ..).map _))
  · show ((Fl.progs.eraseIdx i).zip (Fl.stages.eraseIdx i)).all _ = true
    rw [← zip_eraseIdx _ _ _ hl3.symm, List.all_eq_true]
    rw [List.all_eq_true] at h6
    exact fun x hx => h6 x ((List.eraseIdx_sublist ..).subset hx)
  · show ((Fl.stages.eraseIdx i).zip (Fl.place.eraseIdx i)).all _ = true
    rw [← zip_eraseIdx _ _ _ hl34, List.all_eq_true]
    rw [List.all_eq_true] at h7
    exact fun x hx => h7 x ((List.eraseIdx_sublist ..).subset hx)
  · rw [disjointRanges_iff] at h8 ⊢
    refine h8.sublist ?_
    show (((Fl.stages.eraseIdx i).zip (Fl.place.eraseIdx i)).flatMap _).Sublist _
    rw [← zip_eraseIdx _ _ _ hl34]
    exact sublist_flatMap (List.eraseIdx_sublist ..) _

/-- two slot ranges that do not share a slot, read the other way round -/
theorem disj_symm (a b : ℕ × ℕ × ℕ) (h : (a.1 != b.1 || decide (b.2.2 ≤ a.2.1) || decide (a.2.2 ≤ b.2.1)) = true) :
    (b.1 != a.1 || decide (a.2.2 ≤ b.2.1) || decide (b.2.2 ≤ a.2.1)) = true := by
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h ⊢
  omega

/-- the slot ranges of a file with one more program: those of the file, then those of the new program -/
theorem ranges_add (Fl : File) (P : Prog) (st : List (List SUnit)) (pl : List (ℕ × ℕ))
    (hl : Fl.stages.length = Fl.place.length) :
    (Fl.add P st pl).ranges = Fl.ranges ++ (st.zip pl).map fun e => (e.2.1, e.2.2, e.2.2 + e.1.length) := by
  unfold File.ranges File.add
  dsimp only
  rw [List.zip_append hl, List.flatMap_append]
  simp

/-- **(Installation step)** (the statement of `VC.install_step`): a valid file and the check `File.addOK` of one new program and its
slots give a valid file -/
theorem install_step' {M : HostC} {Rd : Reading} {lib : AnsLib} {Fl : File} {P : Prog} {st : List (List SUnit)}
    {pl : List (ℕ × ℕ)} (hF : Fl.validB M Rd lib = true) (hadd : Fl.addOK M Rd lib P st pl = true) :
    (Fl.add P st pl).validB M Rd lib = true := by
  unfold File.validB at hF ⊢
  simp only [Bool.and_eq_true] at hF ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hF
  unfold File.addOK at hadd
  simp only [Bool.and_eq_true] at hadd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := hadd
  have hl3 : Fl.stages.length = Fl.progs.length := by simpa using h3
  have hl4 : Fl.place.length = Fl.progs.length := by simpa using h4
  have hl34 : Fl.stages.length = Fl.place.length := hl3.trans hl4.symm
  refine ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [File.add, hl3]
  · simp [File.add, hl4]
  · simp only [decide_eq_true_eq] at h5
    apply decide_eq_true
    show ((Fl.progs ++ [P]).map (·.name)).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨h5, List.nodup_singleton _, ?_⟩
    intro a ha b hb hab
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp ha
    have : (Fl.progs.any fun Q => Q.name == P.name) = true := List.any_eq_true.mpr ⟨Q, hQ, by simpa using hab⟩
    rw [this] at a2
    exact absurd a2 (by decide)
  · show ((Fl.progs ++ [P]).zip (Fl.stages ++ [st])).all _ = true
    rw [List.zip_append hl3.symm, List.all_append, h6, Bool.true_and]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, Bool.and_true]
    exact a1
  · show ((Fl.stages ++ [st]).zip (Fl.place ++ [pl])).all _ = true
    rw [List.zip_append hl34, List.all_append, Bool.and_eq_true]
    refine ⟨h7, ?_⟩
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨⟨⟨a3, a4⟩, a5⟩, a6⟩, a7⟩
  · rw [ranges_add Fl P st pl hl34, disjointRanges_iff, List.pairwise_append]
    refine ⟨(disjointRanges_iff _).mp h8, (disjointRanges_iff _).mp a8, fun a ha b hb => disj_symm a b ?_⟩
    rw [List.all_eq_true] at a9
    exact List.all_eq_true.mp (a9 b hb) a ha

/-! ## The corollaries -/

variable {V d H G m F : ℕ}

section Cor

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {N : Net V d H G m F}
  {ord : Fin V → Prop} {mk : Fin V} {vq tq Kn Ks : ℕ} {Rs : List (Layer d H G m F)} {Rd : Reading} {mrow : Fin d → B16}
  {sepBd : ℕ → ℝ} {lib : AnsLib} {umax : ℕ} {dom : ∀ {T : ℕ}, (Fin T → Fin V) → Prop}

/-- **(Corollary: the empty set)** (the statement of `VC.no_call`): on a text of the domain that calls no program of a valid file,
the file gives the logits of the file without programs -/
theorem no_call' (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    (hB : ∀ P : ProgB, (Prog.B P).wfB Rd = true → TemplateOK (hostC vq Kn Ks d F) Rd lib d vq (.B P))
    {Fl : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hwf : ∀ P ∈ Fl.progs, P.wfB Rd = true)
    {T : ℕ} (ts : Fin T → Fin V) (hts : MarkText ord mk ts) (hdom : dom ts) (hnone : ∀ P ∈ Fl.progs, ¬ Calls Rd mk P ts) :
    K.logits (Fl.net N Rs mk mrow vq) ts = K.logits ((File.empty Rd.first).net N Rs mk mrow vq) ts :=
  main_final A hB hF (empty_validB (first_pos_of_wfB A.reading_wf)) hwf
    (fun P hP => by simp [File.empty] at hP) ts hts hdom
    (fun P => ⟨fun h => absurd h.2 (hnone P h.1), fun h => by simp [File.empty] at h⟩)

/-- **(T3a) Behavioural removal of any program** (the statement of `VC.removal_any`): zeroing the slots of any program of a valid
file gives a valid file; and any two valid files, the second holding some of the programs of the first, give the same logits, bit
for bit, at every position, on every text of the domain that calls none of the programs of the first file missing from the second -/
theorem removal_any' (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    (hB : ∀ P : ProgB, (Prog.B P).wfB Rd = true → TemplateOK (hostC vq Kn Ks d F) Rd lib d vq (.B P))
    {Fl : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hwf : ∀ P ∈ Fl.progs, P.wfB Rd = true) :
    (∀ i, (Fl.zero i).validB (hostC vq Kn Ks d F) Rd lib = true) ∧
    ∀ (Fl' : File), Fl'.validB (hostC vq Kn Ks d F) Rd lib = true → (∀ P ∈ Fl'.progs, P ∈ Fl.progs) →
      ∀ (T : ℕ) (ts : Fin T → Fin V), MarkText ord mk ts → dom ts →
        (∀ P ∈ Fl.progs, P ∉ Fl'.progs → ¬ Calls Rd mk P ts) →
        K.logits (Fl'.net N Rs mk mrow vq) ts = K.logits (Fl.net N Rs mk mrow vq) ts :=
  ⟨zero_validB hF, fun _ hF' hsub _ ts hts hdom hno =>
    main_final A hB hF' hF (fun P hP => hwf P (hsub P hP)) hwf ts hts hdom
      (fun P => ⟨fun h => ⟨hsub P h.1, h.2⟩,
        fun h => ⟨Classical.byContradiction fun hn => hno P h.1 hn h.2, h.2⟩⟩)⟩

/-! ## Silence (T0) -/

/-- every added layer of a valid file meets BlockOK: the reading layers by the assumptions, the gate layers by S1 -/
theorem added_blocks (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    {Fl : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) :
    ∀ L ∈ Fl.added Rs vq, ∃ β, BlockOK Ws Ns L β (Cert.vecV vq d) ((Kn : ℝ) / 2 ^ Ks) (Cert.rowE tq d) := by
  intro L hL
  unfold File.added at hL
  rcases List.mem_append.mp hL with h | h
  · exact A.reading_block L h
  · obtain ⟨us, hus, rfl⟩ := List.mem_map.mp h
    exact blocks_of_validB A hF us hus

/-- layers that meet BlockOK hand on the rows of a text of ordinary tokens (at most Tmax) bit for bit -/
theorem foldl_keeps (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    {T : ℕ} (hT : T ≤ Tmax) (ts : Fin T → Fin V) (hord : ∀ j, ord (ts j)) :
    ∀ Ls : List (Layer d H G m F), (∀ L ∈ Ls, ∃ β, BlockOK Ws Ns L β (Cert.vecV vq d) ((Kn : ℝ) / 2 ^ Ks) (Cert.rowE tq d)) →
      Ls.foldl (fun y L => K.layer N.grp L y) (fun p => N.emb (ts p)) = fun p => N.emb (ts p)
  | [], _ => rfl
  | L :: Ls, h => by
    obtain ⟨β, hB⟩ := h L List.mem_cons_self
    have hx : ∀ j c, ((fun p => N.emb (ts p)) j c).fin ∧ |((fun p => N.emb (ts p)) j c).val| ≤ (2:ℝ) ^ (56:ℤ) := by
      intro j c
      obtain ⟨h1, -, h3, -⟩ := A.table.emb (ts j) (hord j) c
      refine ⟨h1, h3.trans ?_⟩
      norm_num
    have hL : K.layer N.grp L (fun p => N.emb (ts p)) = fun p => N.emb (ts p) :=
      funext fun j => keeps_ordinary_of A L β hB hT _ hx j (ts j) (hord j) rfl
    rw [List.foldl_cons, hL]
    exact foldl_keeps A hT ts hord Ls (fun L' h' => h L' (List.mem_cons.mpr (Or.inr h')))

/-- **(T0) Silence** (the statement of `VC.silence`): on every text without the mark (every token ordinary, at most Tmax tokens) a
valid file gives the host's logits, bit for bit, at every position -/
theorem silence' (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    {Fl : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (_hwf : ∀ P ∈ Fl.progs, P.wfB Rd = true)
    {T : ℕ} (hT : T ≤ Tmax) (ts : Fin T → Fin V) (hord : ∀ j, ord (ts j)) :
    K.logits (Fl.net N Rs mk mrow vq) ts = K.logits N ts := by
  have hmk : ∀ j, ts j ≠ mk := fun j h => A.mark_not_ord (h ▸ hord j)
  have hin : inRows N mk mrow ts = fun p => N.emb (ts p) := funext fun p => by simp [inRows, hmk p]
  rw [logits_net]
  unfold File.afterAdded Kernel.logits
  rw [hin, foldl_keeps A hT ts hord _ (added_blocks A hF)]

/-- **(T0, public file)** (the statement of `VC.silence_public`): on every text without the new tokens (every token ordinary and not
new, at most Tmax tokens), every logit of every token that is not new has the bits of the host's own logit, at every position,
provided the machine's matrix product is row-local for the head's shape -/
theorem silence_public' (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    {Fl : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (_hwf : ∀ P ∈ Fl.progs, P.wfB Rd = true)
    (isNew : Fin V → Prop) [DecidablePred isNew] (rowsE rowsH : Fin V → Fin d → B16) (_hmkNew : isNew mk)
    (_hrow : rowsE mk = mrow) (hRL : RowLocalW K Ws Tmax) (hhd : Sh2 Ws (Fin V) (Fin d))
    {T : ℕ} (hT : T ≤ Tmax) (ts : Fin T → Fin V) (hord : ∀ j, ord (ts j) ∧ ¬ isNew (ts j)) :
    ∀ j t, ¬ isNew t → K.logits (Fl.pub N Rs isNew rowsE rowsH vq) ts j t = K.logits N ts j t := by
  intro j t ht
  have hrows : (fun p => (Fl.pub N Rs isNew rowsE rowsH vq).emb (ts p)) = fun p => N.emb (ts p) :=
    funext fun p => by simp [File.pub, (hord p).2]
  have hlay : (Fl.pub N Rs isNew rowsE rowsH vq).layers.foldl
      (fun y L => K.layer (Fl.pub N Rs isNew rowsE rowsH vq).grp L y) (fun p => N.emb (ts p)) =
      N.layers.foldl (fun y L => K.layer N.grp L y) (fun p => N.emb (ts p)) := by
    show (Fl.added Rs vq ++ N.layers).foldl (fun y L => K.layer N.grp L y) (fun p => N.emb (ts p)) = _
    rw [List.foldl_append, foldl_keeps A hT ts (fun j => (hord j).1) _ (added_blocks A hF)]
  unfold Kernel.logits Kernel.tail
  rw [hrows, hlay]
  exact hRL _ _ _ j t hhd hT (by simp [File.pub, ht])

end Cor

end VC

#print axioms VC.install_step'
#print axioms VC.zero_validB
#print axioms VC.no_call'
#print axioms VC.removal_any'
#print axioms VC.silence'
#print axioms VC.silence_public'
