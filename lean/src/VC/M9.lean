/-
VC.M9: lemma M9 (the row at a mark after the added layers depends only on the reading row and on the called program), assembled
from the file level (VC.FileAll), the reading row's facts (VC.ReadBase, VC.ReadCallee, VC.ReadMark) and three inputs that are proved
elsewhere: S1 (every gate layer of a valid file meets BlockOK), S2 (a layer with BlockOK hands on every ordinary row) and
`TemplateOK` of every well-formed program (per template).  `file_mark_row`: the row of one valid file at a mark, by the program it
calls; `mark_row_canonical'`: two valid files that call the same program (or none) at a mark give the same row there.
-/
import VC.ReadMark

open B16 NetSem NetSem2

namespace VC

/-- the stages that the compiler makes of a program ([] when it refuses the program) -/
def stagesOf (M : HostC) (Rd : Reading) (lib : AnsLib) (P : Prog) : List (List SUnit) :=
  match progStages M Rd lib P with
  | .ok st => st
  | .error _ => []

theorem stagesOf_eq {M : HostC} {Rd : Reading} {lib : AnsLib} {P : Prog} {st : List (List SUnit)}
    (h : progStages M Rd lib P = .ok st) : stagesOf M Rd lib P = st := by
  unfold stagesOf
  rw [h]

open Classical in
/-- the integer states of the stages of a program at the mark q (one choice, the same in every file) -/
noncomputable def stOf (M : HostC) (Rd : Reading) (lib : AnsLib) (d vq : ℕ) (P : Prog) {V T : ℕ} (ts : Fin T → Fin V)
    (q : Fin T) : ℕ → ℕ → ℤ :=
  if h : ∃ stA, CalledOK M Rd lib d vq P (stagesOf M Rd lib P) (readVal Rd ts q) (clsAt Rd P ts q) stA then h.choose
  else fun _ => readVal Rd ts q

open Classical in
/-- the labels and the final value of the writer of a program at the mark q, with the program's answer on the classes at q as the
label of the final value (one choice, the same in every file) -/
noncomputable def wrOf (M : HostC) (Rd : Reading) (lib : AnsLib) (d vq : ℕ) (P : Prog) {V T : ℕ} (ts : Fin T → Fin V)
    (q : Fin T) : List (Option String) × ℕ :=
  if h : ∃ ls : List (Option String) × ℕ, WriterOf Rd lib d P (stagesOf M Rd lib P)
      (stOf M Rd lib d vq P ts q ((stagesOf M Rd lib P).length - 1)) ls.1 ls.2 ∧
      ls.1.getD ls.2 none = P.answerCls (clsAt Rd P ts q) then h.choose else ([], 0)

/-- the columns of a finite set given by a list of distinct columns below d -/
theorem card_filter_mem {d : ℕ} (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ c ∈ l, c < d) :
    (Finset.univ.filter fun c : Fin d => c.val ∈ l).card = l.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  apply Finset.card_bij (fun c _ => c.val)
  · intro c hc
    rw [Finset.mem_filter] at hc
    exact List.mem_toFinset.mpr hc.2
  · intro a _ b _ h
    exact Fin.ext h
  · intro x hx
    rw [List.mem_toFinset] at hx
    exact ⟨⟨x, hlt x hx⟩, by simp [hx], rfl⟩

theorem sum_filter_mem {d : ℕ} (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ c ∈ l, c < d) (f : ℕ → ℝ) :
    ∑ c ∈ (Finset.univ.filter fun c : Fin d => c.val ∈ l), f c.val = (l.map f).sum := by
  rw [← List.sum_toFinset f hnd]
  apply Finset.sum_bij (fun c _ => c.val)
  · intro c hc
    rw [Finset.mem_filter] at hc
    exact List.mem_toFinset.mpr hc.2
  · intro a _ b _ h
    exact Fin.ext h
  · intro x hx
    rw [List.mem_toFinset] at hx
    exact ⟨⟨x, hlt x hx⟩, by simp [hx], rfl⟩
  · intro c _
    rfl

/-- the columns a unit may read lie below d, and the gate's where the veto is 0 -/
theorem cols_of_reads {vq Kn Ks d F : ℕ} (Rd : Reading) (hRd : Rd.wfB vq d = true) (u : SUnit)
    (hr : SUnit.readsOK (readCols (hostC vq Kn Ks d F) Rd) u = true) :
    (∀ e ∈ u.gate, e.1 < d ∧ Cert.fld vq e.1 % 32768 = 0) ∧ (∀ e ∈ u.up, e.1 < d) := by
  obtain ⟨hanc, -, -, hcols, -, -⟩ := wfB_spec hRd
  have hc : ∀ c, readCols (hostC vq Kn Ks d F) Rd c = true → c < d ∧ Cert.fld vq c % 32768 = 0 := by
    intro c h
    unfold readCols at h
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with ((h | h) | h) | h
    · rw [h]; exact hcols _ (List.mem_append_left _ hanc)
    · rw [h]; exact hcols _ (List.mem_append_right _ (List.mem_cons_self))
    · exact hcols _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
    · simp only [poolOf, List.mem_filter, List.mem_range] at h
      obtain ⟨h1, h2⟩ := h
      refine ⟨by simpa [hostC] using h1, ?_⟩
      by_contra hne
      have h3 : (hostC vq Kn Ks d F).vetoZero c = false := by
        show (Cert.fld vq c % 32768 == 0) = false
        simp [hne]
      rw [h3] at h2
      simp at h2
  unfold SUnit.readsOK at hr
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hr
  exact ⟨fun e he => hc e.1 (hr.1 e he), fun e he => (hc e.1 (hr.2 e he)).1⟩

/-- the static facts of a unit from the template's part (`MadeOK`) and the checks of `progStages` -/
theorem unitStatic_of_made {vq Kn Ks d F : ℕ} {Rd : Reading} (hRd : Rd.wfB vq d = true) {nc : ℕ} {u : SUnit}
    (hm : MadeOK Rd nc u) (hk : (u.gate.map (·.1)).Nodup ∧ (u.up.map (·.1)).Nodup)
    (hr : SUnit.readsOK (readCols (hostC vq Kn Ks d F) Rd) u = true) : UnitStatic Rd d vq nc u :=
  ⟨hm, hk.1, hk.2, (cols_of_reads Rd hRd u hr).1, (cols_of_reads Rd hRd u hr).2⟩

/-- a valid file whose last gate layer lies before its first holds no program -/
theorem progs_nil_of_depth {M : HostC} {Rd : Reading} {lib : AnsLib} {Fl : File} (hF : Fl.validB M Rd lib = true)
    (hd : ¬ Fl.first ≤ Fl.depth) : Fl.progs = [] := by
  obtain ⟨-, -, hlen1, hlen2, -, -, hpl, -⟩ := validB_spec hF
  cases hp : Fl.progs with
  | nil => rfl
  | cons P rest =>
    exfalso
    have h0 : 0 < Fl.progs.length := by rw [hp]; simp
    obtain ⟨-, hlast, -, hge, -⟩ := hpl 0 h0
    cases hl : (Fl.place.getD 0 []).getLast? with
    | none => rw [hl] at hlast; simp at hlast
    | some e =>
      rw [hl] at hlast
      simp only [Option.map_some, Option.some.injEq] at hlast
      have := hge e (List.mem_of_getLast? hl)
      omega

/-- **the row of a valid file at a mark, by the program it calls** -/
theorem file_mark_row {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    {V d H G m F : ℕ} {N : Net V d H G m F} {ord : Fin V → Prop} {mk : Fin V} {vq tq Kn Ks : ℕ}
    {Rs : List (Layer d H G m F)} {Rd : Reading} {mrow : Fin d → B16} {sepBd : ℕ → ℝ} {lib : AnsLib} {umax : ℕ}
    {dom : ∀ {T : ℕ}, (Fin T → Fin V) → Prop}
    (A : Assumptions K eps base Tmax Pmax Ws Ns N ord mk vq tq Kn Ks Rs Rd mrow sepBd lib umax dom)
    (hS2 : ∀ (L : Layer d H G m F) (β : ℝ), BlockOK Ws Ns L β (Cert.vecV vq d) ((Kn : ℝ) / 2 ^ Ks) (Cert.rowE tq d) →
      ∀ {T : ℕ}, T ≤ Tmax → ∀ x : Fin T → Fin d → B16, (∀ j c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) →
      ∀ j t, ord t → x j = N.emb t → K.layer N.grp L x j = N.emb t)
    (hTpl : ∀ P : Prog, P.wfB Rd = true → TemplateOK (hostC vq Kn Ks d F) Rd lib d vq P)
    {Fl : File} (hF : Fl.validB (hostC vq Kn Ks d F) Rd lib = true) (hwf : ∀ P ∈ Fl.progs, P.wfB Rd = true)
    (hS1 : ∀ us ∈ Fl.layerSlots, ∃ β, BlockOK Ws Ns (Cert.layerOf (toBlock us) vq d H G m F) β (Cert.vecV vq d)
      ((Kn : ℝ) / 2 ^ Ks) (Cert.rowE tq d))
    {T : ℕ} (ts : Fin T → Fin V) (hts : MarkText ord mk ts) (hdom : dom ts) :
    (∀ p, ts p = mk → Fl.callee Rd ts p = none → Fl.afterAdded K N Rs mk mrow vq ts p = readOut K N Rs mk mrow ts p) ∧
    (∀ p, ts p = mk → ∀ P, Fl.callee Rd ts p = some P → ∀ c,
      (Fl.afterAdded K N Rs mk mrow vq ts p c).fin ∧ PZ (Fl.afterAdded K N Rs mk mrow vq ts p c) ∧
      (Fl.afterAdded K N Rs mk mrow vq ts p c).val =
        writerVal lib (wrOf (hostC vq Kn Ks d F) Rd lib d vq P ts p).1 (wrOf (hostC vq Kn Ks d F) Rd lib d vq P ts p).2
          (canonRow Rd (readOut K N Rs mk mrow ts p)
            (stOf (hostC vq Kn Ks d F) Rd lib d vq P ts p ((stagesOf (hostC vq Kn Ks d F) Rd lib P).length - 1)) c).val
          c.val) ∧
    (∀ j, ts j ≠ mk → Fl.afterAdded K N Rs mk mrow vq ts j = readOut K N Rs mk mrow ts j) ∧
    (∀ p, ts p = mk → ∀ P, Fl.callee Rd ts p = some P →
      (wrOf (hostC vq Kn Ks d F) Rd lib d vq P ts p).1.getD (wrOf (hostC vq Kn Ks d F) Rd lib d vq P ts p).2 none =
        P.answerAt Rd ts p ∧
      WriterOf Rd lib d P (stagesOf (hostC vq Kn Ks d F) Rd lib P)
        (stOf (hostC vq Kn Ks d F) Rd lib d vq P ts p ((stagesOf (hostC vq Kn Ks d F) Rd lib P).length - 1))
        (wrOf (hostC vq Kn Ks d F) Rd lib d vq P ts p).1 (wrOf (hostC vq Kn Ks d F) Rd lib d vq P ts p).2 ∧
      ∀ c, |stOf (hostC vq Kn Ks d F) Rd lib d vq P ts p ((stagesOf (hostC vq Kn Ks d F) Rd lib P).length - 1) c| ≤ 255) := by
  classical
  have hRd := A.reading_wf
  obtain ⟨hanc, -, hnd, hcols, -, -⟩ := wfB_spec hRd
  have hTT : T ≤ Tmax := le_trans hts.1 A.Tmax_ge
  -- the facts of the reading row
  have hrd := A.reading
  have hmark : ∀ q, ts q = mk → ∀ c : Fin d, c.val ∉ Rd.sepCols →
      readOut K N Rs mk mrow ts q c = readRow Rd mrow ts q c := fun q hq => hrd.exact T ts hts hdom q hq
  -- the anchors and the separator columns as sets
  obtain ⟨anchors, hAn⟩ : ∃ s : Finset (Fin d), ∀ c : Fin d, c ∈ s ↔ c.val ∈ Rd.anchors :=
    ⟨Finset.univ.filter fun c : Fin d => c.val ∈ Rd.anchors, fun c => by simp⟩
  obtain ⟨S, hSn⟩ : ∃ s : Finset (Fin d), ∀ c : Fin d, c ∈ s ↔ c.val ∈ Rd.sepCols :=
    ⟨Finset.univ.filter fun c : Fin d => c.val ∈ Rd.sepCols, fun c => by simp⟩
  have hnd' := hnd
  rw [List.nodup_append, List.nodup_cons, List.nodup_append] at hnd'
  obtain ⟨hndA, ⟨-, -, hndS, -⟩, hdisA⟩ := hnd'
  have hltA : ∀ c ∈ Rd.anchors, c < d := fun c hc => (hcols c (List.mem_append_left _ hc)).1
  have hltS : ∀ c ∈ Rd.sepCols, c < d := fun c hc =>
    (hcols c (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hc)))).1
  have hAeq : anchors = Finset.univ.filter fun c : Fin d => c.val ∈ Rd.anchors := by
    ext c; rw [hAn c]; simp
  have hSeq : S = Finset.univ.filter fun c : Fin d => c.val ∈ Rd.sepCols := by
    ext c; rw [hSn c]; simp
  have hscale : d = anchors.card * 4 ^ Rd.sig := by
    rw [hAeq, card_filter_mem _ hndA hltA]
    exact A.scale
  have haS : ∀ a ∈ anchors, a ∉ S := by
    intro a ha hs
    exact hdisA _ ((hAn a).mp ha) _ (List.mem_cons_of_mem _ (List.mem_append_right _ ((hSn a).mp hs))) rfl
  -- the separator bounds
  have hσ : ∑ c ∈ S, sepBd c.val ^ 2 ≤ (2:ℝ) ^ (-20:ℤ) := by
    rw [hSeq, sum_filter_mem Rd.sepCols hndS hltS (fun c => sepBd c ^ 2)]
    exact A.sep_small
  have hσ1 : ∀ c ∈ S, sepBd c.val ≤ 1 := by
    intro c hc
    have h1 : sepBd c.val ^ 2 ≤ ∑ c ∈ S, sepBd c.val ^ 2 :=
      Finset.single_le_sum (f := fun c : Fin d => sepBd c.val ^ 2) (fun i _ => sq_nonneg _) hc
    have h2 : (2:ℝ) ^ (-20:ℤ) ≤ 1 := by norm_num
    nlinarith
  -- the anchor of the constants
  have ha0lt : Rd.anchor < d := hltA _ hanc
  -- the ordinary rows after the reading layers are the host's rows
  have hordR : ∀ j, ts j ≠ mk → readOut K N Rs mk mrow ts j = N.emb (ts j) := by
    have h := layers_keep_rows K N.grp (fun q => ts q = mk) (fun j => N.emb (ts j))
      (fun j hj c => by
        have h1 := A.table.emb (ts j) (hts.2 j hj) c
        refine ⟨h1.1, h1.2.2.1.trans ?_⟩
        norm_num)
      Rs (inRows N mk mrow ts) (fun j hj => by unfold inRows; rw [if_neg hj])
      (fun i hi q hq c => hrd.inner T ts hts hdom i hi q hq c)
      (fun L hL x hx j hj hxj => by
        obtain ⟨β, hB⟩ := A.reading_block L hL
        exact hS2 L β hB hTT x hx j (ts j) (hts.2 j hj) hxj)
      Rs.length le_rfl
    intro j hj
    have := h j hj
    rw [List.take_length] at this
    exact this
  -- the gate layers of the file: BlockOK
  have hblk : ∀ L, Fl.first ≤ L → L ≤ Fl.depth → ∃ β, BlockOK Ws Ns (Cert.layerOf (toBlock (Fl.slotsAt L)) vq d H G m F) β
      (Cert.vecV vq d) ((Kn : ℝ) / 2 ^ Ks) (Cert.rowE tq d) := by
    intro L h1 h2
    apply hS1
    unfold File.layerSlots
    rw [List.mem_map]
    exact ⟨L - Fl.first, List.mem_range.mpr (by omega), by rw [show Fl.first + (L - Fl.first) = L by omega]⟩
  -- the static facts of the programs
  obtain ⟨-, -, hlen1, hlen2, -, hps, -, -⟩ := validB_spec hF
  have hwfi : ∀ i < Fl.progs.length, (Fl.progs.getD i default).wfB Rd = true := by
    intro i hi
    apply hwf
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hst : ∀ i < Fl.progs.length, ∀ st ∈ Fl.stages.getD i [], ∀ u ∈ st,
      UnitStatic Rd d vq (nameColOf Rd (Fl.progs.getD i default)) u :=
    fun i hi st hst u hu => unitStatic_of_made hRd (((hTpl _ (hwfi i hi)) _ (hps i hi)).1 st hst u hu)
      (progStages_keys (hps i hi) st hst u hu) ((progStages_checks (hps i hi) st hst u hu).2.2.2)
  have hnc : ∀ i < Fl.progs.length, nameColOf Rd (Fl.progs.getD i default) ≠ Rd.anchor :=
    fun i hi => (nameCol_facts hRd (hps i hi)).1
  have hncp : ∀ i < Fl.progs.length, nameColOf Rd (Fl.progs.getD i default) ∉ poolOf (hostC vq Kn Ks d F) Rd :=
    fun i hi => (nameCol_facts hRd (hps i hi)).2.1
  -- the called program, by its index
  have hcal := fun q => callee_name_cols hF hRd ts q
  have hcidx : ∀ q i, calleeIdx Rd Fl ts q = some i → Fl.callee Rd ts q = some (Fl.progs.getD i default) := by
    intro q i h
    rw [callee_idx, h]
    rfl
  -- the run of the called program at every mark
  have hrun : ∀ q, ts q = mk → ∀ i, calleeIdx Rd Fl ts q = some i →
      CalledOK (hostC vq Kn Ks d F) Rd lib d vq (Fl.progs.getD i default) (Fl.stages.getD i []) (readVal Rd ts q)
        (clsAt Rd (Fl.progs.getD i default) ts q)
        (stOf (hostC vq Kn Ks d F) Rd lib d vq (Fl.progs.getD i default) ts q) := by
    intro q hq i hi
    have hil := (hcal q).1 i hi
    have hex := ((hTpl _ (hwfi i hil)) _ (hps i hil)).2 (readVal Rd ts q) (clsAt Rd (Fl.progs.getD i default) ts q)
      (readVal_markVal Rd hRd _ (hwfi i hil) ts q ((hcal q).2.1 i hi))
      ((readVal_sq Rd hRd ts q).trans le_rfl)
    rw [← stagesOf_eq (hps i hil)] at hex ⊢
    unfold stOf
    rw [dif_pos hex]
    exact hex.choose_spec
  have hwr : ∀ q, ts q = mk → ∀ i, calleeIdx Rd Fl ts q = some i →
      WriterOf Rd lib d (Fl.progs.getD i default) (Fl.stages.getD i [])
        (stOf (hostC vq Kn Ks d F) Rd lib d vq (Fl.progs.getD i default) ts q ((Fl.stages.getD i []).length - 1))
        (wrOf (hostC vq Kn Ks d F) Rd lib d vq (Fl.progs.getD i default) ts q).1
        (wrOf (hostC vq Kn Ks d F) Rd lib d vq (Fl.progs.getD i default) ts q).2 ∧
      (wrOf (hostC vq Kn Ks d F) Rd lib d vq (Fl.progs.getD i default) ts q).1.getD
        (wrOf (hostC vq Kn Ks d F) Rd lib d vq (Fl.progs.getD i default) ts q).2 none =
        (Fl.progs.getD i default).answerCls (clsAt Rd (Fl.progs.getD i default) ts q) := by
    intro q hq i hi
    have hil := (hcal q).1 i hi
    obtain ⟨labels, sv, hW, hL⟩ := (hrun q hq i hi).writer
    have hex : ∃ ls : List (Option String) × ℕ, WriterOf Rd lib d (Fl.progs.getD i default)
        (stagesOf (hostC vq Kn Ks d F) Rd lib (Fl.progs.getD i default))
        (stOf (hostC vq Kn Ks d F) Rd lib d vq (Fl.progs.getD i default) ts q
          ((stagesOf (hostC vq Kn Ks d F) Rd lib (Fl.progs.getD i default)).length - 1)) ls.1 ls.2 ∧
        ls.1.getD ls.2 none = (Fl.progs.getD i default).answerCls (clsAt Rd (Fl.progs.getD i default) ts q) := by
      rw [stagesOf_eq (hps i hil)]
      exact ⟨(labels, sv), hW, hL⟩
    have hspec := hex.choose_spec
    unfold wrOf
    rw [dif_pos hex, ← stagesOf_eq (hps i hil)]
    exact hspec
  -- the gate layers at all positions
  by_cases hfd : Fl.first ≤ Fl.depth
  · obtain ⟨hA1, hA2, hA3⟩ := file_all (grp := N.grp) A.contract A.eps_eq A.sz_d A.sh_g A.sh_dn A.sz_m A.head_le A.sh_q
      A.sh_k A.sh_o hF hRd hfd hst hnc hncp
      (fun L h1 h2 => by
        obtain ⟨β, hB⟩ := hblk L h1 h2
        exact ⟨hB.g, hB.u, hB.dn⟩)
      hTT (readOut K N Rs mk mrow ts) (fun q => ts q = mk) anchors S hAn hSn hscale A.sig_le (fun c => sepBd c.val) hσ hσ1
      ⟨Rd.anchor, ha0lt⟩ ((hAn _).mpr hanc) rfl haS
      (fun j hj c => by
        rw [hordR j hj]
        have h1 := A.table.emb (ts j) (hts.2 j hj) c
        exact ⟨h1.1, h1.2.2.1.trans (by norm_num)⟩)
      (fun q hq a ha => by
        rw [hmark q hq a (fun hs => haS a ha ((hSn a).mpr hs))]
        unfold readRow
        rw [if_pos ((hAn a).mp ha), A.marker_row a, if_pos ((hAn a).mp ha)])
      (fun q hq c hc => by
        obtain ⟨h1, h2, h3⟩ := hrd.sep T ts hts hdom q hq c ((hSn c).mp hc)
        exact ⟨h1, h2, by rcases h3 with h | h; exact Or.inr h; exact Or.inl h⟩)
      (fun L h1 h2 x hx j hj hxj => by
        obtain ⟨β, hB⟩ := hblk L h1 h2
        rw [hordR j hj] at hxj ⊢
        exact hS2 _ β hB hTT x hx j (ts j) (hts.2 j hj) hxj)
      (fun q => readVal Rd ts q)
      (fun q hq c => read_canon Rd mrow ts q _ (hmark q hq) c)
      (fun q _ c => by rcases readVal_zo Rd ts q c with h | h <;> rw [h] <;> norm_num)
      (fun q _ => (readVal_sq Rd hRd ts q).trans (by have := wfB_codes hRd; exact_mod_cast this))
      (fun q _ => readVal_const Rd ts q) (fun q _ c hc => readVal_veto Rd hRd ts q c.val hc)
      (fun q => calleeIdx Rd Fl ts q) (fun q i h => (hcal q).1 i h) (fun q _ i hi hne => (hcal q).2.2 i hi hne)
      (fun q _ i h => (hcal q).2.1 i h)
      (fun q => match Fl.callee Rd ts q with
        | some P => clsAt Rd P ts q
        | none => fun _ => "")
      (fun q => match Fl.callee Rd ts q with
        | some P => stOf (hostC vq Kn Ks d F) Rd lib d vq P ts q
        | none => fun _ => readVal Rd ts q)
      (fun q hq i hi => by
        simp only [hcidx q i hi]
        exact hrun q hq i hi)
      (fun q => match Fl.callee Rd ts q with
        | some P => (wrOf (hostC vq Kn Ks d F) Rd lib d vq P ts q).1
        | none => [])
      (fun q => match Fl.callee Rd ts q with
        | some P => (wrOf (hostC vq Kn Ks d F) Rd lib d vq P ts q).2
        | none => 0)
      (fun q hq i hi => by
        simp only [hcidx q i hi]
        exact (hwr q hq i hi).1)
      A.lib_eZ.1 A.lib_eZ.2
    rw [afterAdded_eq]
    refine ⟨fun p hp hnone => ?_, fun p hp P hP c => ?_, fun j hj => hA1 j hj, fun p hp P hP => ?_⟩
    · have hci : calleeIdx Rd Fl ts p = none := by
        rw [callee_idx] at hnone
        cases h : calleeIdx Rd Fl ts p with
        | none => rfl
        | some i => rw [h] at hnone; simp at hnone
      funext c
      rw [hA2 p hp hci c]
      exact (read_canon Rd mrow ts p _ (hmark p hp) c).symm
    · obtain ⟨i, hci, hPi⟩ : ∃ i, calleeIdx Rd Fl ts p = some i ∧ Fl.progs.getD i default = P := by
        rw [callee_idx] at hP
        cases h : calleeIdx Rd Fl ts p with
        | none => rw [h] at hP; simp at hP
        | some i => rw [h] at hP; exact ⟨i, rfl, Option.some.inj hP⟩
      have h := hA3 p hp i hci c
      simp only [hcidx p i hci] at h
      have hil := (hcal p).1 i hci
      rw [hPi] at h
      rw [← stagesOf_eq (hps i hil), hPi] at h
      exact h
    · obtain ⟨i, hci, hPi⟩ : ∃ i, calleeIdx Rd Fl ts p = some i ∧ Fl.progs.getD i default = P := by
        rw [callee_idx] at hP
        cases h : calleeIdx Rd Fl ts p with
        | none => rw [h] at hP; simp at hP
        | some i => rw [h] at hP; exact ⟨i, rfl, Option.some.inj hP⟩
      have hil := (hcal p).1 i hci
      have hW := hwr p hp i hci
      have hR := hrun p hp i hci
      rw [hPi] at hW hR
      rw [← hPi, stagesOf_eq (hps i hil), hPi]
      refine ⟨?_, hW.1, fun c => hR.range _ (by have := hR.len; omega) c⟩
      rw [hW.2]
      exact (Prog.answerAt_eq Rd ts p P).symm
  · -- no gate layer: the file holds no program
    have hnil := progs_nil_of_depth hF hfd
    have hls : Fl.layerSlots = [] := by
      unfold File.layerSlots
      rw [show Fl.depth + 1 - Fl.first = 0 by omega]
      rfl
    have hnone : ∀ p, Fl.callee Rd ts p = none := fun p => by
      unfold File.callee
      rw [hnil]
      rfl
    refine ⟨fun p _ _ => ?_, fun p _ P hP => ?_, fun j _ => ?_, fun p _ P hP => ?_⟩
    · rw [afterAdded_eq, hls]
      rfl
    · rw [hnone p] at hP
      cases hP
    · rw [afterAdded_eq, hls]
      rfl
    · rw [hnone p] at hP
      cases hP

/-- **(M9) the row at a mark after the added layers depends only on the reading row and on the called program**, from S1 (BlockOK
of every gate layer of the two files), S2 and `TemplateOK` of every well-formed program -/
theorem mark_row_canonical' {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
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
    {T : ℕ} (ts : Fin T → Fin V) (hts : MarkText ord mk ts) (hdom : dom ts) (p : Fin T) (hp : ts p = mk)
    (hc : Fl.callee Rd ts p = Fl'.callee Rd ts p) :
    Fl.afterAdded K N Rs mk mrow vq ts p = Fl'.afterAdded K N Rs mk mrow vq ts p := by
  obtain ⟨h1, h2, -⟩ := file_mark_row A hS2 hTpl hF hwf hS1 ts hts hdom
  obtain ⟨h1', h2', -⟩ := file_mark_row A hS2 hTpl hF' hwf' hS1' ts hts hdom
  cases hcp : Fl.callee Rd ts p with
  | none =>
    rw [h1 p hp hcp, h1' p hp (by rw [← hc]; exact hcp)]
  | some P =>
    funext c
    obtain ⟨f1, p1, v1⟩ := h2 p hp P hcp c
    obtain ⟨f2, p2, v2⟩ := h2' p hp P (by rw [← hc]; exact hcp) c
    exact eq_of_PZ p1 p2 (by rw [v1, v2])

end VC
