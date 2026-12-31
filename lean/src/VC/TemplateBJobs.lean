/-
VC.TemplateBJobs: the interface between the builds of Template B (one sum: narrow or period path; several sums) and `TemplateOK`
for Template B.  A build at a mark is described by its list of evaluation jobs J with the values σ they write (`TBJobs`): every
layer holds exactly the units of its jobs, every job evaluates a constant table with values in [0, 256) at a form that lies in the
table's range, into its own fresh column of the pool, and writes its value at every assignment that agrees with σ below its layer
(`runStages_jobs`).  `TBProducer` is what every path of `sumsUnits` provides; the bf16 bridge for such evaluations and for the
writer is stated as the propositions `EvalUnitsB` and `WriterUnitsB`.
-/
import VC.TemplateBMulti
import VC.EvalBridge2

namespace VC.TB

open VC

/-! ## The jobs of a build -/

/-- **the jobs of a Template B build at a mark** (the builder state s, the program's layers first .. layer - 1, the whole numbers
val at the mark): the list J of jobs (job, evaluated form, constant table) with the values σ that they write -/
structure TBJobs (C : Ctx) (s : BState) (first layer : ℕ) (val : ℕ → ℤ) (J : List (Job × Lin × List ℤ)) (σ : ℕ → ℤ) :
    Prop where
  layers : ∀ L, unitsAt s L = ((J.map (·.1)).filter (fun j => decide (j.L = L))).flatMap (·.us)
  lo : ∀ x ∈ J, first ≤ x.1.L
  hi : ∀ x ∈ J, x.1.L < layer
  cols : (J.map (·.1.col)).Nodup
  pool : ∀ x ∈ J, x.1.col ∈ C.pool
  used : ∀ x ∈ J, x.1.col ∈ s.used
  eval : ∀ x ∈ J, evaluate C x.2.1 (x.2.2.map Lin.ofConst) x.1.col CODE_EXP = .ok x.1.us
  form : ∀ x ∈ J, FormOK C x.2.1
  tab : ∀ x ∈ J, ∀ v ∈ x.2.2, 0 ≤ v ∧ v < 256
  out : ∀ c, (∀ x ∈ J, x.1.col ≠ c) → σ c = val c
  range : ∀ x ∈ J, 0 ≤ σ x.1.col ∧ σ x.1.col < 256
  zval : ∀ x ∈ J, ∀ v, AgreeBefore (J.map (·.1)) σ x.1.L v →
    0 ≤ x.2.1.eval v ∧ x.2.1.eval v ≤ x.2.1.hi.getD ((x.2.2.length : ℤ) - 1)
  job : ∀ x ∈ J, ∀ v, AgreeBefore (J.map (·.1)) σ x.1.L v →
    (x.1.us.map fun u => SUnit.contrib C.sig C.anchor u v x.1.col).sum = (σ x.1.col : ℚ) * pow2 CODE_EXP
  codeMax : ∀ x ∈ J, ∃ e ∈ s.codeMax, e.1 = x.1.col ∧ σ x.1.col ≤ (e.2 : ℤ)

/-- **what every path of `sumsUnits` provides** (for the programs with m sums of the path): for the build from the empty state, at
every mark where place q holds the class c q, the jobs J with their values, and the writer's form z (reading code columns) whose
value after the layers lies in the range of the labels (at most 256 of them) with the label of the lookup at the sums -/
def TBProducer (C : Ctx) (P : ProgB) (codes : ℕ → Codes) (first : ℕ) : Prop :=
  ∀ (z : Lin) (labels : List (Option String)) (layer : ℕ) (s : BState),
    (sumsUnits C P codes first).run BState.empty = .ok ((z, labels, layer), s) →
    ∀ (c : ℕ → String) (val : ℕ → ℤ), (∀ q, 1 ≤ q → q ≤ P.W → c q ∈ P.cls q) →
      (∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, ∀ col, (codes q).cols.lookup nm = some col →
        val col = if nm = c q then 1 else 0) →
      (∀ c ∈ C.pool, val c = 0) → val C.nameCol = 1 → val C.constCol = 1 →
      FormOK C z ∧ labels.length ≤ 256 ∧ first ≤ layer ∧
      ∃ (J : List (Job × Lin × List ℤ)) (σ : ℕ → ℤ), TBJobs C s first layer val J σ ∧
        0 ≤ z.eval (runStages C.sig C.anchor s first val (layer - first)) ∧
        z.eval (runStages C.sig C.anchor s first val (layer - first)) < labels.length ∧
        z.eval (runStages C.sig C.anchor s first val (layer - first)) ≤ z.hi.getD ((labels.length : ℤ) - 1) ∧
        labels.getD (z.eval (runStages C.sig C.anchor s first val (layer - first))).toNat none = P.lookup (P.sums c)

/-- **what the producers assume** of the context of the build and of the program (the hypotheses of `sums_right1`, and m >= 1) -/
structure TBHyps (C : Ctx) (P : ProgB) (codes : ℕ → Codes) : Prop where
  na : C.nameCol ≠ C.anchor
  ca : C.constCol ≠ C.anchor
  nexp : C.nameExp = CODE_EXP
  m1 : 1 ≤ P.m
  nd : ∀ q, 1 ≤ q → q ≤ P.W → (P.cls q).Nodup
  len : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, (P.val q nm).length = P.m
  code : ∀ q, 1 ≤ q → q ≤ P.W → (codes q).exp = CODE_EXP ∧ ((codes q).cols.map (·.2)).Nodup ∧
    ∀ e ∈ (codes q).cols, e.2 ≠ C.anchor ∧ e.2 ≠ C.nameCol ∧ e.2 ≠ C.constCol ∧ e.2 ∉ C.pool
  disj : ∀ q q', 1 ≤ q → q ≤ P.W → 1 ≤ q' → q' ≤ P.W → q ≠ q' →
    ∀ e ∈ (codes q).cols, ∀ e' ∈ (codes q').cols, e.2 ≠ e'.2
  poolOK : ∀ c ∈ C.pool, TermOK C (c, 1, CODE_EXP)
  nn : C.nameCol ∉ C.pool
  cn : C.constCol ∉ C.pool

/-! ## The bf16 bridge for Template B, as propositions -/

/-- the bf16 bridge for the units of one evaluation of a constant table with values in [0, 256) at a form in the table's range
(Template B; the bound of the down rows from `downsum_le`) -/
def EvalUnitsB : Prop :=
  ∀ (C : Ctx) (z : Lin) (tab : List ℤ) (outCol : ℕ) (us : List SUnit) (val : ℕ → ℤ),
    evaluate C z (tab.map Lin.ofConst) outCol CODE_EXP = .ok us →
    C.nameCol ≠ C.anchor → C.constCol ≠ C.anchor → C.nameExp = CODE_EXP →
    val C.nameCol = 1 → val C.constCol = 1 → FormOK C z →
    0 ≤ z.eval val → z.eval val ≤ z.hi.getD ((tab.length : ℤ) - 1) → (∀ x ∈ tab, 0 ≤ x ∧ x < 256) →
    (∀ u ∈ us, UnitAt C val outCol u) ∧
      (us.map fun u => |SUnit.contrib C.sig C.anchor u val outCol|).sum ≤ 2 ^ 24 * pow2 (-14)

/-- the writer's units for a form of value at most 255 (Template B; the counterpart of `writer_unitsAt`, which needs 16) -/
def WriterUnitsB : Prop :=
  ∀ (C : Ctx) (lib : AnsLib) (z : Lin) (labels : List (Option String)) (us : List SUnit) (val : ℕ → ℤ),
    writerUnits C lib z labels = .ok us → FormOK C z → z.eval val ≤ 255 →
    ∀ u ∈ us, ∃ (gL uL : Lin) (down : List (ℕ × ℚ)), mkUnit C gL uL down = .ok u ∧ FormOK C gL ∧ FormOK C uL ∧
      gL.eval val ≤ 256 ∧ (∃ (mb : ℤ) (tb : ℕ), uL.eval val = mb * 2 ^ tb ∧ |mb| ≤ 256 ∧ tb ≤ 100) ∧
      (0 < gL.eval val → ∃ (mm : ℤ) (t : ℕ), gL.eval val * uL.eval val = mm * 2 ^ t ∧ |mm| ≤ 256 ∧ t ≤ 100)

end VC.TB
