/-
VC.ProgFacts: what the file level needs of every program of a file, proved once per template.
* `UnitStatic`: the facts of a unit that do not depend on the mark (made by `mkUnit` in the reading's context with the program's
  name column, from forms that read codes at 2^-14 off the anchor; distinct columns, below d, the gate only where the veto is 0);
* `MarkVal`: the integer state of a mark row that calls the program with the classes cls at its places;
* `CalledOK`: from such a state its stages but the last run exactly through integer states of mark rows, and the last stage is the
  writer of the label of the final state, which is the program's answer on cls;
* `TemplateOK`: both, for every stage list that `progStages` makes of the program.
-/
import VC.FileRun

namespace VC

/-- the name column of a program: the code column of its name at reading place 1 -/
def nameColOf (Rd : Reading) (P : Prog) : ℕ := ((Rd.code 1).cols.lookup P.name).getD 0

/-- the context of the gate layers at a mark: the reading's anchor and scale (all that `UnitOK` reads of its context) -/
def ctxR (M : HostC) (Rd : Reading) : Ctx :=
  { d := M.d, sig := Rd.sig, anchor := Rd.anchor, pool := poolOf M Rd, upl := M.upl, vetoZero := M.vetoZero, Kv := M.Kv,
    nameCol := 0, nameExp := (Rd.code 1).exp, constCol := Rd.constCol }

/-- what a program answers on the classes cls of its places -/
def Prog.answerCls (cls : ℕ → String) : Prog → Option String
  | .A P => P.outOf (P.run cls)
  | .B P => P.lookup (P.sums cls)

theorem Prog.answerAt_eq (Rd : Reading) {V T : ℕ} (ts : Fin T → Fin V) (p : Fin T) (P : Prog) :
    P.answerAt Rd ts p = P.answerCls (fun q => classAtL Rd (P.cls q) q (tokAt ts p (q + 1))) := by
  cases P <;> rfl

/-- the facts of a unit that do not depend on the mark -/
structure UnitStatic (Rd : Reading) (d vq nameCol : ℕ) (u : SUnit) : Prop where
  made : ∃ (Cu : Ctx) (gL uL : Lin) (down : List (ℕ × ℚ)), mkUnit Cu gL uL down = .ok u ∧ FormOK Cu gL ∧ FormOK Cu uL ∧
    Cu.nameCol = nameCol ∧ Cu.constCol = Rd.constCol ∧ Cu.anchor = Rd.anchor ∧ Cu.sig = Rd.sig ∧ Cu.nameExp = CODE_EXP
  gk : (u.gate.map (·.1)).Nodup
  uk : (u.up.map (·.1)).Nodup
  gc : ∀ e ∈ u.gate, e.1 < d ∧ Cert.fld vq e.1 % 32768 = 0
  uc : ∀ e ∈ u.up, e.1 < d

/-- the integer state of a mark row that calls P with the classes cls at its places: 1 in P's name column and in the constant
column, 1 or 0 in the code column of every class of every place of P as the class is cls or not, 0 in the pool, every value 0 or 1 -/
structure MarkVal (M : HostC) (Rd : Reading) (P : Prog) (val0 : ℕ → ℤ) (cls : ℕ → String) : Prop where
  name : val0 (nameColOf Rd P) = 1
  const : val0 Rd.constCol = 1
  codes : ∀ q, 1 ≤ q → ∀ nm ∈ P.cls q, ∀ col, (Rd.code (q + 1)).cols.lookup nm = some col →
    val0 col = if nm = cls q then 1 else 0
  mem : ∀ q, 1 ≤ q → P.cls q ≠ [] → cls q ∈ P.cls q
  pool : ∀ c ∈ poolOf M Rd, val0 c = 0
  zo : ∀ c, val0 c = 0 ∨ val0 c = 1

/-- the writer of a program's stages at the final state w: the last stage is `writerUnits` of a context of the reading with the
program's name column, for a form z whose value at w is sv (below its recorded largest value), and the labels -/
def WriterOf (Rd : Reading) (lib : AnsLib) (d : ℕ) (P : Prog) (stages : List (List SUnit)) (w : ℕ → ℤ)
    (labels : List (Option String)) (sv : ℕ) : Prop :=
  ∃ (Cw : Ctx) (z : Lin), writerUnits Cw lib z labels = .ok (stages.getD (stages.length - 1) []) ∧
    Cw.anchor = Rd.anchor ∧ Cw.sig = Rd.sig ∧ Cw.d = d ∧ Cw.nameCol = nameColOf Rd P ∧ Cw.constCol = Rd.constCol ∧
    Cw.nameExp = CODE_EXP ∧ FormOK Cw z ∧ z.eval w = sv ∧ (sv : ℤ) ≤ z.hi.getD ((labels.length : ℤ) - 1) ∧
    sv < labels.length

/-- **the called program at a mark**: from the integer state val0 its stages but the last run exactly through the integer states
stA k of mark rows (codes at most 255 in size, squares adding up to at most 2^19, changes only in the pool), and the last stage is
the writer of the label of the final state, which is the program's answer on the classes cls -/
structure CalledOK (M : HostC) (Rd : Reading) (lib : AnsLib) (d vq : ℕ) (P : Prog) (stages : List (List SUnit))
    (val0 : ℕ → ℤ) (cls : ℕ → String) (stA : ℕ → ℕ → ℤ) : Prop where
  start : stA 0 = val0
  len : 1 ≤ stages.length
  units : ∀ k, k + 1 < stages.length → ∀ u ∈ stages.getD k [], UnitOK (ctxR M Rd) (stA k) d vq u
  int : ∀ k, k + 1 < stages.length → ∀ u ∈ stages.getD k [], ∀ ch, ∃ z : ℤ,
    SUnit.contrib Rd.sig Rd.anchor u (stA k) ch = z * pow2 (-14)
  bud : ∀ k, k + 1 < stages.length → ∀ ch,
    ((stages.getD k []).map fun u => |SUnit.contrib Rd.sig Rd.anchor u (stA k) ch|).sum ≤ 2 ^ 24 * pow2 (-14)
  step : ∀ k, k + 1 < stages.length → ∀ ch,
    ((stages.getD k []).map fun u => SUnit.contrib Rd.sig Rd.anchor u (stA k) ch).sum =
      ((stA (k + 1) ch - stA k ch : ℤ) : ℚ) * pow2 (-14)
  fresh : ∀ k, k + 1 < stages.length → ∀ ch, stA (k + 1) ch ≠ stA k ch → stA k ch = 0
  range : ∀ k, k < stages.length → ∀ c, |stA k c| ≤ 255
  sq : ∀ k, k < stages.length → ∑ c : Fin d, (stA k c.val) ^ 2 ≤ 2 ^ 19
  pool : ∀ k, k < stages.length → ∀ c, stA k c ≠ val0 c → c ∈ poolOf M Rd
  wunits : ∀ u ∈ stages.getD (stages.length - 1) [], UnitOK (ctxR M Rd) (stA (stages.length - 1)) d vq u
  writer : ∃ (labels : List (Option String)) (sv : ℕ),
    WriterOf Rd lib d P stages (stA (stages.length - 1)) labels sv ∧ labels.getD sv none = P.answerCls cls

/-- a unit made by `mkUnit` in a context of the reading with the name column nameCol, from forms that read codes at 2^-14 off the
anchor (the part of `UnitStatic` that the template gives; the rest follows from the checks of `progStages`) -/
def MadeOK (Rd : Reading) (nameCol : ℕ) (u : SUnit) : Prop :=
  ∃ (Cu : Ctx) (gL uL : Lin) (down : List (ℕ × ℚ)), mkUnit Cu gL uL down = .ok u ∧ FormOK Cu gL ∧ FormOK Cu uL ∧
    Cu.nameCol = nameCol ∧ Cu.constCol = Rd.constCol ∧ Cu.anchor = Rd.anchor ∧ Cu.sig = Rd.sig ∧ Cu.nameExp = CODE_EXP

/-- **what the file level needs of a program** (proved once per template, for the programs that are well formed for a well-formed
reading): every unit of every stage that `progStages` makes of it is made by `mkUnit` (`MadeOK`) with its name column; and at every
mark row that calls it (`MarkVal`, squares adding up to at most the number of reading places plus one) its stages run
(`CalledOK`) -/
def TemplateOK (M : HostC) (Rd : Reading) (lib : AnsLib) (d vq : ℕ) (P : Prog) : Prop :=
  ∀ stages, progStages M Rd lib P = .ok stages →
    (∀ st ∈ stages, ∀ u ∈ st, MadeOK Rd (nameColOf Rd P) u) ∧
    ∀ val0 cls, MarkVal M Rd P val0 cls → (∑ c : Fin d, (val0 c.val) ^ 2 ≤ Rd.codes.length + 1) →
      ∃ stA, CalledOK M Rd lib d vq P stages val0 cls stA

end VC
