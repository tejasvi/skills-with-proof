/-
VC.TemplateBStages: Template B with several sums (m > 1), lemma group L10 of the general theorem: the stages of
`planStageUnits` after the class codes.
(i) The table of an intermediate stage: its units write, at every assignment where the combination so far has the class a < nAcc
and the next sum the class b < n, the class of the joint index a n + b, which is below the number of classes after the stage
(`stageJob_contrib`, `stage_class`).
(ii) One induction over the stages of `planStageUnits` and of `planStages` together (`stages_sem`): the jobs that the stages place,
and after every stage the code of the combination has the plan's class of the reachable tuple as its value; at the last stage the
writer reads the joint index, whose label is the lookup (the plan's kept check).
The jobs of a whole program (class codes and stages) are one list J with the values σ that they write (VC.TemplateBRun
`runStages_jobs`): the job of a stage may share a layer with the class code jobs of later sums, so the stages are not levels of
their own.
-/
import VC.TemplateBPlan

namespace VC.TB

open VC

/-! ## Codes ready from a layer -/

/-- v agrees with σ on every column that the jobs J write only in layers below L, and on every column that no job of J writes -/
def AgreeBefore (J : List Job) (σ : ℕ → ℤ) (L : ℕ) (v : ℕ → ℤ) : Prop :=
  ∀ c, (∀ j ∈ J, j.col = c → j.L < L) → v c = σ c

/-- a code form ready from layer `ready` with the value a: its terms read code columns, its columns are distinct, and it takes the
value a at every assignment that agrees with σ below `ready` -/
def CodeAt (C : Ctx) (J : List Job) (σ : ℕ → ℤ) (F : Lin) (ready : ℕ) (a : ℤ) : Prop :=
  (∀ e ∈ F.terms, TermOK C e) ∧ F.WF ∧ ∀ v, AgreeBefore J σ ready v → F.eval v = a

theorem AgreeBefore.mono {J : List Job} {σ : ℕ → ℤ} {L L' : ℕ} {v : ℕ → ℤ} (h : AgreeBefore J σ L' v) (hL : L ≤ L') :
    AgreeBefore J σ L v :=
  fun c hc => h c (fun j hj hjc => lt_of_lt_of_le (hc j hj hjc) hL)

theorem CodeAt.mono {C : Ctx} {J : List Job} {σ : ℕ → ℤ} {F : Lin} {r r' : ℕ} {a : ℤ} (h : CodeAt C J σ F r a)
    (hr : r ≤ r') : CodeAt C J σ F r' a :=
  ⟨h.1, h.2.1, fun v hv => h.2.2 v (hv.mono hr)⟩

/-- **the values after n layers agree with σ below layer first + n** (under the hypotheses of `runStages_jobs`) -/
theorem agreeBefore_runStages (sig anchor first K : ℕ) (s : BState) (val σ : ℕ → ℤ) (J : List Job)
    (hlayers : ∀ L, first ≤ L → L < first + K → unitsAt s L = (J.filter (fun j => decide (j.L = L))).flatMap (·.us))
    (hfirst : ∀ j ∈ J, first ≤ j.L)
    (hcols : (J.map (·.col)).Nodup)
    (hout : ∀ c, (∀ j ∈ J, j.col ≠ c) → σ c = val c)
    (hfresh : ∀ j ∈ J, val j.col = 0)
    (hdown : ∀ j ∈ J, ∀ u ∈ j.us, ∀ ch, ch ≠ j.col → u.down.lookup ch = none)
    (hjob : ∀ j ∈ J, ∀ v : ℕ → ℤ, AgreeBefore J σ j.L v →
      (j.us.map fun u => SUnit.contrib sig anchor u v j.col).sum = (σ j.col : ℚ) * pow2 CODE_EXP) :
    ∀ n, n ≤ K → AgreeBefore J σ (first + n) (runStages sig anchor s first val n) := by
  intro n hn c hc
  rw [runStages_jobs sig anchor first K s val σ J hlayers hfirst hcols hout hfresh hdown hjob n hn c]
  by_cases hw : ∃ j ∈ J, j.col = c
  · obtain ⟨j, hj, hjc⟩ := hw
    rw [if_pos ⟨j, hj, hjc, hc j hj hjc⟩]
  · rw [if_neg (fun ⟨j, hj, hjc, _⟩ => hw ⟨j, hj, hjc⟩)]
    exact (hout c (fun j hj hjc => hw ⟨j, hj, hjc⟩)).symm

/-! ## Small tools -/

theorem mem_of_getElem?_stg {α : Type} : ∀ (l : List α) (k : ℕ) (a : α), l[k]? = some a → a ∈ l
  | [], k, a, h => by simp at h
  | x :: l, 0, a, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp
  | x :: l, k + 1, a, h => by
    simp only [List.getElem?_cons_succ] at h
    exact List.mem_cons.mpr (Or.inr (mem_of_getElem?_stg l k a h))

theorem zip_getElem?_stg {α β : Type} : ∀ (l1 : List α) (l2 : List β) (k : ℕ) (a : α) (b : β),
    l1[k]? = some a → l2[k]? = some b → (l1.zip l2)[k]? = some (a, b)
  | [], _, k, a, b, h1, _ => by simp at h1
  | _ :: _, [], k, a, b, _, h2 => by simp at h2
  | x :: l1, y :: l2, 0, a, b, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1
    subst h2
    simp
  | x :: l1, y :: l2, k + 1, a, b, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1 h2
    simp only [List.zip_cons_cons, List.getElem?_cons_succ]
    exact zip_getElem?_stg l1 l2 k a b h1 h2

theorem drop_eq_cons_stg {α : Type} : ∀ (l : List α) (n : ℕ) (a : α) (t : List α) (d : α), l.drop n = a :: t →
    l.getD n d = a ∧ l.drop (n + 1) = t
  | [], n, a, t, d, h => by simp at h
  | x :: l, 0, a, t, d, h => by
    simp only [List.drop_zero, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp⟩
  | x :: l, n + 1, a, t, d, h => by
    simp only [List.drop_succ_cons] at h
    simp only [List.getD_cons_succ, List.drop_succ_cons]
    exact drop_eq_cons_stg l n a t d h

theorem getD_of_getElem?_stg {α : Type} (l : List α) (j : ℕ) (d a : α) (h : l[j]? = some a) : l.getD j d = a := by
  simp only [List.getD_eq_getElem?_getD, h, Option.getD_some]

theorem toNat_cast_stg (p : ℕ) : ((p : ℤ)).toNat = p := by
  first
    | simp
    | omega

theorem stg_lt (a cb nAcc n : ℕ) (ha : a < nAcc) (hcb : cb < n) : a * n + cb < nAcc * n :=
  calc a * n + cb < a * n + n := Nat.add_lt_add_left hcb _
    _ = (a + 1) * n := by ring
    _ ≤ nAcc * n := Nat.mul_le_mul (Nat.succ_le_of_lt ha) (le_refl n)

/-! ## The joint index of a stage -/

theorem plusR_cases_stg (L M : Lin) (lo hi : ℤ) :
    L.plusR M lo hi = Lin.make (L.const + M.const) [] none none none ∨
    L.plusR M lo hi = Lin.make (L.const + M.const) ((Lin.mergeTerms L.terms M.terms).filter fun e => e.2.1 ≠ 0)
      (some lo) (some hi) none := by
  by_cases hemp : ((Lin.mergeTerms L.terms M.terms).filter fun e => e.2.1 ≠ 0).isEmpty = true
  · left
    unfold Lin.plusR
    dsimp only
    rw [if_pos hemp]
  · right
    unfold Lin.plusR
    dsimp only
    rw [if_neg hemp]

theorem make_hi_some_stg (c : ℤ) (t : List (ℕ × ℤ × ℤ)) (lo hi : ℤ) :
    (Lin.make c t (some lo) (some hi) none).hi = some hi := by
  rw [make_def]
  simp

/-- the largest value that a sum with a given range records: that range's end, or the constant when no term is left -/
theorem plusR_hi_stg (L M : Lin) (lo hi : ℤ) :
    (L.plusR M lo hi).hi = some hi ∨
      ((L.plusR M lo hi).terms = [] ∧ (L.plusR M lo hi).hi = some (L.plusR M lo hi).const) := by
  rcases plusR_cases_stg L M lo hi with e | e
  · right
    rw [e]
    first
      | exact ⟨rfl, rfl⟩
      | (constructor <;> simp [Lin.make, setU, insU])
  · left
    rw [e]
    exact make_hi_some_stg _ _ _ _

/-- the columns and exponents of a multiple's terms are those of the form -/
theorem terms_scaled_from (L : Lin) (a : ℤ) : ∀ e ∈ (L.scaled a).terms, ∃ e' ∈ L.terms, e'.1 = e.1 ∧ e'.2.2 = e.2.2 := by
  intro e he
  have key : ∀ (lo hi : Option ℤ) (vs : Option (List ℤ)),
      e ∈ (Lin.make (L.const * a) (L.terms.map fun e => (e.1, e.2.1 * a, e.2.2)) lo hi vs).terms →
      ∃ e' ∈ L.terms, e'.1 = e.1 ∧ e'.2.2 = e.2.2 := by
    intro lo hi vs h
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (make_terms_mem h)
    exact ⟨f, hf, rfl, rfl⟩
  unfold Lin.scaled at he
  simp only at he
  split at he
  · exact key _ _ _ he
  · split_ifs at he
    · exact key _ _ _ he
    · exact key _ _ _ he
  · exact key _ _ _ he

/-- the joint index of a stage: the code of the combination so far times n plus the code of the next sum, with the range
0 .. prod - 1 (as `planStageUnits` builds it) -/
def stageZ (acc b : Lin) (n prod : ℕ) : Lin := (acc.scaled (n : ℤ)).plusR b 0 ((prod : ℤ) - 1)

/-- the table of a stage: the class of every joint index 0 .. prod - 1 (a joint index without a class takes the class before
it), as constant forms (as `planStageUnits` builds it) -/
def stageTable (smap : List (ℤ × ℕ)) (prod : ℕ) : List Lin :=
  (fillTable smap ((List.range prod).map fun (j : ℕ) => (j : ℤ))).map Lin.ofConst

theorem stageZ_terms (C : Ctx) (acc b : Lin) (n prod : ℕ) (hacc : ∀ e ∈ acc.terms, TermOK C e)
    (hb : ∀ e ∈ b.terms, TermOK C e) : ∀ e ∈ (stageZ acc b n prod).terms, TermOK C e := by
  intro e he
  obtain ⟨e', he', h1, h2⟩ := terms_plusR_from (acc.scaled (n : ℤ)) b 0 ((prod : ℤ) - 1) e he
  have hok : TermOK C e' := by
    rcases List.mem_append.mp he' with h3 | h3
    · obtain ⟨e'', he'', h4, h5⟩ := terms_scaled_from acc (n : ℤ) e' h3
      obtain ⟨a1, a2, a3, a4⟩ := hacc e'' he''
      exact ⟨h5 ▸ a1, h4 ▸ a2, h4 ▸ a3, h4 ▸ a4⟩
    · exact hb e' h3
  obtain ⟨a1, a2, a3, a4⟩ := hok
  exact ⟨h2 ▸ a1, h1 ▸ a2, h1 ▸ a3, h1 ▸ a4⟩

theorem stageZ_eval (acc b : Lin) (n prod : ℕ) (hwf : acc.WF) (v : ℕ → ℤ) :
    (stageZ acc b n prod).eval v = (n : ℤ) * acc.eval v + b.eval v := by
  unfold stageZ
  rw [eval_plusR _ _ _ _ _ (Lin.wf_scaled acc hwf _), Lin.eval_scaled]

theorem stageZ_le_hi (acc b : Lin) (n prod : ℕ) (v : ℕ → ℤ) (d : ℤ)
    (h : (stageZ acc b n prod).eval v ≤ (prod : ℤ) - 1) :
    (stageZ acc b n prod).eval v ≤ (stageZ acc b n prod).hi.getD d := by
  rcases plusR_hi_stg (acc.scaled (n : ℤ)) b 0 ((prod : ℤ) - 1) with e | ⟨ht, e⟩
  · have e' : (stageZ acc b n prod).hi = some ((prod : ℤ) - 1) := e
    rw [e', Option.getD_some]
    exact h
  · have e' : (stageZ acc b n prod).hi = some (stageZ acc b n prod).const := e
    have ht' : (stageZ acc b n prod).terms = [] := ht
    rw [e', Option.getD_some]
    exact le_of_eq (by rw [eval_eq, ht', evalTerms_nil, add_zero])

/-! ## (i) The table of an intermediate stage -/

/-- **(i) the table of an intermediate stage**: the units that evaluate the stage's table at its joint index into column col
write, at every assignment where the code of the combination has the value a < nAcc and the code of the next sum the value
cb < n, the class of the joint index a n + cb (M3a, the evaluation of one table, as the hypothesis `EvalSumProp`) -/
theorem stageJob_contrib (C : Ctx) (hE : EvalSumProp C) (acc b : Lin) (nAcc n : ℕ) (smap : List (ℤ × ℕ)) (col : ℕ)
    (us : List SUnit) (hus : evaluate C (stageZ acc b n (nAcc * n)) (stageTable smap (nAcc * n)) col CODE_EXP = .ok us)
    (hacc : ∀ e ∈ acc.terms, TermOK C e) (hwf : acc.WF) (hb : ∀ e ∈ b.terms, TermOK C e)
    (v : ℕ → ℤ) (hn : v C.nameCol = 1) (hc : v C.constCol = 1)
    (a cb : ℕ) (ha : acc.eval v = a) (hcb : b.eval v = cb) (ha' : a < nAcc) (hcb' : cb < n)
    (cl : ℕ) (hcl : smap.lookup ((a * n + cb : ℕ) : ℤ) = some cl) :
    (us.map fun u => SUnit.contrib C.sig C.anchor u v col).sum = (((cl : ℤ)) : ℚ) * pow2 CODE_EXP := by
  have hprod : a * n + cb < nAcc * n := stg_lt a cb nAcc n ha' hcb'
  have hzev : (stageZ acc b n (nAcc * n)).eval v = ((a * n + cb : ℕ) : ℤ) := by
    rw [stageZ_eval acc b n _ hwf v, ha, hcb]
    push_cast
    ring
  have hlen : (stageTable smap (nAcc * n)).length = nAcc * n := by
    unfold stageTable
    rw [List.length_map, fillTable_length, List.length_map, List.length_range]
  have hk : ((List.range (nAcc * n)).map fun (j : ℕ) => (j : ℤ))[a * n + cb]? = some ((a * n + cb : ℕ) : ℤ) := by
    rw [List.getElem?_map, List.getElem?_range hprod]
    rfl
  have hget : (stageTable smap (nAcc * n)).getD (a * n + cb) default = Lin.ofConst (cl : ℤ) := by
    unfold stageTable
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, fillTable_at smap _ (a * n + cb) _ cl hk hcl]
    rfl
  rw [hE (stageZ acc b n (nAcc * n)) (stageTable smap (nAcc * n)) col us hus v hn hc ?_ ?_ ?_, hzev, toNat_cast_stg,
    hget, Lin.eval_ofConst]
  · intro L hL e he
    rcases List.mem_cons.mp hL with hL | hL
    · rw [hL] at he
      exact stageZ_terms C acc b n (nAcc * n) hacc hb e he
    · unfold stageTable at hL
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hL
      rw [terms_ofConst] at he
      cases he
  · refine ⟨by rw [hzev]; positivity, by rw [hzev, hlen]; exact_mod_cast hprod, ?_⟩
    apply stageZ_le_hi
    rw [hzev]
    exact Int.le_sub_one_of_lt (by exact_mod_cast hprod)
  · intro L hL
    rcases List.mem_cons.mp hL with hL | hL
    · rw [hL]
      exact wf_plusR _ _ _ _ (Lin.wf_scaled acc hwf _)
    · unfold stageTable at hL
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hL
      exact wf_ofConst _

/-- **(i) the range of a stage's value**: the joint index of a reachable tuple has a class, below the number of classes after the
stage -/
theorem stage_class (rows : List (ℤ × List ℤ × Option String)) (j : ℤ) (hj : j ∈ rows.map (·.1)) :
    ∃ c, (classMap rows).1.lookup j = some c ∧ c < (classMap rows).2 := by
  obtain ⟨c, hc⟩ := classMap_lookup rows j hj
  exact ⟨c, hc, classMap_lt rows j c hc⟩

/-! ## The plan's stages (`planStages`) -/

/-- the joint indices of stage i over the reachable tuples: the class of the combination so far times nI plus the class of sum i -/
def stgComb (acc : List ℕ) (rowRed : List (List ℕ)) (nI i : ℕ) : List ℤ :=
  (acc.zip rowRed).map fun e => ((e.1 * nI + e.2.getD i 0 : ℕ) : ℤ)

/-- the rows of the class map of stage i: joint index, the classes of the sums still to come, label -/
def stgRows (labs : List (Option String)) (rowRed : List (List ℕ)) (comb : List ℤ) (i : ℕ) :
    List (ℤ × List ℤ × Option String) :=
  comb.zip ((rowRed.map fun rr => (rr.drop (i + 1)).map fun c => (c : ℤ)).zip labs)

/-- the class map of stage i and its number of classes -/
def stgCM (labs : List (Option String)) (rowRed : List (List ℕ)) (comb : List ℤ) (i : ℕ) : List (ℤ × ℕ) × ℕ :=
  classMap (stgRows labs rowRed comb i)

/-- the classes of the combination after stage i over the reachable tuples -/
def stgAcc (labs : List (Option String)) (rowRed : List (List ℕ)) (acc : List ℕ) (nI i : ℕ) : List ℕ :=
  (stgComb acc rowRed nI i).map fun j => ((stgCM labs rowRed (stgComb acc rowRed nI i) i).1.lookup j).getD 0

/-- **the class of the reachable tuple k after stage i**: its joint index a nI + rr[i] has a class cl, below the number of
classes after the stage, and cl is the tuple's entry of the plan's classes after the stage -/
theorem stg_index (labs : List (Option String)) (rowRed : List (List ℕ)) (acc : List ℕ) (nI i k a : ℕ) (rr : List ℕ)
    (lab : Option String) (ha : acc[k]? = some a) (hrr : rowRed[k]? = some rr) (hlab : labs[k]? = some lab) :
    ∃ cl, (stgCM labs rowRed (stgComb acc rowRed nI i) i).1.lookup ((a * nI + rr.getD i 0 : ℕ) : ℤ) = some cl ∧
      cl < (stgCM labs rowRed (stgComb acc rowRed nI i) i).2 ∧
      (stgAcc labs rowRed acc nI i)[k]? = some cl := by
  have hc : (stgComb acc rowRed nI i)[k]? = some ((a * nI + rr.getD i 0 : ℕ) : ℤ) := by
    unfold stgComb
    rw [List.getElem?_map, zip_getElem?_stg acc rowRed k a rr ha hrr]
    rfl
  have hkeys : (rowRed.map fun rr => (rr.drop (i + 1)).map fun c => (c : ℤ))[k]? =
      some ((rr.drop (i + 1)).map fun c => (c : ℤ)) := by
    rw [List.getElem?_map, hrr]
    rfl
  have hrow := zip_getElem?_stg _ _ k _ _ hc (zip_getElem?_stg _ _ k _ _ hkeys hlab)
  have hmem : ((a * nI + rr.getD i 0 : ℕ) : ℤ) ∈ (stgRows labs rowRed (stgComb acc rowRed nI i) i).map (·.1) :=
    List.mem_map.mpr ⟨_, mem_of_getElem?_stg _ _ _ hrow, rfl⟩
  obtain ⟨cl, hcl0, hlt0⟩ := stage_class _ _ hmem
  have hcl : (stgCM labs rowRed (stgComb acc rowRed nI i) i).1.lookup ((a * nI + rr.getD i 0 : ℕ) : ℤ) = some cl := hcl0
  have hlt : cl < (stgCM labs rowRed (stgComb acc rowRed nI i) i).2 := hlt0
  refine ⟨cl, hcl, hlt, ?_⟩
  unfold stgAcc
  rw [List.getElem?_map, hc]
  simp only [Option.map, hcl, Option.getD_some]

/-- one stage of `planStages` before the last sum -/
theorem planStages_step (labs : List (Option String)) (rowRed : List (List ℕ)) (sizes : List ℕ) (m fuel i : ℕ)
    (acc : List ℕ) (nAcc : ℕ) (r : List (List (ℤ × ℕ)) × List (ℕ × ℕ × ℕ) × List ℕ × ℕ)
    (h : planStages labs rowRed sizes m (fuel + 1) i acc nAcc = .ok r) (hmi : ¬ m ≤ i) :
    nAcc * sizes.getD i 0 ≤ 256 ∧
    ∃ r', planStages labs rowRed sizes m fuel (i + 1) (stgAcc labs rowRed acc (sizes.getD i 0) i)
        (stgCM labs rowRed (stgComb acc rowRed (sizes.getD i 0) i) i).2 = .ok r' ∧
      r = ((stgCM labs rowRed (stgComb acc rowRed (sizes.getD i 0) i) i).1 :: r'.1,
        (nAcc, sizes.getD i 0, (stgCM labs rowRed (stgComb acc rowRed (sizes.getD i 0) i) i).2) :: r'.2.1,
        r'.2.2.1, r'.2.2.2) := by
  simp only [planStages] at h
  rw [if_neg hmi] at h
  by_cases hp : nAcc * sizes.getD i 0 > 256
  · rw [if_pos hp] at h
    cases h
  · rw [if_neg hp] at h
    obtain ⟨r', h1, h2⟩ := except_bind_ok _ _ _ h
    cases h2
    exact ⟨by omega, r', h1, rfl⟩

/-- `planStages` at a stage after the last sum: the classes pass through -/
theorem planStages_done (labs : List (Option String)) (rowRed : List (List ℕ)) (sizes : List ℕ) (m fuel i : ℕ)
    (acc : List ℕ) (nAcc : ℕ) (r : List (List (ℤ × ℕ)) × List (ℕ × ℕ × ℕ) × List ℕ × ℕ)
    (h : planStages labs rowRed sizes m fuel i acc nAcc = .ok r) (hmi : m ≤ i) : r.2.2.1 = acc := by
  cases fuel with
  | zero =>
    have e : planStages labs rowRed sizes m 0 i acc nAcc = .ok ([], [], acc, nAcc) := rfl
    rw [e] at h
    cases h
    rfl
  | succ f =>
    simp only [planStages] at h
    rw [if_pos hmi] at h
    cases h
    rfl

/-! ## The stages of `planStageUnits` -/

/-- `placeJobs` with one job: the job goes to one layer from the start on, nothing else changes -/
theorem placeJobs_one (C : Ctx) (start : ℕ) (us : List SUnit) (s s' : BState) (L : ℕ)
    (h : (placeJobs C start [us]).run s = .ok (L, s')) : start ≤ L ∧ s' = addLayer s L us := by
  rw [placeJobs_eq] at h
  by_cases hu : us.length > C.upl
  · have e : (placeJobsFrom C start start [us]).run s = .error "one evaluation needs more units than a layer has" := by
      simp only [placeJobsFrom, hu, if_true]
      rfl
    rw [e] at h
    cases h
  · have e : (placeJobsFrom C start start [us]).run s =
        (placeJobsFrom C (if C.upl - (unitsAt s start).length < us.length then start + 1 else start)
          (max start (if C.upl - (unitsAt s start).length < us.length then start + 1 else start)) []).run
          (addLayer s (if C.upl - (unitsAt s start).length < us.length then start + 1 else start) us) := by
      simp only [placeJobsFrom, hu, if_false]
      rfl
    rw [e] at h
    have e2 : ∀ (L0 last : ℕ) (s0 : BState), (placeJobsFrom C L0 last []).run s0 = .ok (last, s0) := fun _ _ _ => rfl
    rw [e2] at h
    cases h
    have hm : max start (if C.upl - (unitsAt s start).length < us.length then start + 1 else start) =
        (if C.upl - (unitsAt s start).length < us.length then start + 1 else start) := by
      apply max_eq_right
      split <;> omega
    rw [hm]
    exact ⟨by split <;> omega, rfl⟩

/-- the last stage of `planStageUnits`: the writer reads the joint index of the last sum; its labels, through the no-answer
writer, are the final labels of the classes of the joint indices -/
theorem planStageUnits_last (C : Ctx) (pl : PlanB) (cls : List (Lin × ℕ × ℕ)) (m fuel : ℕ) (acc : Lin)
    (nAcc readyAcc i : ℕ) (s0 s1 : BState) (z : Lin) (labels : List (Option String)) (ready : ℕ)
    (h : (planStageUnits C pl cls m (fuel + 1) acc nAcc readyAcc i).run s0 = .ok ((z, labels, ready), s1))
    (hlast : i = m - 1) :
    i < m ∧ nAcc * (cls.getD i default).2.1 ≤ 256 ∧ s1 = s0 ∧
    z = stageZ acc (cls.getD i default).1 (cls.getD i default).2.1 (nAcc * (cls.getD i default).2.1) ∧
    ready = max readyAcc (cls.getD i default).2.2 ∧
    labels.length = nAcc * (cls.getD i default).2.1 ∧
    ∀ (j cl : ℕ) (lab : Option String), j < nAcc * (cls.getD i default).2.1 →
      (pl.stageMaps.getD (i - 1) []).lookup (j : ℤ) = some cl → pl.final.lookup cl = some lab → labels[j]? = some lab := by
  simp only [planStageUnits] at h
  by_cases hmi : m ≤ i
  · rw [if_pos hmi] at h
    cases h
  rw [if_neg hmi] at h
  by_cases hp : nAcc * (cls.getD i default).2.1 > 256
  · rw [if_pos hp] at h
    cases h
  rw [if_neg hp, if_pos hlast] at h
  cases h
  refine ⟨by omega, by omega, rfl, rfl, rfl, ?_, ?_⟩
  · rw [fillR_length, List.length_map, List.length_range]
  · intro j cl lab hj hcl hfin
    apply fillR_some
    rw [List.getElem?_map, List.getElem?_range hj]
    simp only [Option.map, hcl, hfin]
    try rfl

/-- `storedB` records the column's largest value and keeps the record of every other column -/
theorem storedB_codeMax (col : ℕ) (lo hi : ℤ) (s s' : BState) (L : Lin) (h : (storedB col lo hi).run s = .ok (L, s')) :
    (col, max lo.natAbs hi.natAbs) ∈ s'.codeMax ∧ ∀ e ∈ s.codeMax, e.1 ≠ col → e ∈ s'.codeMax := by
  unfold storedB setMax at h
  cases h
  dsimp only
  constructor
  · split
    · rename_i hany
      obtain ⟨e, he, hec⟩ := List.any_eq_true.mp hany
      exact List.mem_map.mpr ⟨e, he, by simp [hec]⟩
    · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · intro e he hne
    split
    · exact List.mem_map.mpr ⟨e, he, by simp [hne]⟩
    · exact List.mem_append_left _ he

/-- every class of a class map is below the number of classes -/
theorem classMap_entry_lt (rows : List (ℤ × List ℤ × Option String)) (p : ℤ × ℕ) (hp : p ∈ (classMap rows).1) :
    p.2 < (classMap rows).2 := by
  have hm := hp
  unfold classMap at hm ⊢
  dsimp only at hm ⊢
  obtain ⟨e, he, hec⟩ := List.mem_map.mp hm
  rw [← hec]
  apply idxOf_lt
  apply mem_distinctFirst
  exact (List.of_mem_zip he).2

/-- the values of the table of a class map whose classes are below B (B > 0) lie in [0, B) -/
theorem fillTable_bound (cmap : List (ℤ × ℕ)) (B : ℕ) (hB : 0 < B) (hc : ∀ p ∈ cmap, p.2 < B) (vs : List ℤ) :
    ∀ t ∈ fillTable cmap vs, 0 ≤ t ∧ t < B := by
  have hlk : ∀ (v : ℤ) (d : ℕ), d < B → (cmap.lookup v).getD d < B := by
    intro v d hd
    cases hl : cmap.lookup v with
    | none => simpa using hd
    | some c => simpa using hc (v, c) (lookup_mem_int cmap v c hl)
  have key : ∀ (vs : List ℤ) (acc : List ℤ × ℕ), (∀ t ∈ acc.1, 0 ≤ t ∧ t < B) → acc.2 < B →
      ∀ t ∈ (vs.foldl (fillTStep cmap) acc).1, 0 ≤ t ∧ t < B := by
    intro vs
    induction vs with
    | nil => intro acc h1 _; exact h1
    | cons v rest ih =>
      intro acc h1 h2
      rw [List.foldl_cons]
      apply ih
      · intro t ht
        have ht' : t ∈ acc.1 ++ [(((cmap.lookup v).getD acc.2 : ℕ) : ℤ)] := ht
        rcases List.mem_append.mp ht' with ht'' | ht''
        · exact h1 t ht''
        · rw [List.mem_singleton] at ht''
          subst ht''
          exact ⟨by positivity, by exact_mod_cast hlk v acc.2 h2⟩
      · exact hlk v acc.2 h2
  rw [fillTable_eq]
  exact key vs ([], 0) (by simp) hB

/-- an intermediate stage of `planStageUnits`: a fresh column of the pool, the evaluation of the stage's table at its joint index
into it, in one layer from the readiness of both codes on, the column's largest value recorded; then the stages from i + 1 on with
the stored column -/
theorem planStageUnits_mid (C : Ctx) (pl : PlanB) (cls : List (Lin × ℕ × ℕ)) (m fuel : ℕ) (acc : Lin)
    (nAcc readyAcc i : ℕ) (s0 s1 : BState) (res : Lin × List (Option String) × ℕ)
    (h : (planStageUnits C pl cls m (fuel + 1) acc nAcc readyAcc i).run s0 = .ok (res, s1)) (hlast : ¬ i = m - 1) :
    i < m ∧ nAcc * (cls.getD i default).2.1 ≤ 256 ∧
    ∃ (col : ℕ) (us : List SUnit) (layer : ℕ) (sD : BState), col ∈ C.pool ∧ col ∉ s0.used ∧
      evaluate C (stageZ acc (cls.getD i default).1 (cls.getD i default).2.1 (nAcc * (cls.getD i default).2.1))
        (stageTable (pl.stageMaps.getD (i - 1) []) (nAcc * (cls.getD i default).2.1)) col CODE_EXP = .ok us ∧
      max readyAcc (cls.getD i default).2.2 ≤ layer ∧
      (∀ L, unitsAt sD L = unitsAt s0 L ++ (if L = layer then us else [])) ∧
      sD.used = s0.used ++ [col] ∧
      (col, max (0 : ℤ).natAbs ((((pl.stages.getD (i - 1) default).2.2 : ℤ) - 1)).natAbs) ∈ sD.codeMax ∧
      (∀ e ∈ s0.codeMax, e.1 ≠ col → e ∈ sD.codeMax) ∧
      (planStageUnits C pl cls m fuel
        (Lin.stored col CODE_EXP 0 (((pl.stages.getD (i - 1) default).2.2 : ℤ) - 1))
        (pl.stages.getD (i - 1) default).2.2 (layer + 1) (i + 1)).run sD = .ok (res, s1) := by
  simp only [planStageUnits] at h
  by_cases hmi : m ≤ i
  · rw [if_pos hmi] at h
    cases h
  rw [if_neg hmi] at h
  by_cases hp : nAcc * (cls.getD i default).2.1 > 256
  · rw [if_pos hp] at h
    cases h
  rw [if_neg hp, if_neg hlast] at h
  obtain ⟨cols, sA, h1, h2⟩ := bind_run_ok _ _ _ _ _ h
  obtain ⟨col, rfl, hpool, hfresh, hsA⟩ := take1_run_ok C s0 sA cols h1
  obtain ⟨us, sB, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
  obtain ⟨hus, rfl⟩ := liftE_run_ok _ _ _ _ h3
  obtain ⟨layer, sC, h5, h6⟩ := bind_run_ok _ _ _ _ _ h4
  obtain ⟨st, sD, h7, h8⟩ := bind_run_ok _ _ _ _ _ h6
  obtain ⟨hcm1, hcm2⟩ := storedB_codeMax _ _ _ _ _ _ h7
  obtain ⟨hst, hsDu, hsDl⟩ := storedB_run_ok _ _ _ _ _ _ h7
  obtain ⟨hlay, hsC⟩ := placeJobs_one C _ us _ sC layer h5
  subst hst
  have hcC : sC.codeMax = s0.codeMax := by rw [hsC, addLayer_codeMax, hsA]
  refine ⟨by omega, by omega, col, us, layer, sD, hpool, hfresh, hus, hlay, ?_, ?_, hcm1,
    fun e he hne => hcm2 e (by rw [hcC]; exact he) hne, h8⟩
  · intro L
    rw [unitsAt_of_layers sC sD hsDl L, hsC, unitsAt_addLayer, unitsAt_of_layers s0 sB (by rw [hsA]) L]
    by_cases hL : L = layer <;> simp [hL]
  · rw [hsDu, hsC, addLayer_used, hsA]

/-! ## (ii) The induction over the stages -/

/-- **(ii) the stages of `planStageUnits` and of `planStages`, together.**  From stage i on (1 <= i), with the code acc of the
combination of the sums before i (nAcc classes, ready from layer readyAcc) and the plan's classes accP of that combination over
the reachable tuples: the stages place the jobs Js (each with the value it writes at the reachable tuple k, the form it evaluates
and the constant table), each into its own fresh column of the pool, in layers from readyAcc on and below the writer's layer
`ready`, with the columns' largest values recorded.  For every list J of the program's jobs that contains them, with distinct
columns and values σ: if acc has the value accP[k] < nAcc from readyAcc on and the code of every sum j >= i the class rr[j] of the
tuple from its layer on, then every job of Js writes its value (in [0, 256)) at every assignment that agrees with σ below its
layer, its table and its form are within the bounds of the bf16 bridge, and at every assignment that agrees with σ below `ready`
the writer's joint index lies in the range of its labels, and its label is the label lab of the tuple. -/
theorem stages_sem (C : Ctx) (hE : EvalSumProp C) (pl : PlanB) (cls : List (Lin × ℕ × ℕ)) (m : ℕ)
    (labs : List (Option String)) (rowRed : List (List ℕ)) (sizes : List ℕ)
    (hsizes : ∀ j, j < m → (cls.getD j default).2.1 = sizes.getD j 0)
    (hpoolOK : ∀ c ∈ C.pool, TermOK C (c, 1, CODE_EXP))
    (k : ℕ) (rr : List ℕ) (hrr : rowRed[k]? = some rr) (lab : Option String) (hlab : labs[k]? = some lab) :
    ∀ (fuel i : ℕ) (acc : Lin) (nAcc readyAcc : ℕ) (accP : List ℕ) (s0 s1 : BState) (z : Lin)
      (labels : List (Option String)) (ready : ℕ) (r : List (List (ℤ × ℕ)) × List (ℕ × ℕ × ℕ) × List ℕ × ℕ),
      (planStageUnits C pl cls m fuel acc nAcc readyAcc i).run s0 = .ok ((z, labels, ready), s1) →
      planStages labs rowRed sizes m fuel i accP nAcc = .ok r →
      pl.stageMaps.drop (i - 1) = r.1 → pl.stages.drop (i - 1) = r.2.1 →
      (∀ e ∈ r.2.2.1.zip labs, pl.final.lookup e.1 = some e.2) →
      1 ≤ i → accP.length = rowRed.length →
      ∃ Js : List (Job × ℤ × Lin × List ℤ),
        (∀ L, unitsAt s1 L = unitsAt s0 L ++ ((Js.map (·.1)).filter (fun j => decide (j.L = L))).flatMap (·.us)) ∧
        s1.used = s0.used ++ Js.map (·.1.col) ∧
        (Js.map (·.1.col)).Nodup ∧ (∀ x ∈ Js, x.1.col ∈ C.pool ∧ x.1.col ∉ s0.used) ∧
        (∀ x ∈ Js, ∀ u ∈ x.1.us, ∀ ch, ch ≠ x.1.col → u.down.lookup ch = none) ∧
        (∀ x ∈ Js, readyAcc ≤ x.1.L ∧ x.1.L < ready) ∧ readyAcc ≤ ready ∧ nAcc * (cls.getD i default).2.1 ≤ 256 ∧
        (∀ x ∈ Js, evaluate C x.2.2.1 (x.2.2.2.map Lin.ofConst) x.1.col CODE_EXP = .ok x.1.us) ∧
        (∀ e ∈ s0.codeMax, (∀ x ∈ Js, e.1 ≠ x.1.col) → e ∈ s1.codeMax) ∧
        (∀ j, i ≤ j → j < m → (cls.getD j default).2.2 ≤ ready) ∧
        labels.length ≤ 256 ∧
        ∀ (J : List Job) (σ : ℕ → ℤ), (∀ x ∈ Js, x.1 ∈ J ∧ σ x.1.col = x.2.1) → (J.map (·.col)).Nodup →
          (∀ j ∈ J, j.col ≠ C.nameCol ∧ j.col ≠ C.constCol) → σ C.nameCol = 1 → σ C.constCol = 1 →
          ∀ a, accP[k]? = some a → a < nAcc → CodeAt C J σ acc readyAcc (a : ℤ) →
          (∀ j, i ≤ j → j < m → CodeAt C J σ (cls.getD j default).1 (cls.getD j default).2.2 ((rr.getD j 0 : ℕ) : ℤ) ∧
            rr.getD j 0 < sizes.getD j 0) →
          (∀ x ∈ Js, ∀ v, AgreeBefore J σ x.1.L v →
            (x.1.us.map fun u => SUnit.contrib C.sig C.anchor u v x.1.col).sum = (σ x.1.col : ℚ) * pow2 CODE_EXP) ∧
          (∀ x ∈ Js, 0 ≤ x.2.1 ∧ x.2.1 < 256) ∧
          (∀ x ∈ Js, FormOK C x.2.2.1 ∧ (∀ t ∈ x.2.2.2, 0 ≤ t ∧ t < 256) ∧
            ∀ v, AgreeBefore J σ x.1.L v →
              0 ≤ x.2.2.1.eval v ∧ x.2.2.1.eval v ≤ x.2.2.1.hi.getD ((x.2.2.2.length : ℤ) - 1)) ∧
          (∀ x ∈ Js, ∃ e ∈ s1.codeMax, e.1 = x.1.col ∧ x.2.1 ≤ (e.2 : ℤ)) ∧
          (∀ j, i ≤ j → j < m → (cls.getD j default).2.1 ≤ 256) ∧
          z.WF ∧
          (∀ e ∈ z.terms, TermOK C e) ∧
          ∀ v, AgreeBefore J σ ready v →
            0 ≤ z.eval v ∧ z.eval v < labels.length ∧ z.eval v ≤ z.hi.getD ((labels.length : ℤ) - 1) ∧
            labels.getD (z.eval v).toNat none = lab := by
  intro fuel
  induction fuel with
  | zero =>
    intro i acc nAcc readyAcc accP s0 s1 z labels ready r h
    have e : (planStageUnits C pl cls m 0 acc nAcc readyAcc i).run s0 = .error "sums: no stage" := rfl
    rw [e] at h
    cases h
  | succ fuel ih =>
    intro i acc nAcc readyAcc accP s0 s1 z labels ready r h hplan hmaps hstages hkept hi1 haccLen
    by_cases hlast : i = m - 1
    · ---------------------------------------------------------------- the last stage
      obtain ⟨him, hp, rfl, rfl, rfl, hlen, hlabels⟩ :=
        planStageUnits_last C pl cls m fuel acc nAcc readyAcc i s0 s1 z labels ready h hlast
      obtain ⟨_, r', hr', rfl⟩ := planStages_step labs rowRed sizes m fuel i accP nAcc r hplan (by omega)
      have hfinal : r'.2.2.1 = stgAcc labs rowRed accP (sizes.getD i 0) i :=
        planStages_done labs rowRed sizes m fuel (i + 1) _ _ r' hr' (by omega)
      have hsm := (drop_eq_cons_stg pl.stageMaps (i - 1) _ _ [] hmaps).1
      refine ⟨[], fun L => by simp, by simp, by simp, by simp, by simp, by simp, le_max_left _ _, hp, by simp,
        fun e he _ => he, fun j hj1 hj2 => ?_, by rw [hlen]; exact hp, ?_⟩
      · have hji : j = i := by omega
        rw [hji]
        exact le_max_right _ _
      intro J σ _ _ _ _ _ a ha haN hacc hcls
      have hb := hcls i (le_refl i) him
      have hn := hsizes i him
      have hnI : (cls.getD i default).2.1 ≤ 256 := by
        have h1 : 1 * (cls.getD i default).2.1 ≤ nAcc * (cls.getD i default).2.1 :=
          Nat.mul_le_mul (by omega) (le_refl _)
        omega
      refine ⟨by simp, by simp, by simp, by simp, fun j hj1 hj2 => by rw [show j = i by omega]; exact hnI,
        wf_plusR _ _ _ _ (Lin.wf_scaled acc hacc.2.1 _), stageZ_terms C acc _ _ _ hacc.1 hb.1.1, ?_⟩
      intro v hv
      have hva : acc.eval v = (a : ℤ) := hacc.2.2 v (hv.mono (le_max_left _ _))
      have hvb : (cls.getD i default).1.eval v = ((rr.getD i 0 : ℕ) : ℤ) := hb.1.2.2 v (hv.mono (le_max_right _ _))
      obtain ⟨cl, hcl, _, hacc'⟩ := stg_index labs rowRed accP (sizes.getD i 0) i k a rr lab ha hrr hlab
      have hcb : rr.getD i 0 < (cls.getD i default).2.1 := by rw [hn]; exact hb.2
      have hj0 := stg_lt a (rr.getD i 0) nAcc (cls.getD i default).2.1 haN hcb
      have hzev : (stageZ acc (cls.getD i default).1 (cls.getD i default).2.1 (nAcc * (cls.getD i default).2.1)).eval v =
          ((a * (cls.getD i default).2.1 + rr.getD i 0 : ℕ) : ℤ) := by
        rw [stageZ_eval _ _ _ _ hacc.2.1, hva, hvb]
        push_cast
        ring
      have hmem : (cl, lab) ∈ r'.2.2.1.zip labs := by
        rw [hfinal]
        exact mem_of_getElem?_stg _ k _ (zip_getElem?_stg _ _ k _ _ hacc' hlab)
      have hfin : pl.final.lookup cl = some lab := hkept (cl, lab) hmem
      have hcl' : (pl.stageMaps.getD (i - 1) []).lookup ((a * (cls.getD i default).2.1 + rr.getD i 0 : ℕ) : ℤ) =
          some cl := by
        rw [hsm, hn]
        exact hcl
      have hlab' := hlabels _ cl lab hj0 hcl' hfin
      refine ⟨by rw [hzev]; positivity, by rw [hzev, hlen]; exact_mod_cast hj0, ?_, ?_⟩
      · apply stageZ_le_hi
        rw [hzev]
        exact Int.le_sub_one_of_lt (by exact_mod_cast hj0)
      · rw [hzev, toNat_cast_stg]
        exact getD_of_getElem?_stg labels _ none lab hlab'
    · ---------------------------------------------------------------- an intermediate stage
      obtain ⟨him, hp, col, us, layer, sD, hpool, hfresh, hus, hlay, hunits, hused, hcm1, hcm2, hrec⟩ :=
        planStageUnits_mid C pl cls m fuel acc nAcc readyAcc i s0 s1 (z, labels, ready) h hlast
      obtain ⟨_, r', hr', rfl⟩ := planStages_step labs rowRed sizes m fuel i accP nAcc r hplan (by omega)
      obtain ⟨hsm, hsm'⟩ := drop_eq_cons_stg pl.stageMaps (i - 1) _ _ [] hmaps
      obtain ⟨hst, hst'⟩ := drop_eq_cons_stg pl.stages (i - 1) _ _ default hstages
      have hi' : i - 1 + 1 = i := by omega
      rw [hi'] at hsm' hst'
      have hnA : (pl.stages.getD (i - 1) default).2.2 =
          (stgCM labs rowRed (stgComb accP rowRed (sizes.getD i 0) i) i).2 := by
        rw [hst]
      rw [hnA] at hrec hcm1
      have hlenA : (stgAcc labs rowRed accP (sizes.getD i 0) i).length = rowRed.length := by
        simp [stgAcc, stgComb, haccLen]
      obtain ⟨Js', hL', hU', hN', hF', hD', hB', hR', hP', hE', hM', hRd', hLb', hS'⟩ :=
        ih (i + 1) _ _ (layer + 1) (stgAcc labs rowRed accP (sizes.getD i 0) i) sD s1 z labels ready r' hrec hr'
          (by rw [Nat.add_sub_cancel]; exact hsm') (by rw [Nat.add_sub_cancel]; exact hst') hkept (by omega) hlenA
      have hlay' : readyAcc ≤ layer := le_trans (le_max_left _ _) hlay
      -- the columns of the later stages are not this stage's
      have hcolJs' : ∀ x ∈ Js', x.1.col ≠ col := by
        intro x hx hxc
        apply (hF' x hx).2
        rw [hxc, hused]
        simp
      refine ⟨(⟨layer, col, us⟩, ((((stgAcc labs rowRed accP (sizes.getD i 0) i)[k]?).getD 0 : ℕ) : ℤ),
          stageZ acc (cls.getD i default).1 (cls.getD i default).2.1 (nAcc * (cls.getD i default).2.1),
          fillTable (pl.stageMaps.getD (i - 1) []) ((List.range (nAcc * (cls.getD i default).2.1)).map fun (j : ℕ) => (j : ℤ)))
          :: Js', ?_, ?_, ?_, ?_, ?_, ?_, by omega, hp, ?_, ?_, ?_, hLb', ?_⟩
      · -- the layers
        intro L
        rw [hL' L, hunits L]
        by_cases hLl : L = layer
        · subst hLl
          simp
        · have hlL : ¬ layer = L := fun h => hLl h.symm
          simp [hLl, hlL]
      · -- the columns taken
        rw [hU', hused]
        simp
      · -- distinct columns
        rw [List.map_cons]
        refine List.nodup_cons.mpr ⟨?_, hN'⟩
        intro hc
        obtain ⟨x, hx, hxc⟩ := List.mem_map.mp hc
        exact hcolJs' x hx hxc
      · -- fresh columns of the pool
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hpool, hfresh⟩
        · refine ⟨(hF' x hx).1, fun hc => (hF' x hx).2 ?_⟩
          rw [hused]
          exact List.mem_append_left _ hc
      · -- every unit writes only its column
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact evaluate_down' C _ _ col CODE_EXP us hus
        · exact hD' x hx
      · -- the layers of the jobs
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hlay', by show layer < _; omega⟩
        · have h2 := hB' x hx
          exact ⟨by omega, h2.2⟩
      · -- the evaluations
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hus
        · exact hE' x hx
      · -- the recorded largest values of the other columns are kept
        intro e he hne
        apply hM' e _ (fun x hx => hne x (List.mem_cons.mpr (Or.inr hx)))
        exact hcm2 e he (hne _ (List.mem_cons.mpr (Or.inl rfl)))
      · -- the class codes are ready before the writer
        intro j hj1 hj2
        by_cases hji : j = i
        · rw [hji]
          have := le_trans (le_max_right readyAcc (cls.getD i default).2.2) hlay
          omega
        · exact hRd' j (by omega) hj2
      · -- the values
        intro J σ hJs hJnd hJnc hσn hσc a ha haN hacc hcls
        have hb := hcls i (le_refl i) him
        have hn := hsizes i him
        obtain ⟨cl, hcl, hclt, hacc'⟩ := stg_index labs rowRed accP (sizes.getD i 0) i k a rr lab ha hrr hlab
        have hclK : ((stgAcc labs rowRed accP (sizes.getD i 0) i)[k]?).getD 0 = cl := by
          simp only [hacc', Option.getD_some]
        obtain ⟨hjJ, hσcol⟩ := hJs _ (List.mem_cons.mpr (Or.inl rfl))
        have hσcol' : σ col = (cl : ℤ) := by
          rw [← hclK]
          exact hσcol
        have hnc : ∀ L v, AgreeBefore J σ L v → v C.nameCol = 1 ∧ v C.constCol = 1 := by
          intro L v hv
          refine ⟨?_, ?_⟩
          · rw [hv C.nameCol (fun j hj hjc => absurd hjc (hJnc j hj).1)]
            exact hσn
          · rw [hv C.constCol (fun j hj hjc => absurd hjc (hJnc j hj).2)]
            exact hσc
        have hcb : rr.getD i 0 < (cls.getD i default).2.1 := by rw [hn]; exact hb.2
        have hcl' : (pl.stageMaps.getD (i - 1) []).lookup ((a * (cls.getD i default).2.1 + rr.getD i 0 : ℕ) : ℤ) =
            some cl := by
          rw [hsm, hn]
          exact hcl
        -- the code of the combination and of sum i at an assignment that agrees with σ below the stage's layer
        have hvals : ∀ v, AgreeBefore J σ layer v → acc.eval v = (a : ℤ) ∧
            (cls.getD i default).1.eval v = ((rr.getD i 0 : ℕ) : ℤ) := fun v hv =>
          ⟨hacc.2.2 v (hv.mono hlay'), hb.1.2.2 v (hv.mono (le_trans (le_max_right _ _) hlay))⟩
        -- the job of this stage writes cl
        have hjob : ∀ v, AgreeBefore J σ layer v →
            (us.map fun u => SUnit.contrib C.sig C.anchor u v col).sum = (σ col : ℚ) * pow2 CODE_EXP := by
          intro v hv
          rw [hσcol']
          exact stageJob_contrib C hE acc (cls.getD i default).1 nAcc (cls.getD i default).2.1 _ col us hus hacc.1
            hacc.2.1 hb.1.1 v (hnc _ v hv).1 (hnc _ v hv).2 a (rr.getD i 0) (hvals v hv).1 (hvals v hv).2 haN hcb cl hcl'
        -- the stored column is the code of the combination after the stage, ready from the next layer
        have hstc : CodeAt C J σ
            (Lin.stored col CODE_EXP 0 (((stgCM labs rowRed (stgComb accP rowRed (sizes.getD i 0) i) i).2 : ℤ) - 1))
            (layer + 1) (cl : ℤ) := by
          refine ⟨?_, Lin.wf_stored _ _ _ _, ?_⟩
          · intro e he
            rw [terms_stored, List.mem_singleton] at he
            subst he
            exact hpoolOK col hpool
          · intro v hv
            rw [Lin.eval_stored, ← hσcol']
            apply hv col
            intro j hj hjc
            have hjeq : j = (⟨layer, col, us⟩ : Job) := (List.inj_on_of_nodup_map hJnd) hj hjJ hjc
            rw [hjeq]
            exact Nat.lt_succ_self layer
        obtain ⟨hjobs', hbnd', hform', hcmx', hn256', hzwf, hzt, hw⟩ :=
          hS' J σ (fun x hx => hJs x (List.mem_cons.mpr (Or.inr hx))) hJnd hJnc hσn hσc cl hacc' hclt hstc
            (fun j hj1 hj2 => hcls j (by omega) hj2)
        -- the class after the stage is below 256: the next stage joins it with at least one class
        have hn1 : 1 ≤ (cls.getD (i + 1) default).2.1 := by
          have h1 := (hcls (i + 1) (by omega) (by omega)).2
          rw [← hsizes (i + 1) (by omega)] at h1
          omega
        have hcm256 : (stgCM labs rowRed (stgComb accP rowRed (sizes.getD i 0) i) i).2 ≤ 256 := by
          have h2 : (stgCM labs rowRed (stgComb accP rowRed (sizes.getD i 0) i) i).2 * 1 ≤
              (stgCM labs rowRed (stgComb accP rowRed (sizes.getD i 0) i) i).2 * (cls.getD (i + 1) default).2.1 :=
            Nat.mul_le_mul (le_refl _) hn1
          rw [Nat.mul_one] at h2
          omega
        have hcl256 : cl < 256 := by omega
        have hnI : (cls.getD i default).2.1 ≤ 256 := by
          have h1 : 1 * (cls.getD i default).2.1 ≤ nAcc * (cls.getD i default).2.1 :=
            Nat.mul_le_mul (by omega) (le_refl _)
          omega
        have hprod : nAcc * (cls.getD i default).2.1 ≤ 256 := hp
        refine ⟨?_, ?_, ?_, ?_, ?_, hzwf, hzt, hw⟩
        · intro x hx v hv
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hjob v hv
          · exact hjobs' x hx v hv
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · show 0 ≤ ((((stgAcc labs rowRed accP (sizes.getD i 0) i)[k]?).getD 0 : ℕ) : ℤ) ∧
              ((((stgAcc labs rowRed accP (sizes.getD i 0) i)[k]?).getD 0 : ℕ) : ℤ) < 256
            rw [hclK]
            exact ⟨by positivity, by exact_mod_cast hcl256⟩
          · exact hbnd' x hx
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨⟨fun e he => ?_, wf_plusR _ _ _ _ (Lin.wf_scaled acc hacc.2.1 _)⟩, ?_, ?_⟩
            · obtain ⟨a1, a2, -, -⟩ := stageZ_terms C acc _ _ _ hacc.1 hb.1.1 e he
              exact ⟨a1, a2⟩
            · -- the table's values are classes after the stage
              intro t ht
              have hpos : 0 < (stgCM labs rowRed (stgComb accP rowRed (sizes.getD i 0) i) i).2 := by omega
              have hB := fillTable_bound (pl.stageMaps.getD (i - 1) []) _ hpos (by
                intro p hp'
                rw [hsm] at hp'
                exact classMap_entry_lt _ p hp') _ t ht
              exact ⟨hB.1, by omega⟩
            · intro v hv
              obtain ⟨hva, hvb⟩ := hvals v hv
              have hj0 := stg_lt a (rr.getD i 0) nAcc (cls.getD i default).2.1 haN hcb
              have hzev : (stageZ acc (cls.getD i default).1 (cls.getD i default).2.1
                  (nAcc * (cls.getD i default).2.1)).eval v = ((a * (cls.getD i default).2.1 + rr.getD i 0 : ℕ) : ℤ) := by
                rw [stageZ_eval _ _ _ _ hacc.2.1, hva, hvb]
                push_cast
                ring
              have htl : ((fillTable (pl.stageMaps.getD (i - 1) [])
                  ((List.range (nAcc * (cls.getD i default).2.1)).map fun (j : ℕ) => (j : ℤ))).length : ℤ) =
                  ((nAcc * (cls.getD i default).2.1 : ℕ) : ℤ) := by
                rw [fillTable_length, List.length_map, List.length_range]
              refine ⟨by rw [hzev]; positivity, ?_⟩
              rw [htl]
              apply stageZ_le_hi
              rw [hzev]
              exact Int.le_sub_one_of_lt (by exact_mod_cast hj0)
          · exact hform' x hx
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨_, hM' _ hcm1 (fun y hy hyc => hcolJs' y hy hyc.symm), rfl, ?_⟩
            show ((((stgAcc labs rowRed accP (sizes.getD i 0) i)[k]?).getD 0 : ℕ) : ℤ) ≤ _
            rw [hclK]
            have hnn : (0 : ℤ) ≤ ((stgCM labs rowRed (stgComb accP rowRed (sizes.getD i 0) i) i).2 : ℤ) - 1 := by omega
            have habs := Int.natAbs_of_nonneg hnn
            have hle : ((stgCM labs rowRed (stgComb accP rowRed (sizes.getD i 0) i) i).2 : ℤ) - 1 ≤
                ((max (0 : ℤ).natAbs ((((stgCM labs rowRed (stgComb accP rowRed (sizes.getD i 0) i) i).2 : ℤ) - 1)).natAbs
                  : ℕ) : ℤ) := by
              rw [← habs]
              exact_mod_cast le_max_right _ _
            omega
          · exact hcmx' x hx
        · intro j hj1 hj2
          by_cases hji : j = i
          · rw [hji]
            exact hnI
          · exact hn256' j (by omega) hj2

end VC.TB
