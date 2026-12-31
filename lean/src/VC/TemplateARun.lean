/-
VC.TemplateARun: lemma M5 of the plan, Template A is right.  The stages that the compiler makes for a program of Template A (before
the writer), run in whole numbers (VC.IntSem, `runStages`) from the reading's codes at a mark where the program is called, leave the
end state of the automaton (`ProgA.run`) in the column of the final state (`automaton_right`).
The proof follows the compiler.  The place forms (`placeForms`) take the values of the transition at the class of their place
(B1, VC.TemplateBLin).  Every evaluation adds its value (M3a, VC.EvalSum).  One level of the tree of compositions (`pairLevel`)
turns a list of objects (a state, then maps of states) into the list of their pairwise composites (`pairLevel_spec`), and its jobs,
placed by `placeJobs`, write exactly those values (`level_sem`, VC.TemplateBRun).  Over the levels (`levelsRec`) the composite of all
objects stays the same (`levelsRec_spec`), and the last object is the end state.
-/
import VC.EvalSum
import VC.TemplateBRun
import VC.TemplateBLin
import VC.Statement

namespace VC

open VC.TB

/-! ## Small facts about lists -/

theorem idxOf_getD_nodup : ∀ (l : List ℕ) (i : ℕ), l.Nodup → i < l.length → l.idxOf (l.getD i 0) = i
  | [], i, _, h => by simp at h
  | a :: t, 0, _, _ => by simp
  | a :: t, i + 1, hnd, h => by
    rw [List.nodup_cons] at hnd
    have hi : i < t.length := by simpa using h
    have hmem : t.getD i 0 ∈ t := by
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    have hne : (a == t.getD i 0) = false := by
      rw [beq_eq_false_iff_ne]
      intro h'
      exact hnd.1 (h' ▸ hmem)
    rw [List.getD_cons_succ, List.idxOf_cons, hne]
    simp only [Bool.false_eq_true, ite_false]
    rw [idxOf_getD_nodup t i hnd.2 hi]

theorem forall2_eq_map {α β : Type} (g : α → β) : ∀ {xs : List α} {ys : List β},
    List.Forall₂ (fun x y => y = g x) xs ys → ys = xs.map g
  | _, _, .nil => rfl
  | _, _, @List.Forall₂.cons _ _ _ x y xs ys h t => by rw [List.map_cons, h, forall2_eq_map g t]

theorem forall2_mem_right {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β},
    List.Forall₂ R xs ys → ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | _, _, .nil, y, hy => by simp at hy
  | _, _, @List.Forall₂.cons _ _ _ x y' xs ys h t, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, by simp, h⟩
    · obtain ⟨x', hx', h'⟩ := forall2_mem_right t y hy
      exact ⟨x', by simp [hx'], h'⟩

theorem forall2_length {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β},
    List.Forall₂ R xs ys → xs.length = ys.length
  | _, _, .nil => rfl
  | _, _, @List.Forall₂.cons _ _ _ _ _ _ _ _ t => by simp [forall2_length t]

theorem forall2_getD {α β : Type} {R : α → β → Prop} (a0 : α) (b0 : β) : ∀ {xs : List α} {ys : List β},
    List.Forall₂ R xs ys → ∀ i, i < xs.length → R (xs.getD i a0) (ys.getD i b0)
  | _, _, .nil, i, h => by simp at h
  | _, _, @List.Forall₂.cons _ _ _ x y xs ys hxy t, i, h => by
    cases i with
    | zero => simpa using hxy
    | succ i =>
      simp only [List.getD_cons_succ]
      exact forall2_getD a0 b0 t i (by simpa using h)

theorem forall2_zip_mem {α β γ : Type} {R : α → β → Prop} (f : α → γ) : ∀ {xs : List α} {ys : List β},
    List.Forall₂ R xs ys → ∀ p ∈ (xs.map f).zip ys, ∃ x ∈ xs, p.1 = f x ∧ R x p.2
  | _, _, .nil, p, hp => by simp at hp
  | _, _, @List.Forall₂.cons _ _ _ x y xs ys h t, p, hp => by
    rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨x, by simp, rfl, h⟩
    · obtain ⟨x', hx', h1, h2⟩ := forall2_zip_mem f t p hp
      exact ⟨x', by simp [hx'], h1, h2⟩

theorem mem_zip_fst {α β : Type} {l1 : List α} {l2 : List β} : ∀ {p : α × β}, p ∈ l1.zip l2 → p.1 ∈ l1
  | (_, _), h => (List.of_mem_zip h).1

theorem getD_range (n i : ℕ) (h : i < n) : (List.range n).getD i 0 = i := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

theorem getD_range_map {β : Type} (n : ℕ) (g : ℕ → β) (d : β) (i : ℕ) (h : i < n) :
    ((List.range n).map g).getD i d = g i := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

theorem range_map_getD (l : List ℕ) : (List.range l.length).map (fun i => l.getD i 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ h2

theorem lookup_mem {β : Type} : ∀ (l : List (String × β)) (k : String) (b : β), l.lookup k = some b → (k, b) ∈ l
  | [], k, b, h => by simp [List.lookup] at h
  | (k', b') :: l, k, b, h => by
    unfold List.lookup at h
    split at h
    · rename_i hk
      cases h
      have hkk : k = k' := by simpa using hk
      subst hkk
      simp
    · exact List.mem_cons_of_mem _ (lookup_mem l k b h)

/-! ## Steps of the builder monad -/

theorem pure_run {α : Type} (a : α) (s : BState) : (pure a : BM α).run s = .ok (a, s) := rfl

theorem throw_run {α : Type} (e : String) (s : BState) : (throw e : BM α).run s = .error e := rfl

/-- a list of steps, each of which keeps a relation Q of the states and relates its input and its output by R -/
theorem mapM_run_spec {α β : Type} (f : α → BM β) (R : α → β → Prop) (Q : BState → BState → Prop)
    (hrefl : ∀ s, Q s s) (htrans : ∀ s1 s2 s3, Q s1 s2 → Q s2 s3 → Q s1 s3)
    (hf : ∀ x s s' y, (f x).run s = .ok (y, s') → Q s s' ∧ R x y) :
    ∀ (xs : List α) (s s' : BState) (ys : List β), (xs.mapM f).run s = .ok (ys, s') → Q s s' ∧ List.Forall₂ R xs ys
  | [], s, s', ys, h => by
    rw [List.mapM_nil, pure_run] at h
    cases h
    exact ⟨hrefl s, List.Forall₂.nil⟩
  | x :: xs, s, s', ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, s1, h1, h2⟩ := bind_run_ok _ _ _ _ _ h
    obtain ⟨ys', s2, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
    rw [pure_run] at h4
    cases h4
    obtain ⟨q1, r1⟩ := hf x s s1 y h1
    obtain ⟨q2, r2⟩ := mapM_run_spec f R Q hrefl htrans hf xs s1 s' ys' h3
    exact ⟨htrans _ _ _ q1 q2, List.Forall₂.cons r1 r2⟩

theorem unitsAt_congr (s s' : BState) (h : s'.layers = s.layers) (L : ℕ) : unitsAt s' L = unitsAt s L := by
  unfold unitsAt
  rw [h]

/-- runStages reads only the layers it runs -/
theorem runStages_congr (sig anchor : ℕ) (s s' : BState) (first : ℕ) (val : ℕ → ℤ) : ∀ n,
    (∀ L, first ≤ L → L < first + n → unitsAt s' L = unitsAt s L) →
    runStages sig anchor s' first val n = runStages sig anchor s first val n
  | 0, _ => rfl
  | n + 1, h => by
    funext c
    have e1 : runStages sig anchor s' first val (n + 1) c =
        (stageVal sig anchor (unitsAt s' (first + n)) (runStages sig anchor s' first val n) c).floor := rfl
    have e2 : runStages sig anchor s first val (n + 1) c =
        (stageVal sig anchor (unitsAt s (first + n)) (runStages sig anchor s first val n) c).floor := rfl
    rw [e1, e2, h (first + n) (by omega) (by omega),
      runStages_congr sig anchor s s' first val n (fun L h1 h2 => h L h1 (by omega))]

/-- what placeJobs leaves: its layers lie between the start and the last layer, nothing else changes -/
theorem placeJobs_facts (C : Ctx) (start : ℕ) (jobs : List (List SUnit)) (s s' : BState) (last : ℕ)
    (h : (placeJobs C start jobs).run s = .ok (last, s')) :
    start ≤ last ∧ (∀ L, L < start → unitsAt s' L = unitsAt s L) ∧ (∀ L, last < L → unitsAt s' L = unitsAt s L) ∧
      s'.used = s.used := by
  rw [placeJobs_eq] at h
  obtain ⟨Ls, _, hrange, hlast, hunits, hused, _⟩ := placeJobsFrom_spec C jobs start start s s' last h
  have hnone : ∀ L, (∀ L'' ∈ Ls, L'' ≠ L) → unitsAt s' L = unitsAt s L := by
    intro L hL
    rw [hunits L]
    have hf : (Ls.zip jobs).filter (fun e => decide (e.1 = L)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      obtain ⟨L', us⟩ := e
      have hL' := hL L' (List.of_mem_zip he).1
      simpa using hL'
    rw [hf]
    simp
  refine ⟨hlast, fun L hL => hnone L (fun L'' hL'' => ?_), fun L hL => hnone L (fun L'' hL'' => ?_), hused⟩
  · have := (hrange L'' hL'').1
    omega
  · have := (hrange L'' hL'').2
    omega

/-! ## Forms -/

theorem evalTerms_congr (t : List (ℕ × ℤ × ℤ)) (v w : ℕ → ℤ) (h : ∀ e ∈ t, v e.1 = w e.1) :
    evalTerms t v = evalTerms t w := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    rw [evalTerms_cons, evalTerms_cons, h e (by simp), ih (fun e' he' => h e' (by simp [he']))]

theorem Lin.eval_congr (L : Lin) (v w : ℕ → ℤ) (h : ∀ e ∈ L.terms, v e.1 = w e.1) : L.eval v = L.eval w := by
  unfold Lin.eval
  rw [evalTerms_congr _ v w h]

theorem stored_hi (col : ℕ) (e lo hi : ℤ) : (Lin.stored col e lo hi).hi = some hi := by
  first
  | rfl
  | (unfold Lin.stored Lin.make; simp)

theorem formOK_stored (C : Ctx) (col : ℕ) (lo hi : ℤ) (hc : col ≠ C.anchor) : FormOK C (Lin.stored col CODE_EXP lo hi) := by
  refine ⟨?_, Lin.wf_stored col CODE_EXP lo hi⟩
  intro e he
  rw [terms_stored] at he
  simp only [List.mem_singleton] at he
  subst he
  exact ⟨rfl, hc⟩

/-- every term of a place form stands on the code column of one of the place's classes, at the codes' scale -/
theorem placeTerms_spec (cp : Codes) (classes : List String) (tbl : String → ℤ) (base : ℤ) (e : ℕ × ℤ × ℤ)
    (he : e ∈ classes.filterMap fun nm => match cp.cols.lookup nm with
      | some col => if tbl nm - base ≠ 0 then some (col, tbl nm - base, cp.exp) else none
      | none => none) :
    ∃ nm ∈ classes, cp.cols.lookup nm = some e.1 ∧ e.2.2 = cp.exp := by
  rw [List.mem_filterMap] at he
  obtain ⟨nm, hnm, hF⟩ := he
  refine ⟨nm, hnm, ?_⟩
  revert hF
  cases hl : cp.cols.lookup nm with
  | none => intro hF; cases hF
  | some col =>
    intro hF
    dsimp only at hF
    split_ifs at hF
    all_goals first | (cases hF; done) | (cases hF; exact ⟨rfl, rfl⟩)

/-- the columns of a place form are distinct -/
theorem placeTerms_cols_nodup (cp : Codes) (classes : List String) (tbl : String → ℤ) (base : ℤ) (hnd : classes.Nodup)
    (hcnd : (cp.cols.map (·.2)).Nodup) :
    ((classes.filterMap fun nm => match cp.cols.lookup nm with
      | some col => if tbl nm - base ≠ 0 then some (col, tbl nm - base, cp.exp) else none
      | none => none).map (·.1)).Nodup := by
  rw [List.map_filterMap]
  apply List.Nodup.filterMap _ hnd
  intro a a' b ha ha'
  have key : ∀ x, b ∈ (match cp.cols.lookup x with
      | some col => if tbl x - base ≠ 0 then some (col, tbl x - base, cp.exp) else none
      | none => none : Option (ℕ × ℤ × ℤ)).map (·.1) → (x, b) ∈ cp.cols := by
    intro x hx
    cases hl : cp.cols.lookup x with
    | none => rw [hl] at hx; simp at hx
    | some col =>
      rw [hl] at hx
      dsimp only at hx
      split_ifs at hx
      all_goals simp at hx
      subst hx
      exact lookup_mem _ _ _ hl
  have h1 := key a ha
  have h2 := key a' ha'
  have := List.inj_on_of_nodup_map hcnd h1 h2 rfl
  simpa using this

/-- a place form reads codes at the codes' scale off the anchor, with distinct columns, each the column of a class -/
theorem placeForms_formOK (C : Ctx) (cp : Codes) (classes : List String) (tbl : String → ℤ) (L : Lin)
    (h : placeForms cp classes tbl = .ok L) (hnd : classes.Nodup) (hcnd : (cp.cols.map (·.2)).Nodup)
    (hexp : cp.exp = CODE_EXP) (hanc : ∀ e ∈ cp.cols, e.2 ≠ C.anchor) :
    FormOK C L ∧ ∀ e ∈ L.terms, ∃ nm, (nm, e.1) ∈ cp.cols := by
  obtain ⟨_, hL⟩ := placeForms_ok cp classes tbl L h
  have hterms : ∀ e ∈ L.terms, ∃ nm ∈ classes, cp.cols.lookup nm = some e.1 ∧ e.2.2 = cp.exp := by
    intro e he
    rw [hL, (make_const_terms _ _ _ _ _).2] at he
    exact placeTerms_spec cp classes tbl _ e (List.mem_of_mem_filter he)
  refine ⟨⟨fun e he => ?_, ?_⟩, fun e he => ?_⟩
  · obtain ⟨nm, _, hl, hx⟩ := hterms e he
    exact ⟨hx.trans hexp, hanc (nm, e.1) (lookup_mem _ _ _ hl)⟩
  · unfold Lin.WF
    rw [hL, (make_const_terms _ _ _ _ _).2]
    exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) (placeTerms_cols_nodup cp classes tbl _ hnd hcnd)
  · obtain ⟨nm, _, hl, _⟩ := hterms e he
    exact ⟨nm, lookup_mem _ _ _ hl⟩

/-! ## The objects of a level -/

/-- a form that an evaluation can read as its integer at the whole numbers v: it reads codes at 2^-14 off the anchor with distinct
columns, only columns of A; its value lies in [0, S - 1] and below its recorded largest value -/
structure ZOK (C : Ctx) (S : ℕ) (A : ℕ → Prop) (v : ℕ → ℤ) (z : Lin) : Prop where
  form : FormOK C z
  cols : ∀ e ∈ z.terms, A e.1
  nonneg : 0 ≤ z.eval v
  lt : z.eval v < S
  hi : ∃ b, z.hi = some b ∧ z.eval v ≤ b
  /-- its recorded ranges are right (for the compiler's product check) -/
  sound : TB.Sound z v

/-- a place form at the codes of a class nm0 of the place is readable, with the value of its table at nm0 -/
theorem placeForms_ZOK' (C : Ctx) (S : ℕ) (A : ℕ → Prop) (cp : Codes) (classes : List String) (tbl : String → ℤ) (L : Lin)
    (h : placeForms cp classes tbl = .ok L) (hnd : classes.Nodup) (hcnd : (cp.cols.map (·.2)).Nodup)
    (hexp : cp.exp = CODE_EXP) (hanc : ∀ e ∈ cp.cols, e.2 ≠ C.anchor) (hA : ∀ e ∈ cp.cols, A e.2)
    (nm0 : String) (hnm0 : nm0 ∈ classes) (val : ℕ → ℤ)
    (hval : ∀ nm ∈ classes, ∀ col, cp.cols.lookup nm = some col → val col = if nm = nm0 then 1 else 0)
    (h0 : 0 ≤ tbl nm0) (hS : tbl nm0 < S) :
    ZOK C S A val L ∧ L.eval val = tbl nm0 := by
  have he := placeForms_eval cp classes tbl L h hnd nm0 hnm0 val hval
  obtain ⟨hf, hcols⟩ := placeForms_formOK C cp classes tbl L h hnd hcnd hexp hanc
  have hs := placeForms_sound' cp classes tbl L h hnd nm0 hnm0 val hval
  obtain ⟨_, _, h3, _, h5⟩ := id hs
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h5
  refine ⟨⟨hf, fun e he' => ?_, by rw [he]; exact h0, by rw [he]; exact hS, ⟨b, hb, h3 b hb⟩, hs⟩, he⟩
  obtain ⟨nm, hm⟩ := hcols e he'
  exact hA (nm, e.1) hm

def Obj.isFn : Obj → Bool
  | .lin _ => true
  | .fn _ => true
  | _ => false

/-- an object of a level: a state object holds a readable form (a stored column for `state`), a function object S of them -/
def ObjOK (C : Ctx) (S : ℕ) (A : ℕ → Prop) (v : ℕ → ℤ) : Obj → Prop
  | .stateLin z => ZOK C S A v z
  | .state z => ZOK C S A v z ∧ ∃ zc, z = Lin.stored zc CODE_EXP 0 ((S : ℤ) - 1)
  | .lin f => f.length = S ∧ ∀ st < S, ZOK C S A v (f.getD st default)
  | .fn f => f.length = S ∧ ∀ st < S, ZOK C S A v (f.getD st default)

/-- the map of an object on the states: a state object the constant map of its value, a function object its table -/
def objMap (v : ℕ → ℤ) : Obj → ℕ → ℕ
  | .stateLin z, _ => (z.eval v).toNat
  | .state z, _ => (z.eval v).toNat
  | .lin f, x => ((f.getD x default).eval v).toNat
  | .fn f, x => ((f.getD x default).eval v).toNat

/-- the composite of the maps of a list of objects, applied to x -/
def objsRun (v : ℕ → ℤ) : List Obj → ℕ → ℕ
  | [], x => x
  | o :: rest, x => objsRun v rest (objMap v o x)

/-- the whole numbers v with the columns cols set to τ -/
def upd (v : ℕ → ℤ) (cols : List ℕ) (τ : ℕ → ℤ) : ℕ → ℤ := fun c => if c ∈ cols then τ c else v c

theorem ZOK.mono {C : Ctx} {S : ℕ} {A A' : ℕ → Prop} {v v' : ℕ → ℤ} {z : Lin} (h : ZOK C S A v z)
    (hA : ∀ c, A c → A' c) (hv : ∀ c, A c → v' c = v c) : ZOK C S A' v' z := by
  have he : z.eval v' = z.eval v := Lin.eval_congr z v' v (fun e he => hv e.1 (h.cols e he))
  obtain ⟨b, hb1, hb2⟩ := h.hi
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.sound
  exact ⟨h.form, fun e he => hA _ (h.cols e he), by rw [he]; exact h.nonneg, by rw [he]; exact h.lt,
    ⟨b, hb1, by rw [he]; exact hb2⟩,
    ⟨fun vs hvs => by rw [he]; exact s1 vs hvs, fun a ha => by rw [he]; exact s2 a ha,
      fun b' hb' => by rw [he]; exact s3 b' hb', s4, s5⟩⟩

theorem ObjOK.mono {C : Ctx} {S : ℕ} {A A' : ℕ → Prop} {v v' : ℕ → ℤ} {o : Obj} (h : ObjOK C S A v o)
    (hA : ∀ c, A c → A' c) (hv : ∀ c, A c → v' c = v c) : ObjOK C S A' v' o := by
  cases o with
  | stateLin z => exact ZOK.mono (C := C) h hA hv
  | state z => exact ⟨ZOK.mono h.1 hA hv, h.2⟩
  | lin f => exact ⟨h.1, fun st hst => ZOK.mono (h.2 st hst) hA hv⟩
  | fn f => exact ⟨h.1, fun st hst => ZOK.mono (h.2 st hst) hA hv⟩

theorem objMap_congr {C : Ctx} {S : ℕ} {A : ℕ → Prop} {v w : ℕ → ℤ} {o : Obj} (h : ObjOK C S A v o)
    (hvw : ∀ c, A c → w c = v c) (x : ℕ) : objMap w o x = objMap v o x := by
  have tab : ∀ f : List Lin, f.length = S → (∀ st < S, ZOK C S A v (f.getD st default)) →
      ((f.getD x default).eval w).toNat = ((f.getD x default).eval v).toNat := by
    intro f hl hz
    by_cases hx : x < S
    · rw [Lin.eval_congr _ w v (fun e he => hvw e.1 ((hz x hx).cols e he))]
    · rw [List.getD_eq_default _ _ (by omega), Lin.eval_congr (default : Lin) w v (fun e he => by
        rw [default_terms] at he
        cases he)]
  cases o with
  | stateLin z => exact congrArg Int.toNat (Lin.eval_congr z w v (fun e he => hvw e.1 (h.cols e he)))
  | state z => exact congrArg Int.toNat (Lin.eval_congr z w v (fun e he => hvw e.1 (h.1.cols e he)))
  | lin f => exact tab f h.1 h.2
  | fn f => exact tab f h.1 h.2

theorem objsRun_congr {C : Ctx} {S : ℕ} {A : ℕ → Prop} {v w : ℕ → ℤ} (hvw : ∀ c, A c → w c = v c) :
    ∀ (objs : List Obj), (∀ o ∈ objs, ObjOK C S A v o) → ∀ x, objsRun w objs x = objsRun v objs x
  | [], _, x => rfl
  | o :: rest, h, x => by
    show objsRun w rest (objMap w o x) = objsRun v rest (objMap v o x)
    rw [objMap_congr (h o (by simp)) hvw x]
    exact objsRun_congr hvw rest (fun o' ho' => h o' (by simp [ho'])) _

theorem objMap_lt {C : Ctx} {S : ℕ} {A : ℕ → Prop} {v : ℕ → ℤ} {o : Obj} (h : ObjOK C S A v o) (x : ℕ) (hx : x < S) :
    objMap v o x < S := by
  have zl : ∀ z, ZOK C S A v z → (z.eval v).toNat < S := fun z hz => by
    have h1 := hz.lt
    have h2 := hz.nonneg
    omega
  cases o with
  | stateLin z => exact zl z h
  | state z => exact zl z h.1
  | lin f => exact zl _ (h.2 x hx)
  | fn f => exact zl _ (h.2 x hx)

/-- the forms of a function object read codes at 2^-14 off the anchor with distinct columns -/
theorem table_formOK {C : Ctx} {S : ℕ} {A : ℕ → Prop} {v : ℕ → ℤ} (f : List Lin) (hl : f.length = S)
    (hz : ∀ st < S, ZOK C S A v (f.getD st default)) : ∀ L ∈ f, FormOK C L := by
  intro L hL
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
  have := (hz i (by omega)).form
  rwa [List.getD_eq_getElem _ _ hi] at this

/-- the readable stored column of a state -/
theorem zok_stored (C : Ctx) (S : ℕ) (A : ℕ → Prop) (v : ℕ → ℤ) (col : ℕ) (hc : col ≠ C.anchor) (hA : A col)
    (h0 : 0 ≤ v col) (hS : v col < S) : ZOK C S A v (Lin.stored col CODE_EXP 0 ((S : ℤ) - 1)) := by
  have he : (Lin.stored col CODE_EXP 0 ((S : ℤ) - 1)).eval v = v col := Lin.eval_stored col CODE_EXP 0 _ v
  refine ⟨formOK_stored C col 0 _ hc, fun e he' => ?_, by rw [he]; exact h0, by rw [he]; exact hS,
    ⟨(S : ℤ) - 1, stored_hi _ _ _ _, by rw [he]; omega⟩, TB.stored_sound col CODE_EXP 0 _ v h0 (by omega)⟩
  rw [terms_stored] at he'
  simp only [List.mem_singleton] at he'
  subst he'
  exact hA

/-- a constant form of a state is readable -/
theorem zok_const (C : Ctx) (S : ℕ) (A : ℕ → Prop) (v : ℕ → ℤ) (k : ℕ) (hk : k < S) :
    ZOK C S A v (Lin.ofConst (k : ℤ)) := by
  have he : (Lin.ofConst (k : ℤ)).eval v = k := Lin.eval_ofConst _ v
  have ht : (Lin.ofConst (k : ℤ)).terms = [] := rfl
  have hh : (Lin.ofConst (k : ℤ)).hi = some (k : ℤ) := rfl
  refine ⟨FormOK.ofConst C _, fun e he' => by rw [ht] at he'; exact absurd he' List.not_mem_nil,
    by rw [he]; positivity, by rw [he]; exact_mod_cast hk, ⟨k, hh, by rw [he]⟩, ?_⟩
  unfold Lin.ofConst
  apply TB.make_sound
  · intro l hl
    cases hl
  · intro _ h
    exact absurd ⟨by simp, rfl⟩ h
  · intro _ h
    exact absurd ⟨by simp, rfl⟩ h

/-! ## One level -/

/-- **one level of the tree of compositions** (gates.py `pair_level`): the objects (a state or a map first, maps after it) are
paired from the left, a state with a map into the state after it, two maps into their composite; every pair is evaluated into fresh
columns of the pool, every unit writes only its column, and every evaluation adds the value of the pair at every assignment that
agrees with v on the columns the objects read.  The new objects are readable at v with the new columns set, and their composite is
that of the old objects. -/
theorem pairLevel_spec (C : Ctx) (S : ℕ) (A : ℕ → Prop) (v : ℕ → ℤ) (hpnd : C.pool.Nodup) (hpa : C.anchor ∉ C.pool)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hnA : A C.nameCol) (hcA : A C.constCol) (hname : v C.nameCol = 1) (hconst : v C.constCol = 1) :
    ∀ (objs : List Obj) (s s' : BState) (nw : List Obj) (jobs : List (List SUnit)),
    (pairLevel C S objs).run s = .ok ((nw, jobs), s') →
    (∀ c, A c → c ∉ C.pool ∨ c ∈ s.used) →
    (∀ o ∈ objs, ObjOK C S A v o) → (∀ o ∈ objs.tail, o.isFn = true) →
    ∃ (cols : List ℕ) (τ : ℕ → ℤ),
      s'.layers = s.layers ∧ s'.used = s.used ++ cols ∧ cols.length = jobs.length ∧ cols.Nodup ∧
      (∀ c ∈ cols, c ∈ C.pool ∧ c ∉ s.used) ∧
      (∀ cu ∈ cols.zip jobs, ∀ u ∈ cu.2, ∀ ch, ch ≠ cu.1 → u.down.lookup ch = none) ∧
      (∀ cu ∈ cols.zip jobs, ∀ w : ℕ → ℤ, (∀ c, A c → w c = v c) →
        (cu.2.map fun u => SUnit.contrib C.sig C.anchor u w cu.1).sum = (τ cu.1 : ℚ) * pow2 CODE_EXP) ∧
      (∀ o ∈ nw, ObjOK C S (fun c => A c ∨ c ∈ cols) (upd v cols τ) o) ∧
      (∀ o ∈ nw.tail, o.isFn = true) ∧
      (∀ x < S, objsRun (upd v cols τ) nw x = objsRun v objs x) ∧
      ((∀ o ∈ objs, o.isFn = true) → ∀ o ∈ nw, o.isFn = true) ∧
      (∀ cu ∈ cols.zip jobs, ∃ (z' : Lin) (g : List Lin), evaluate C z' g cu.1 CODE_EXP = .ok cu.2 ∧ ZOK C S A v z' ∧
        g.length = S ∧ ∀ st < S, ZOK C S A v (g.getD st default))
  | [], s, s', nw, jobs, h, _, _, _ => by
    have e : (pairLevel C S []).run s = .ok (([], []), s) := rfl
    rw [e] at h
    cases h
    exact ⟨[], fun _ => 0, rfl, by simp, rfl, List.nodup_nil, by simp, by simp, by simp, by simp, by simp,
      fun x _ => rfl, fun h' => h', by simp⟩
  | [a], s, s', nw, jobs, h, _, hok, _ => by
    have e : (pairLevel C S [a]).run s = .ok (([a], []), s) := rfl
    rw [e] at h
    cases h
    have hv : ∀ c, A c → upd v [] (fun _ => 0) c = v c := fun c _ => by simp [upd]
    refine ⟨[], fun _ => 0, rfl, by simp, rfl, List.nodup_nil, by simp, by simp, by simp, ?_, by simp, ?_,
      fun h' => h', by simp⟩
    · intro o ho
      simp only [List.mem_singleton] at ho
      subst ho
      exact ObjOK.mono (hok o (by simp)) (fun c hc => Or.inl hc) hv
    · intro x _
      show objMap (upd v [] (fun _ => 0)) a x = objMap v a x
      exact objMap_congr (hok a (by simp)) hv x
  | a :: b :: rest, s, s', nw, jobs, h, hA, hok, htl => by
    have hb : ObjOK C S A v b := hok b (by simp)
    have hbfn : b.isFn = true := htl b (by simp)
    have hrest : ∀ o ∈ rest, ObjOK C S A v o := fun o ho => hok o (by simp [ho])
    have hresttl : ∀ o ∈ rest.tail, o.isFn = true := fun o ho => htl o (by simp [List.mem_of_mem_tail ho])
    have hrestfn : ∀ o ∈ rest, o.isFn = true := fun o ho => htl o (by simp [ho])
    -- the table of b: S readable forms
    have hg : b.table.length = S ∧ ∀ k < S, ZOK C S A v (b.table.getD k default) := by
      cases b with
      | stateLin z => simp [Obj.isFn] at hbfn
      | state z => simp [Obj.isFn] at hbfn
      | lin f => exact hb
      | fn f => exact hb
    have hgform : ∀ L ∈ b.table, FormOK C L := table_formOK b.table hg.1 hg.2
    have hobjb : ∀ x, objMap v b x = ((b.table.getD x default).eval v).toNat := by
      intro x
      cases b with
      | stateLin z => simp [Obj.isFn] at hbfn
      | state z => simp [Obj.isFn] at hbfn
      | lin f => rfl
      | fn f => rfl
    -- a column of A is not a fresh column
    have hAfresh : ∀ c, A c → c ∈ C.pool → c ∈ s.used := fun c hc hp => (hA c hc).resolve_left (fun h' => h' hp)
    -- the value of the table at a readable integer, read at any w that agrees with v on A
    have hread : ∀ (z : Lin), ZOK C S A v z → ∀ w : ℕ → ℤ, (∀ c, A c → w c = v c) →
        z.eval w = z.eval v ∧ (b.table.getD (z.eval w).toNat default).eval w = (b.table.getD (z.eval v).toNat default).eval v := by
      intro z hz w hw
      have hze : z.eval w = z.eval v := Lin.eval_congr z w v (fun e he => hw e.1 (hz.cols e he))
      refine ⟨hze, ?_⟩
      rw [hze]
      have hk : (z.eval v).toNat < S := by have := hz.lt; have := hz.nonneg; omega
      exact Lin.eval_congr _ w v (fun e he => hw e.1 ((hg.2 _ hk).cols e he))
    -- the evaluation of a readable integer into the table, at any w that agrees with v on A
    have hev_sum : ∀ (z : Lin) (col : ℕ) (us : List SUnit), ZOK C S A v z → evaluate C z b.table col CODE_EXP = .ok us →
        ∀ w : ℕ → ℤ, (∀ c, A c → w c = v c) →
        (us.map fun u => SUnit.contrib C.sig C.anchor u w col).sum =
          ((b.table.getD (z.eval v).toNat default).eval v : ℚ) * pow2 CODE_EXP := by
      intro z col us hz hev w hw
      obtain ⟨hze, hge⟩ := hread z hz w hw
      obtain ⟨bz, hbz1, hbz2⟩ := hz.hi
      rw [evaluate_sum C z b.table col us hev w hna hca hnexp (by rw [hw _ hnA]; exact hname)
        (by rw [hw _ hcA]; exact hconst) hz.form hgform
        ⟨by rw [hze]; exact hz.nonneg, by rw [hze, hbz1]; exact hbz2⟩, hge]
    -- the value of the table at a readable integer is a state
    have hval_rng : ∀ (z : Lin), ZOK C S A v z →
        0 ≤ (b.table.getD (z.eval v).toNat default).eval v ∧ (b.table.getD (z.eval v).toNat default).eval v < S := by
      intro z hz
      have hk : (z.eval v).toNat < S := by have := hz.lt; have := hz.nonneg; omega
      exact ⟨(hg.2 _ hk).nonneg, (hg.2 _ hk).lt⟩
    -- the state pair: the state z and the map b
    have key_state : ∀ z, ZOK C S A v z → (pairLevel C S (Obj.state z :: b :: rest)).run s = .ok ((nw, jobs), s') →
        ∃ (cols : List ℕ) (τ : ℕ → ℤ),
          s'.layers = s.layers ∧ s'.used = s.used ++ cols ∧ cols.length = jobs.length ∧ cols.Nodup ∧
          (∀ c ∈ cols, c ∈ C.pool ∧ c ∉ s.used) ∧
          (∀ cu ∈ cols.zip jobs, ∀ u ∈ cu.2, ∀ ch, ch ≠ cu.1 → u.down.lookup ch = none) ∧
          (∀ cu ∈ cols.zip jobs, ∀ w : ℕ → ℤ, (∀ c, A c → w c = v c) →
            (cu.2.map fun u => SUnit.contrib C.sig C.anchor u w cu.1).sum = (τ cu.1 : ℚ) * pow2 CODE_EXP) ∧
          (∀ o ∈ nw, ObjOK C S (fun c => A c ∨ c ∈ cols) (upd v cols τ) o) ∧
          (∀ o ∈ nw.tail, o.isFn = true) ∧
          (∀ x < S, objsRun (upd v cols τ) nw x = objsRun v rest (objMap v b (z.eval v).toNat)) ∧
          (∀ cu ∈ cols.zip jobs, ∃ (z' : Lin) (g : List Lin), evaluate C z' g cu.1 CODE_EXP = .ok cu.2 ∧
            ZOK C S A v z' ∧ g.length = S ∧ ∀ st < S, ZOK C S A v (g.getD st default)) := by
      intro z hz h
      simp only [pairLevel] at h
      obtain ⟨got, s1, h1, h2⟩ := bind_run_ok _ _ _ _ _ h
      obtain ⟨col, rfl, hcp, hcu, rfl⟩ := take1_run_ok C s s1 got h1
      try simp only [List.getD_cons_zero] at h2
      obtain ⟨us, s2, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
      obtain ⟨hev, rfl⟩ := liftE_run_ok _ _ _ _ h3
      obtain ⟨st, s3, h5, h6⟩ := bind_run_ok _ _ _ _ _ h4
      obtain ⟨rfl, hu3, hl3⟩ := storedB_run_ok _ _ _ _ _ _ h5
      obtain ⟨⟨nw_r, jobs_r⟩, s4, h7, h8⟩ := bind_run_ok _ _ _ _ _ h6
      have hA3 : ∀ c, A c → c ∉ C.pool ∨ c ∈ s3.used := by
        intro c hc
        rcases hA c hc with h' | h'
        · exact Or.inl h'
        · right; rw [hu3]; simp [h']
      obtain ⟨cols_r, τ_r, hl_r, hu_r, hlen_r, hnd_r, hfr_r, hdn_r, hjb_r, hok_r, htl_r, hrn_r, hfn_r, hpr_r⟩ :=
        pairLevel_spec C S A v hpnd hpa hna hca hnexp hnA hcA hname hconst rest s3 s4 nw_r jobs_r h7 hA3 hrest hresttl
      simp only [pure_run] at h8
      cases h8
      have hcol3 : col ∈ s3.used := by rw [hu3]; simp
      have hcolr : col ∉ cols_r := fun hc => (hfr_r col hc).2 hcol3
      have hAcol : ¬ A col := fun hc => hcu (hAfresh col hc hcp)
      obtain ⟨τ0, hτ0⟩ : ∃ t : ℤ, (b.table.getD (z.eval v).toNat default).eval v = t := ⟨_, rfl⟩
      have hr01 : 0 ≤ τ0 ∧ τ0 < S := by rw [← hτ0]; exact hval_rng z hz
      let τ : ℕ → ℤ := fun c => if c = col then τ0 else τ_r c
      have hτr : ∀ c ∈ cols_r, τ c = τ_r c := fun c hc => by
        have : c ≠ col := fun e => hcolr (e ▸ hc)
        simp [τ, this]
      -- the new whole numbers agree with those of the rest on its columns
      have hagree : ∀ c, (A c ∨ c ∈ cols_r) → upd v (col :: cols_r) τ c = upd v cols_r τ_r c := by
        intro c hc
        rcases hc with hc | hc
        · have h1' : c ≠ col := fun e => hAcol (e ▸ hc)
          have h2' : c ∉ cols_r := fun hcc => (hfr_r c hcc).2 (by
            rw [hu3]; exact List.mem_append_left _ (hAfresh c hc (hfr_r c hcc).1))
          simp [upd, h1', h2']
        · simp [upd, hc, hτr c hc]
      refine ⟨col :: cols_r, τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hl_r, hl3]
      · rw [hu_r, hu3]; simp
      · simp [hlen_r]
      · exact List.nodup_cons.mpr ⟨hcolr, hnd_r⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨hcp, hcu⟩
        · exact ⟨(hfr_r c hc).1, fun hu => (hfr_r c hc).2 (by rw [hu3]; exact List.mem_append_left _ hu)⟩
      · intro cu hcu' u hu ch hch
        rw [List.zip_cons_cons, List.mem_cons] at hcu'
        rcases hcu' with rfl | hcu'
        · exact evaluate_down' C z b.table col CODE_EXP us hev u hu ch hch
        · exact hdn_r cu hcu' u hu ch hch
      · intro cu hcu' w hw
        rw [List.zip_cons_cons, List.mem_cons] at hcu'
        rcases hcu' with rfl | hcu'
        · show (us.map fun u => SUnit.contrib C.sig C.anchor u w col).sum = ((τ col : ℤ) : ℚ) * pow2 CODE_EXP
          rw [hev_sum z col us hz hev w hw, hτ0]
          simp [τ]
        · rw [hjb_r cu hcu' w hw, hτr cu.1 (mem_zip_fst hcu')]
      · intro o ho
        rcases List.mem_cons.mp ho with rfl | ho
        · have hv0 : upd v (col :: cols_r) τ col = τ0 := by simp [upd, τ]
          refine ⟨zok_stored C S _ _ col (fun e => hpa (e ▸ hcp)) (Or.inr (by simp)) (by rw [hv0]; exact hr01.1)
            (by rw [hv0]; exact hr01.2), col, rfl⟩
        · exact ObjOK.mono (hok_r o ho) (fun c hc => by rcases hc with hc | hc; exact Or.inl hc; exact Or.inr (by simp [hc]))
            (fun c hc => hagree c hc)
      · exact fun o ho => hfn_r hrestfn o ho
      · intro x hx
        have hv0 : upd v (col :: cols_r) τ col = τ0 := by simp [upd, τ]
        have hst : objMap (upd v (col :: cols_r) τ) (Obj.state (Lin.stored col CODE_EXP 0 ((S : ℤ) - 1))) x = τ0.toNat := by
          show ((Lin.stored col CODE_EXP 0 ((S : ℤ) - 1)).eval (upd v (col :: cols_r) τ)).toNat = τ0.toNat
          rw [Lin.eval_stored, hv0]
        have hy : τ0.toNat < S := by have := hr01; omega
        show objsRun (upd v (col :: cols_r) τ) nw_r (objMap (upd v (col :: cols_r) τ)
            (Obj.state (Lin.stored col CODE_EXP 0 ((S : ℤ) - 1))) x) = objsRun v rest (objMap v b (z.eval v).toNat)
        rw [hst, hobjb, hτ0, objsRun_congr (fun c hc => hagree c hc) nw_r hok_r τ0.toNat]
        exact hrn_r _ hy
      · intro cu hcu'
        rw [List.zip_cons_cons, List.mem_cons] at hcu'
        rcases hcu' with rfl | hcu'
        · exact ⟨z, b.table, hev, hz, hg.1, hg.2⟩
        · exact hpr_r cu hcu'
    -- the pair of two maps f and b
    have key_fn : ∀ f : List Lin, f.length = S → (∀ st < S, ZOK C S A v (f.getD st default)) →
        (pairLevel C S (Obj.fn f :: b :: rest)).run s = .ok ((nw, jobs), s') →
        ∃ (cols : List ℕ) (τ : ℕ → ℤ),
          s'.layers = s.layers ∧ s'.used = s.used ++ cols ∧ cols.length = jobs.length ∧ cols.Nodup ∧
          (∀ c ∈ cols, c ∈ C.pool ∧ c ∉ s.used) ∧
          (∀ cu ∈ cols.zip jobs, ∀ u ∈ cu.2, ∀ ch, ch ≠ cu.1 → u.down.lookup ch = none) ∧
          (∀ cu ∈ cols.zip jobs, ∀ w : ℕ → ℤ, (∀ c, A c → w c = v c) →
            (cu.2.map fun u => SUnit.contrib C.sig C.anchor u w cu.1).sum = (τ cu.1 : ℚ) * pow2 CODE_EXP) ∧
          (∀ o ∈ nw, ObjOK C S (fun c => A c ∨ c ∈ cols) (upd v cols τ) o) ∧
          (∀ o ∈ nw.tail, o.isFn = true) ∧
          (∀ x < S, objsRun (upd v cols τ) nw x = objsRun v rest (objMap v b ((f.getD x default).eval v).toNat)) ∧
          (∀ o ∈ nw, o.isFn = true) ∧
          (∀ cu ∈ cols.zip jobs, ∃ (z' : Lin) (g : List Lin), evaluate C z' g cu.1 CODE_EXP = .ok cu.2 ∧
            ZOK C S A v z' ∧ g.length = S ∧ ∀ st < S, ZOK C S A v (g.getD st default)) := by
      intro f hfl hfz h
      simp only [pairLevel] at h
      obtain ⟨got, s1, h1, h2⟩ := bind_run_ok _ _ _ _ _ h
      obtain ⟨hgot, rfl, hle⟩ := take_run_ok C S s s1 got h1
      have hglen : got.length = S := by rw [hgot, List.length_take]; omega
      have hgnd : got.Nodup := by
        rw [hgot]
        exact List.Nodup.sublist (List.take_sublist _ _) (List.Nodup.sublist List.filter_sublist hpnd)
      have hgfr : ∀ c ∈ got, c ∈ C.pool ∧ c ∉ s.used := by
        intro c hc
        rw [hgot] at hc
        have hc' := List.mem_filter.mp (List.mem_of_mem_take hc)
        exact ⟨hc'.1, by simpa using hc'.2⟩
      obtain ⟨uss, s2, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
      obtain ⟨hs2, huss⟩ := mapM_run_spec
        (fun st => liftE (evaluate C (f.getD st default) b.table (got.getD st 0) CODE_EXP))
        (fun st us => evaluate C (f.getD st default) b.table (got.getD st 0) CODE_EXP = .ok us)
        (fun s s' => s' = s) (fun _ => rfl) (fun _ _ _ h12 h23 => h23.trans h12)
        (fun x s s' y hxy => by
          obtain ⟨e1, e2⟩ := liftE_run_ok _ _ _ _ hxy
          exact ⟨e2, e1⟩)
        (List.range S) _ _ uss h3
      subst hs2
      obtain ⟨sts, s3, h5, h6⟩ := bind_run_ok _ _ _ _ _ h4
      obtain ⟨⟨hu3, hl3⟩, hsts⟩ := mapM_run_spec
        (fun st => storedB (got.getD st 0) 0 ((S : ℤ) - 1))
        (fun st L => L = Lin.stored (got.getD st 0) CODE_EXP 0 ((S : ℤ) - 1))
        (fun s s' => s'.used = s.used ∧ s'.layers = s.layers) (fun _ => ⟨rfl, rfl⟩)
        (fun _ _ _ h12 h23 => ⟨h23.1.trans h12.1, h23.2.trans h12.2⟩)
        (fun x s s' y hxy => by
          obtain ⟨e1, e2, e3⟩ := storedB_run_ok _ _ _ _ _ _ hxy
          exact ⟨⟨e2, e3⟩, e1⟩)
        (List.range S) _ _ sts h5
      have hsts' := forall2_eq_map (fun st => Lin.stored (got.getD st 0) CODE_EXP 0 ((S : ℤ) - 1)) hsts
      obtain ⟨⟨nw_r, jobs_r⟩, s4, h7, h8⟩ := bind_run_ok _ _ _ _ _ h6
      have hA3 : ∀ c, A c → c ∉ C.pool ∨ c ∈ s3.used := by
        intro c hc
        rcases hA c hc with h' | h'
        · exact Or.inl h'
        · right; rw [hu3]; simp [h']
      obtain ⟨cols_r, τ_r, hl_r, hu_r, hlen_r, hnd_r, hfr_r, hdn_r, hjb_r, hok_r, htl_r, hrn_r, hfn_r, hpr_r⟩ :=
        pairLevel_spec C S A v hpnd hpa hna hca hnexp hnA hcA hname hconst rest s3 s4 nw_r jobs_r h7 hA3 hrest hresttl
      simp only [pure_run] at h8
      cases h8
      have hgot3 : ∀ c ∈ got, c ∈ s3.used := fun c hc => by rw [hu3]; simp [hc]
      have hgr : ∀ c ∈ got, c ∉ cols_r := fun c hc hcr => (hfr_r c hcr).2 (hgot3 c hc)
      have hAgot : ∀ c, A c → c ∉ got := fun c hc hcg => (hgfr c hcg).2 (hAfresh c hc (hgfr c hcg).1)
      have hulen : uss.length = S := by rw [← forall2_length huss]; simp
      let τh : ℕ → ℤ := fun c => (b.table.getD ((f.getD (got.idxOf c) default).eval v).toNat default).eval v
      let τ : ℕ → ℤ := fun c => if c ∈ got then τh c else τ_r c
      have hτr : ∀ c ∈ cols_r, τ c = τ_r c := fun c hc => by
        have : c ∉ got := fun hcg => hgr c hcg hc
        simp [τ, this]
      have hτh : ∀ st < S, τ (got.getD st 0) = (b.table.getD ((f.getD st default).eval v).toNat default).eval v := by
        intro st hst
        have hmem : got.getD st 0 ∈ got := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact List.getElem_mem _
        simp only [τ, hmem, if_true, τh]
        rw [idxOf_getD_nodup got st hgnd (by omega)]
      have hagree : ∀ c, (A c ∨ c ∈ cols_r) → upd v (got ++ cols_r) τ c = upd v cols_r τ_r c := by
        intro c hc
        rcases hc with hc | hc
        · have h1' : c ∉ got := hAgot c hc
          have h2' : c ∉ cols_r := fun hcc => (hfr_r c hcc).2 (by
            rw [hu3]; exact List.mem_append_left _ (hAfresh c hc (hfr_r c hcc).1))
          simp [upd, h1', h2']
        · simp [upd, hc, hτr c hc]
      have hzip : (got ++ cols_r).zip (uss ++ jobs_r) = got.zip uss ++ cols_r.zip jobs_r :=
        List.zip_append (by rw [hglen, hulen])
      have hgotmap : got = (List.range S).map (fun st => got.getD st 0) := by
        conv_lhs => rw [← range_map_getD got]
        rw [hglen]
      have hpair : ∀ cu ∈ got.zip uss, ∃ st ∈ List.range S, cu.1 = got.getD st 0 ∧
          evaluate C (f.getD st default) b.table (got.getD st 0) CODE_EXP = .ok cu.2 := by
        intro cu hcu
        rw [hgotmap] at hcu
        exact forall2_zip_mem (fun st => got.getD st 0) huss cu hcu
      have hgv : ∀ st < S, upd v (got ++ cols_r) τ (got.getD st 0) =
          (b.table.getD ((f.getD st default).eval v).toNat default).eval v := by
        intro st hst
        have hmem : got.getD st 0 ∈ got := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact List.getElem_mem _
        simp only [upd, List.mem_append, hmem, true_or, if_true]
        exact hτh st hst
      refine ⟨got ++ cols_r, τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hl_r, hl3]
      · rw [hu_r, hu3]; simp
      · simp [hlen_r, hglen, hulen]
      · rw [List.nodup_append]
        exact ⟨hgnd, hnd_r, fun a ha b' hb' hab => hgr a ha (hab ▸ hb')⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hgfr c hc
        · exact ⟨(hfr_r c hc).1, fun hu => (hfr_r c hc).2 (by rw [hu3]; exact List.mem_append_left _ hu)⟩
      · intro cu hcu' u hu ch hch
        rw [hzip] at hcu'
        rcases List.mem_append.mp hcu' with hcu' | hcu'
        · obtain ⟨st, _, hc1, hev⟩ := hpair cu hcu'
          rw [hc1] at hch
          exact evaluate_down' C _ b.table _ CODE_EXP _ hev u hu ch hch
        · exact hdn_r cu hcu' u hu ch hch
      · intro cu hcu' w hw
        rw [hzip] at hcu'
        rcases List.mem_append.mp hcu' with hcu' | hcu'
        · obtain ⟨st, hst, hc1, hev⟩ := hpair cu hcu'
          have hst' : st < S := List.mem_range.mp hst
          rw [hc1, hev_sum _ _ _ (hfz st hst') hev w hw, hτh st hst']
        · rw [hjb_r cu hcu' w hw, hτr cu.1 (mem_zip_fst hcu')]
      · intro o ho
        rcases List.mem_cons.mp ho with rfl | ho
        · refine ⟨by rw [hsts']; simp, fun st hst => ?_⟩
          rw [hsts', getD_range_map S _ _ st hst]
          have hmem : got.getD st 0 ∈ got := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact List.getElem_mem _
          obtain ⟨hr0, hr1⟩ := hval_rng _ (hfz st hst)
          exact zok_stored C S _ _ _ (fun e => hpa (e ▸ (hgfr _ hmem).1)) (Or.inr (List.mem_append_left _ hmem))
            (by rw [hgv st hst]; exact hr0) (by rw [hgv st hst]; exact hr1)
        · exact ObjOK.mono (hok_r o ho)
            (fun c hc => by rcases hc with hc | hc; exact Or.inl hc; exact Or.inr (List.mem_append_right _ hc))
            (fun c hc => hagree c hc)
      · exact fun o ho => hfn_r hrestfn o ho
      · intro x hx
        have hfx : objMap (upd v (got ++ cols_r) τ) (Obj.fn sts) x = objMap v b ((f.getD x default).eval v).toNat := by
          show ((sts.getD x default).eval (upd v (got ++ cols_r) τ)).toNat = objMap v b (((f.getD x default).eval v).toNat)
          rw [hobjb, hsts', getD_range_map S _ _ x hx, Lin.eval_stored, hgv x hx]
        have hk : ((f.getD x default).eval v).toNat < S := by
          have h1' := (hfz x hx).lt
          have h2' := (hfz x hx).nonneg
          omega
        have hy : objMap v b ((f.getD x default).eval v).toNat < S := objMap_lt hb _ hk
        show objsRun (upd v (got ++ cols_r) τ) nw_r (objMap (upd v (got ++ cols_r) τ) (Obj.fn sts) x) =
          objsRun v rest (objMap v b ((f.getD x default).eval v).toNat)
        rw [hfx, objsRun_congr (fun c hc => hagree c hc) nw_r hok_r _]
        exact hrn_r _ hy
      · intro o ho
        rcases List.mem_cons.mp ho with rfl | ho
        · rfl
        · exact hfn_r hrestfn o ho
      · intro cu hcu'
        rw [hzip] at hcu'
        rcases List.mem_append.mp hcu' with hcu' | hcu'
        · obtain ⟨st, hst, hc1, hev⟩ := hpair cu hcu'
          have hst' : st < S := List.mem_range.mp hst
          rw [hc1]
          exact ⟨f.getD st default, b.table, hev, hfz st hst', hg.1, hg.2⟩
        · exact hpr_r cu hcu'
    cases a with
    | stateLin z =>
      have hz : ZOK C S A v z := hok (Obj.stateLin z) (by simp)
      have h' : (pairLevel C S (Obj.state z :: b :: rest)).run s = .ok ((nw, jobs), s') := by
        simp only [pairLevel] at h ⊢
        exact h
      obtain ⟨cols, τ, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := key_state z hz h'
      exact ⟨cols, τ, c1, c2, c3, c4, c5, c6, c7, c8, c9, fun x hx => by rw [c10 x hx]; rfl,
        fun hall => absurd (hall (Obj.stateLin z) (by simp)) (by simp [Obj.isFn]), c11⟩
    | state z =>
      have hz : ZOK C S A v z ∧ ∃ zc, z = Lin.stored zc CODE_EXP 0 ((S : ℤ) - 1) := hok (Obj.state z) (by simp)
      obtain ⟨cols, τ, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := key_state z hz.1 h
      exact ⟨cols, τ, c1, c2, c3, c4, c5, c6, c7, c8, c9, fun x hx => by rw [c10 x hx]; rfl,
        fun hall => absurd (hall (Obj.state z) (by simp)) (by simp [Obj.isFn]), c11⟩
    | lin f =>
      have hf : f.length = S ∧ ∀ st < S, ZOK C S A v (f.getD st default) := hok (Obj.lin f) (by simp)
      have h' : (pairLevel C S (Obj.fn f :: b :: rest)).run s = .ok ((nw, jobs), s') := by
        simp only [pairLevel] at h ⊢
        exact h
      obtain ⟨cols, τ, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := key_fn f hf.1 hf.2 h'
      exact ⟨cols, τ, c1, c2, c3, c4, c5, c6, c7, c8, c9, fun x hx => by rw [c10 x hx]; rfl, fun _ => c11, c12⟩
    | fn f =>
      have hf : f.length = S ∧ ∀ st < S, ZOK C S A v (f.getD st default) := hok (Obj.fn f) (by simp)
      obtain ⟨cols, τ, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := key_fn f hf.1 hf.2 h
      exact ⟨cols, τ, c1, c2, c3, c4, c5, c6, c7, c8, c9, fun x hx => by rw [c10 x hx]; rfl, fun _ => c11, c12⟩

/-! ## The levels -/

/-- a column that no unit of the layers first + a .. first + a + k - 1 writes keeps its value -/
theorem runStages_keep (sig anchor : ℕ) (s : BState) (first : ℕ) (val : ℕ → ℤ) (a c : ℕ) : ∀ k,
    (∀ n, a ≤ n → n < a + k → ∀ u ∈ unitsAt s (first + n), u.down.lookup c = none) →
    runStages sig anchor s first val (a + k) c = runStages sig anchor s first val a c
  | 0, _ => rfl
  | k + 1, h => by
    have e1 : runStages sig anchor s first val (a + (k + 1)) c =
        (stageVal sig anchor (unitsAt s (first + (a + k))) (runStages sig anchor s first val (a + k)) c).floor := rfl
    rw [e1]
    unfold stageVal
    have hz : ((unitsAt s (first + (a + k))).map fun u =>
        SUnit.contrib sig anchor u (runStages sig anchor s first val (a + k)) c).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      show ((u.down.lookup c).getD 0) * _ * _ = 0
      rw [h (a + k) (by omega) (by omega) u hu]
      simp
    rw [hz, zero_mul, add_zero, Rat.floor_intCast,
      runStages_keep sig anchor s first val a c k (fun n h1 h2 => h n h1 (by omega))]

/-- **the levels of the tree** (the loop of gates.py `automaton_units`): from a layer at or after `first` whose later layers are
empty, with the fresh columns of the pool at 0, the columns off the pool at their values, and readable objects, the levels leave
readable objects with the same composite, at the values after their layers. -/
theorem levelsRec_spec (C : Ctx) (S first : ℕ) (val : ℕ → ℤ) (hpnd : C.pool.Nodup) (hpa : C.anchor ∉ C.pool)
    (hpn : C.nameCol ∉ C.pool) (hpc : C.constCol ∉ C.pool)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) :
    ∀ (fuel : ℕ) (objs : List Obj) (layer : ℕ) (s s' : BState) (objs' : List Obj) (layer' : ℕ),
    (levelsRec C S fuel objs layer).run s = .ok ((objs', layer'), s') →
    first ≤ layer → (∀ L, layer ≤ L → unitsAt s L = []) →
    (∀ c ∈ C.pool, c ∉ s.used → runStages C.sig C.anchor s first val (layer - first) c = 0) →
    (∀ c, c ∉ C.pool → runStages C.sig C.anchor s first val (layer - first) c = val c) →
    (∀ o ∈ objs, ObjOK C S (fun c => c ∉ C.pool ∨ c ∈ s.used) (runStages C.sig C.anchor s first val (layer - first)) o) →
    (∀ o ∈ objs.tail, o.isFn = true) →
    first ≤ layer' ∧ (∀ L, layer' ≤ L → unitsAt s' L = []) ∧
    (∀ c ∈ C.pool, c ∉ s'.used → runStages C.sig C.anchor s' first val (layer' - first) c = 0) ∧
    (∀ c, c ∉ C.pool → runStages C.sig C.anchor s' first val (layer' - first) c = val c) ∧
    (∀ o ∈ objs', ObjOK C S (fun c => c ∉ C.pool ∨ c ∈ s'.used) (runStages C.sig C.anchor s' first val (layer' - first)) o) ∧
    (∀ x < S, objsRun (runStages C.sig C.anchor s' first val (layer' - first)) objs' x =
      objsRun (runStages C.sig C.anchor s first val (layer - first)) objs x) ∧
    (∀ L, L < layer → unitsAt s' L = unitsAt s L) ∧
    (∀ L, layer ≤ L → L < layer' → ∃ (jl : List Job) (A' : ℕ → Prop), (jl.map (·.col)).Nodup ∧
      unitsAt s' L = jl.flatMap (·.us) ∧ ∀ j ∈ jl, j.col ∈ C.pool ∧ j.col ∈ s'.used ∧
        runStages C.sig C.anchor s' first val (L - first) j.col = 0 ∧
        (∀ u ∈ j.us, ∀ ch, ch ≠ j.col → u.down.lookup ch = none) ∧
        ∃ (z : Lin) (g : List Lin), evaluate C z g j.col CODE_EXP = .ok j.us ∧
          ZOK C S A' (runStages C.sig C.anchor s' first val (L - first)) z ∧ g.length = S ∧
          ∀ st < S, ZOK C S A' (runStages C.sig C.anchor s' first val (L - first)) (g.getD st default)) ∧
    (∃ l, s'.used = s.used ++ l)
  | 0, objs, layer, s, s', objs', layer', h, h1, h2, h3, h4, h5, _ => by
    have e : (levelsRec C S 0 objs layer).run s = .ok ((objs, layer), s) := rfl
    rw [e] at h
    cases h
    exact ⟨h1, h2, h3, h4, h5, fun _ _ => rfl, fun _ _ => rfl, fun L hL1 hL2 => absurd hL2 (by omega), [], by simp⟩
  | fuel + 1, objs, layer, s, s', objs', layer', h, h1, h2, h3, h4, h5, h6 => by
    simp only [levelsRec] at h
    split_ifs at h with hlen
    · rw [pure_run] at h
      cases h
      exact ⟨h1, h2, h3, h4, h5, fun _ _ => rfl, fun _ _ => rfl, fun L hL1 hL2 => absurd hL2 (by omega), [], by simp⟩
    · obtain ⟨⟨nw, jobs⟩, s1, hp1, h7⟩ := bind_run_ok _ _ _ _ _ h
      obtain ⟨last, s2, hp2, h8⟩ := bind_run_ok _ _ _ _ _ h7
      generalize hv : runStages C.sig C.anchor s first val (layer - first) = v at h3 h4 h5 ⊢
      obtain ⟨cols, τ, hl1, hu1, hlen1, hnd1, hfr1, hdn1, hjb1, hok1, htl1, hrn1, -, hpr1⟩ :=
        pairLevel_spec C S (fun c => c ∉ C.pool ∨ c ∈ s.used) v hpnd hpa hna hca hnexp (Or.inl hpn) (Or.inl hpc)
          (by rw [h4 _ hpn]; exact hname) (by rw [h4 _ hpc]; exact hconst)
          objs s s1 nw jobs hp1 (fun c hc => hc) h5 h6
      obtain ⟨hsl, hbelow, habove, hused2⟩ := placeJobs_facts C layer jobs s1 s2 last hp2
      have hAcols : ∀ c, (c ∉ C.pool ∨ c ∈ s.used) → c ∉ cols := by
        intro c hc hcc
        rcases hc with hc | hc
        · exact hc (hfr1 c hcc).1
        · exact (hfr1 c hcc).2 hc
      have hv2 : runStages C.sig C.anchor s2 first val (layer - first) = v := by
        rw [← hv]
        apply runStages_congr
        intro L hL1 hL2
        rw [hbelow L (by omega), unitsAt_congr s s1 hl1 L]
      obtain ⟨_, hlev⟩ := level_sem C.sig C.anchor first C val layer h1 jobs cols hlen1 s1 s2 s2 last hp2
        (fun L hL => by rw [unitsAt_congr s s1 hl1 L]; exact h2 L hL) (fun L _ => rfl) hnd1
        (fun c hc => by rw [hv2]; exact h3 c (hfr1 c hc).1 (hfr1 c hc).2) hdn1 τ
        (fun cu hcu w hw => hjb1 cu hcu w (fun c hc => by rw [hw c (hAcols c hc), hv2]))
      have hv3 : runStages C.sig C.anchor s2 first val (last + 1 - first) = upd v cols τ := by
        funext c
        rw [hlev c, hv2]
        rfl
      have hs2used : s2.used = s.used ++ cols := by rw [hused2, hu1]
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := levelsRec_spec C S first val hpnd hpa hpn hpc hna hca hnexp hname hconst
        fuel nw (last + 1) s2 s' objs' layer' h8 (by omega)
        (fun L hL => by rw [habove L (by omega), unitsAt_congr s s1 hl1 L]; exact h2 L (by omega))
        (fun c hc hcu => by
          rw [hv3]
          have hc1 : c ∉ cols := fun hcc => hcu (by rw [hs2used]; exact List.mem_append_right _ hcc)
          have hc2 : c ∉ s.used := fun hcs => hcu (by rw [hs2used]; exact List.mem_append_left _ hcs)
          simp only [upd, hc1, if_false]
          exact h3 c hc hc2)
        (fun c hc => by
          rw [hv3]
          have hc1 : c ∉ cols := fun hcc => hc (hfr1 c hcc).1
          simp only [upd, hc1, if_false]
          exact h4 c hc)
        (fun o ho => by
          rw [hv3]
          refine ObjOK.mono (hok1 o ho) (fun c hc => ?_) (fun c _ => rfl)
          rcases hc with hc | hc
          · rcases hc with hc | hc
            · exact Or.inl hc
            · exact Or.inr (by rw [hs2used]; exact List.mem_append_left _ hc)
          · exact Or.inr (by rw [hs2used]; exact List.mem_append_right _ hc))
        htl1
      obtain ⟨lu, hlu⟩ := r9
      refine ⟨r1, r2, r3, r4, r5, fun x hx => ?_, fun L hL => ?_, fun L hL1 hL2 => ?_, cols ++ lu, by
        rw [hlu, hs2used, List.append_assoc]⟩
      · rw [r6 x hx, hv3]
        exact hrn1 x hx
      · rw [r7 L (by omega), hbelow L hL, unitsAt_congr s s1 hl1 L]
      · by_cases hLl : L ≤ last
        · -- a layer of this level: the jobs placed in it
          have hp2' := hp2
          rw [placeJobs_eq] at hp2'
          obtain ⟨Ls, hLlen, hrange, _, hunits, _, _⟩ := placeJobsFrom_spec C jobs layer layer s1 s2 last hp2'
          have hJcols : (jobsOf Ls cols jobs).map (·.col) = cols := jobsOf_cols Ls cols jobs hLlen hlen1
          have hJnd : ((jobsOf Ls cols jobs).map (·.col)).Nodup := by rw [hJcols]; exact hnd1
          have hlayer : ∀ n, layer ≤ n → n ≤ last →
              unitsAt s' n = ((jobsOf Ls cols jobs).filter (fun j => decide (j.L = n))).flatMap (·.us) := by
            intro n hn1 hn2
            rw [r7 n (by omega), hunits n, unitsAt_congr s s1 hl1 n, h2 n hn1, List.nil_append]
            exact (jobsOf_filter_flatMap Ls cols jobs n hLlen hlen1).symm
          -- the state at layer L: as after the levels before, on every column no job of the earlier layers writes
          have hkeep : ∀ c, (∀ j ∈ jobsOf Ls cols jobs, j.L < L → j.col ≠ c) →
              runStages C.sig C.anchor s' first val (L - first) c = v c := by
            intro c hc
            have e : L - first = (layer - first) + (L - layer) := by omega
            rw [e, runStages_keep C.sig C.anchor s' first val (layer - first) c (L - layer)]
            · rw [← hv2]
              have hcg := runStages_congr C.sig C.anchor s' s2 first val (layer - first)
                (fun L'' _ hL'' => (r7 L'' (by omega)).symm)
              rw [hcg]
            · intro n hn1 hn2 u hu
              rw [hlayer (first + n) (by omega) (by omega)] at hu
              obtain ⟨j, hj, hju⟩ := List.mem_flatMap.mp hu
              have hj' := List.mem_filter.mp hj
              have hjL : j.L = first + n := by simpa using hj'.2
              exact hdn1 (j.col, j.us) (mem_jobsOf Ls cols jobs j hj'.1).2 u hju c
                (fun e' => hc j hj'.1 (by omega) e'.symm)
          refine ⟨(jobsOf Ls cols jobs).filter (fun j => decide (j.L = L)), fun c => c ∉ C.pool ∨ c ∈ s.used,
            List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hJnd, hlayer L hL1 hLl, ?_⟩
          intro j hj
          have hj' := List.mem_filter.mp hj
          have hjL : j.L = L := by simpa using hj'.2
          have hmem := (mem_jobsOf Ls cols jobs j hj'.1).2
          have hjcol : j.col ∈ cols := (List.of_mem_zip hmem).1
          obtain ⟨z, g, hev, hz, hgl, hg⟩ := hpr1 (j.col, j.us) hmem
          have hagree : ∀ c, (c ∉ C.pool ∨ c ∈ s.used) →
              runStages C.sig C.anchor s' first val (L - first) c = v c := by
            intro c hc
            apply hkeep c
            intro j' hj' _ e'
            exact hAcols c hc (e' ▸ (List.of_mem_zip (mem_jobsOf Ls cols jobs j' hj').2).1)
          refine ⟨(hfr1 j.col hjcol).1, by rw [hlu, hs2used]; simp [hjcol], ?_,
            fun u hu ch hch => hdn1 (j.col, j.us) hmem u hu ch hch, z, g, hev,
            ZOK.mono hz (fun c hc => hc) hagree, hgl, fun st hst => ZOK.mono (hg st hst) (fun c hc => hc) hagree⟩
          rw [hkeep j.col (fun j' hjm' hjl e' => by
            have := (List.inj_on_of_nodup_map hJnd) hjm' hj'.1 e'
            rw [this] at hjl
            omega)]
          exact h3 j.col (hfr1 j.col hjcol).1 (hfr1 j.col hjcol).2
        · exact r8 L (by omega) hL2

/-! ## Template A -/

theorem run_eq (P : ProgA) (cls : ℕ → String) (hW : 1 ≤ P.W) :
    P.run cls = (List.range (P.W - 1)).foldl (fun s i => P.step (P.W - 1 - i) s (cls (P.W - 1 - i)))
      (P.step P.W P.start (cls P.W)) := by
  unfold ProgA.run
  obtain ⟨k, hk⟩ : ∃ k, P.W = k + 1 := ⟨P.W - 1, by omega⟩
  rw [hk, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  have e1 : k + 1 - 1 = k := by omega
  have e2 : ∀ i, k + 1 - (i + 1) = k - i := fun i => by omega
  have e3 : ∀ i, k + 1 - 1 - i = k - i := fun i => by omega
  simp only [Nat.succ_eq_add_one, e1, e2, e3, Nat.sub_zero]

/-- the composite of the maps of the places W - 1, ..., 1 (aligned with List.range (W - 1)) is the fold of their transitions -/
theorem objsRun_funcs (v : ℕ → ℤ) (S : ℕ) (F : ℕ → ℕ → ℕ) (R : ℕ → Obj → Prop) :
    ∀ {xs : List ℕ} {funcs : List Obj}, List.Forall₂ R xs funcs →
    (∀ i ∈ xs, ∀ o, R i o → ∀ y < S, objMap v o y = F i y ∧ F i y < S) →
    ∀ y < S, objsRun v funcs y = xs.foldl (fun y i => F i y) y
  | _, _, .nil, _, y, _ => rfl
  | _, _, @List.Forall₂.cons _ _ _ i o xs funcs hio t, hR, y, hy => by
    obtain ⟨e1, e2⟩ := hR i (by simp) o hio y hy
    show objsRun v funcs (objMap v o y) = xs.foldl (fun y i => F i y) (F i y)
    rw [e1]
    exact objsRun_funcs v S F R t (fun i' hi' o' ho' => hR i' (by simp [hi']) o' ho') (F i y) e2

/-- **(M5, plan L4) Template A is right**: for a well-formed program, at a mark where it is called, with the reading's codes of a
class of every place (1 at the class's column, 0 at the other classes' columns), the pool at 0 and the name and the constant column at
1, the stages that `automatonUnits` makes, run in whole numbers, leave the end state of the automaton in the column of the final
state, and the labels are those of the end states. -/
theorem automaton_right (C : Ctx) (P : ProgA) (codes : ℕ → Codes) (first : ℕ) (z : Lin) (labels : List (Option String))
    (layer : ℕ) (s : BState) (hrun : (automatonUnits C P codes first).run BState.empty = .ok ((z, labels, layer), s))
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hpnd : C.pool.Nodup) (hpa : C.anchor ∉ C.pool) (hpn : C.nameCol ∉ C.pool) (hpc : C.constCol ∉ C.pool)
    (hcodes : ∀ q, 1 ≤ q → q ≤ P.W → (codes q).exp = CODE_EXP ∧ ((codes q).cols.map (·.2)).Nodup ∧
      ∀ e ∈ (codes q).cols, e.2 ≠ C.anchor ∧ e.2 ∉ C.pool)
    (hW : 1 ≤ P.W) (hS : P.start < P.S)
    (hwf : ∀ q, 1 ≤ q → q ≤ P.W → (P.cls q).Nodup ∧ ∀ st < P.S, ∀ nm ∈ P.cls q, P.step q st nm < P.S)
    (cls : ℕ → String) (hcls : ∀ q, 1 ≤ q → q ≤ P.W → cls q ∈ P.cls q) (val : ℕ → ℤ)
    (hval : ∀ q, 1 ≤ q → q ≤ P.W → ∀ nm ∈ P.cls q, ∀ col, (codes q).cols.lookup nm = some col →
      val col = if nm = cls q then 1 else 0)
    (hpool : ∀ c ∈ C.pool, val c = 0) (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) :
    labels = (List.range P.S).map P.outOf ∧
      (∀ c', c' ∉ C.pool → runStages C.sig C.anchor s first val (layer - first) c' = val c') ∧
      (∀ L, first ≤ L → L < layer → ∃ (jl : List Job) (A' : ℕ → Prop), (jl.map (·.col)).Nodup ∧
        unitsAt s L = jl.flatMap (·.us) ∧ ∀ j ∈ jl, j.col ∈ C.pool ∧ j.col ∈ s.used ∧
          runStages C.sig C.anchor s first val (L - first) j.col = 0 ∧
          (∀ u ∈ j.us, ∀ ch, ch ≠ j.col → u.down.lookup ch = none) ∧
          ∃ (z' : Lin) (g : List Lin), evaluate C z' g j.col CODE_EXP = .ok j.us ∧
            ZOK C P.S A' (runStages C.sig C.anchor s first val (L - first)) z' ∧ g.length = P.S ∧
            ∀ st < P.S, ZOK C P.S A' (runStages C.sig C.anchor s first val (L - first)) (g.getD st default)) ∧
      ∃ zc : ℕ, zc ≠ C.anchor ∧ z = Lin.stored zc CODE_EXP 0 ((P.S : ℤ) - 1) ∧
      runStages C.sig C.anchor s first val (layer - first) zc = P.run cls := by
  -- the place forms of place q at the codes of its class
  have hplace : ∀ q, 1 ≤ q → q ≤ P.W → ∀ f : List Lin,
      ((List.range P.S).mapM fun st => placeForms (codes q) (P.cls q) (fun nm => (P.step q st nm : ℤ))) = .ok f →
      f.length = P.S ∧ ∀ st < P.S, ZOK C P.S (fun c => c ∉ C.pool ∨ c ∈ ([] : List ℕ)) val (f.getD st default) ∧
        (f.getD st default).eval val = P.step q st (cls q) := by
    intro q hq1 hq2 f hf
    have h2 := mapM_ok _ _ _ hf
    refine ⟨by rw [← forall2_length h2]; simp, fun st hst => ?_⟩
    have hpf := forall2_getD 0 default h2 st (by simpa using hst)
    rw [getD_range P.S st hst] at hpf
    obtain ⟨hexp, hcnd, hcol⟩ := hcodes q hq1 hq2
    obtain ⟨hcnd', hstep⟩ := hwf q hq1 hq2
    exact placeForms_ZOK' C P.S _ (codes q) (P.cls q) _ _ hpf hcnd' hcnd hexp (fun e he => (hcol e he).1)
      (fun e he => Or.inl (hcol e he).2) (cls q) (hcls q hq1 hq2) val (hval q hq1 hq2)
      (by exact Int.natCast_nonneg _)
      (by show (P.step q st (cls q) : ℤ) < P.S; exact_mod_cast hstep st hst (cls q) (hcls q hq1 hq2))
  have hv0 : runStages C.sig C.anchor BState.empty first val (first - first) = val := by
    rw [Nat.sub_self]
    rfl
  -- the steps of automatonUnits: the forms of place W, the check of the start state, the maps of places W - 1 .. 1
  simp only [automatonUnits] at hrun
  split_ifs at hrun with hst
  · exact absurd hst (by omega)
  try simp only [pure_bind] at hrun
  obtain ⟨fW, s1, h1, h2⟩ := bind_run_ok _ _ _ _ _ hrun
  obtain ⟨hfW, rfl⟩ := liftE_run_ok _ _ _ _ h1
  obtain ⟨funcs, s2, h3, h4⟩ := bind_run_ok _ _ _ _ _ h2
  obtain ⟨hs2, hfuncs⟩ := mapM_run_spec _
    (fun i o => ∃ f, ((List.range P.S).mapM fun st => placeForms (codes (P.W - 1 - i)) (P.cls (P.W - 1 - i))
        (fun nm => (P.step (P.W - 1 - i) st nm : ℤ))) = .ok f ∧ o = Obj.lin f)
    (fun s s' => s' = s) (fun _ => rfl) (fun _ _ _ h12 h23 => h23.trans h12)
    (fun i s s' o hio => by
      obtain ⟨f, s1', e1, e2⟩ := bind_run_ok _ _ _ _ _ hio
      obtain ⟨ef, rfl⟩ := liftE_run_ok _ _ _ _ e1
      rw [pure_run] at e2
      cases e2
      exact ⟨rfl, f, ef, rfl⟩)
    (List.range (P.W - 1)) _ _ funcs h3
  subst hs2
  obtain ⟨⟨objs, layer0⟩, s4, h7, h8⟩ := bind_run_ok _ _ _ _ _ h4
  -- the initial objects are readable, and their composite is the run of the automaton
  obtain ⟨hfWl, hfWz⟩ := hplace P.W hW (le_refl _) fW hfW
  have hfunc_ok : ∀ o ∈ funcs, ObjOK C P.S (fun c => c ∉ C.pool ∨ c ∈ ([] : List ℕ)) val o ∧ o.isFn = true := by
    intro o ho
    obtain ⟨i, hi, f, hf, rfl⟩ := forall2_mem_right hfuncs o ho
    have hi' : i < P.W - 1 := List.mem_range.mp hi
    obtain ⟨hfl, hfz⟩ := hplace (P.W - 1 - i) (by omega) (by omega) f hf
    exact ⟨⟨hfl, fun st hst => (hfz st hst).1⟩, rfl⟩
  have hinit : objsRun val (Obj.stateLin (fW.getD P.start default) :: funcs) 0 = P.run cls := by
    show objsRun val funcs (((fW.getD P.start default).eval val).toNat) = P.run cls
    rw [(hfWz P.start hS).2, Int.toNat_natCast, run_eq P cls hW]
    apply objsRun_funcs val P.S (fun i y => P.step (P.W - 1 - i) y (cls (P.W - 1 - i))) _ hfuncs
    · intro i hi o ho y hy
      obtain ⟨f, hf, rfl⟩ := ho
      have hi' : i < P.W - 1 := List.mem_range.mp hi
      obtain ⟨_, hfz⟩ := hplace (P.W - 1 - i) (by omega) (by omega) f hf
      refine ⟨?_, (hwf (P.W - 1 - i) (by omega) (by omega)).2 y hy (cls (P.W - 1 - i)) (hcls _ (by omega) (by omega))⟩
      show ((f.getD y default).eval val).toNat = _
      rw [(hfz y hy).2, Int.toNat_natCast]
    · exact (hwf P.W hW (le_refl _)).2 P.start hS (cls P.W) (hcls P.W hW (le_refl _))
  -- the levels
  obtain ⟨r1, r2, r3, r4, r5, r6, -, r8, -⟩ := levelsRec_spec C P.S first val hpnd hpa hpn hpc hna hca hnexp hname hconst
    (P.W + 1) (Obj.stateLin (fW.getD P.start default) :: funcs) first BState.empty s4 objs layer0 h7 (le_refl _)
    (fun L _ => rfl)
    (fun c hc _ => by rw [hv0]; exact hpool c hc)
    (fun c _ => by rw [hv0])
    (fun o ho => by
      rw [hv0]
      rcases List.mem_cons.mp ho with rfl | ho
      · exact (hfWz P.start hS).1
      · exact (hfunc_ok o ho).1)
    (fun o ho => (hfunc_ok o ho).2)
  have hfin : ∀ x < P.S, objsRun (runStages C.sig C.anchor s4 first val (layer0 - first)) objs x = P.run cls := by
    intro x hx
    rw [r6 x hx, hv0]
    show objsRun val funcs (objMap val (Obj.stateLin (fW.getD P.start default)) x) = P.run cls
    exact hinit
  have hS0 : 0 < P.S := by omega
  generalize hv4 : runStages C.sig C.anchor s4 first val (layer0 - first) = v4 at r3 r4 r5 hfin
  -- the end: the last object
  try simp only at h8
  split at h8
  · -- W = 1: the state is still a place form; one more evaluation stores it
    rename_i z'
    have hz' : ZOK C P.S (fun c => c ∉ C.pool ∨ c ∈ s4.used) v4 z' := r5 (Obj.stateLin z') (by simp)
    have hrun' := hfin 0 hS0
    obtain ⟨got, s5, e1, e2⟩ := bind_run_ok _ _ _ _ _ h8
    obtain ⟨col, rfl, hcp, hcu, rfl⟩ := take1_run_ok C s4 s5 got e1
    try simp only [List.getD_cons_zero] at e2
    obtain ⟨us, s6, e3, e4⟩ := bind_run_ok _ _ _ _ _ e2
    obtain ⟨hev, rfl⟩ := liftE_run_ok _ _ _ _ e3
    obtain ⟨last, s7, e5, e6⟩ := bind_run_ok _ _ _ _ _ e4
    obtain ⟨z'', s8, e7, e8⟩ := bind_run_ok _ _ _ _ _ e6
    obtain ⟨rfl, hu8, hl8⟩ := storedB_run_ok _ _ _ _ _ _ e7
    obtain ⟨hsl, hbelow, habove, hused7⟩ := placeJobs_facts C layer0 [us] _ s7 last e5
    have hv8 : runStages C.sig C.anchor s8 first val (layer0 - first) = v4 := by
      rw [← hv4]
      apply runStages_congr
      intro L hL1 hL2
      rw [unitsAt_congr s7 s8 hl8 L, hbelow L (by omega)]
      rfl
    have hcolA : ∀ c, (c ∉ C.pool ∨ c ∈ s4.used) → c ≠ col := by
      intro c hc e
      subst e
      rcases hc with hc | hc
      · exact hc hcp
      · exact hcu hc
    have htab : ∀ k < P.S, (((List.range P.S).map fun (s : ℕ) => Lin.ofConst (s : ℤ)).getD k default) = Lin.ofConst (k : ℤ) :=
      fun k hk => getD_range_map P.S _ _ k hk
    have hk : (z'.eval v4).toNat < P.S := by have := hz'.lt; have := hz'.nonneg; omega
    obtain ⟨_, hlev⟩ := level_sem C.sig C.anchor first C val layer0 r1 [us] [col] rfl _ s7 s8 last e5
      (fun L hL => r2 L hL) (fun L _ => unitsAt_congr s7 s8 hl8 L) (List.nodup_singleton col)
      (fun c hc => by
        rw [List.mem_singleton] at hc
        subst hc
        rw [hv8]
        exact r3 c hcp hcu)
      (fun cu hcu' u hu ch hch => by
        rw [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hcu'
        subst hcu'
        exact evaluate_down' C z' _ col CODE_EXP us hev u hu ch hch)
      (fun _ => z'.eval v4)
      (fun cu hcu' w hw => by
        rw [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hcu'
        subst hcu'
        have hwv : ∀ c, (c ∉ C.pool ∨ c ∈ s4.used) → w c = v4 c := fun c hc => by
          rw [hw c (by simpa using hcolA c hc), hv8]
        have hze : z'.eval w = z'.eval v4 := Lin.eval_congr z' w v4 (fun e he => hwv e.1 (hz'.cols e he))
        obtain ⟨bz, hbz1, hbz2⟩ := hz'.hi
        have hn4 : v4 C.nameCol = 1 := by rw [r4 _ hpn]; exact hname
        have hc4 : v4 C.constCol = 1 := by rw [r4 _ hpc]; exact hconst
        show (us.map fun u => SUnit.contrib C.sig C.anchor u w col).sum = ((z'.eval v4 : ℤ) : ℚ) * pow2 CODE_EXP
        rw [evaluate_sum C z' _ col us hev w hna hca hnexp (by rw [hwv _ (Or.inl hpn)]; exact hn4)
          (by rw [hwv _ (Or.inl hpc)]; exact hc4) hz'.form
          (fun L hL => by
            obtain ⟨k, _, rfl⟩ := List.mem_map.mp hL
            exact FormOK.ofConst C _)
          ⟨by rw [hze]; exact hz'.nonneg, by rw [hze, hbz1]; exact hbz2⟩, hze, htab _ hk, Lin.eval_ofConst,
          Int.toNat_of_nonneg hz'.nonneg])
    have hcol' : runStages C.sig C.anchor s8 first val (last + 1 - first) col = z'.eval v4 := by
      rw [hlev col, if_pos (List.mem_singleton_self col)]
    have e0 : objsRun v4 [Obj.stateLin z'] 0 = (z'.eval v4).toNat := rfl
    have hfinal : runStages C.sig C.anchor s8 first val (last + 1 - first) col = (P.run cls : ℤ) := by
      rw [hcol', ← hrun', e0, Int.toNat_of_nonneg hz'.nonneg]
    have hnp : ∀ c', c' ∉ C.pool → runStages C.sig C.anchor s8 first val (last + 1 - first) c' = val c' := by
      intro c' hc'
      have hne : c' ∉ [col] := by
        rw [List.mem_singleton]
        intro e
        exact hc' (e ▸ hcp)
      rw [hlev c', if_neg hne, hv8, r4 c' hc']
    -- the layers: those of the levels, then the one of the last evaluation
    have hus8 : s8.used = s4.used ++ [col] := by rw [hu8, hused7]
    have hlay8 : ∀ L, first ≤ L → L < last + 1 → ∃ (jl : List Job) (A' : ℕ → Prop), (jl.map (·.col)).Nodup ∧
        unitsAt s8 L = jl.flatMap (·.us) ∧ ∀ j ∈ jl, j.col ∈ C.pool ∧ j.col ∈ s8.used ∧
          runStages C.sig C.anchor s8 first val (L - first) j.col = 0 ∧
          (∀ u ∈ j.us, ∀ ch, ch ≠ j.col → u.down.lookup ch = none) ∧
          ∃ (z'' : Lin) (g : List Lin), evaluate C z'' g j.col CODE_EXP = .ok j.us ∧
            ZOK C P.S A' (runStages C.sig C.anchor s8 first val (L - first)) z'' ∧ g.length = P.S ∧
            ∀ st < P.S, ZOK C P.S A' (runStages C.sig C.anchor s8 first val (L - first)) (g.getD st default) := by
      intro L hL1 hL2
      by_cases hL0 : L < layer0
      · obtain ⟨jl, A', j1, j2, j3⟩ := r8 L hL1 hL0
        have hu8 : unitsAt s8 L = unitsAt s4 L := by
          rw [unitsAt_congr s7 s8 hl8 L, hbelow L hL0]
          rfl
        have hrs : runStages C.sig C.anchor s8 first val (L - first) = runStages C.sig C.anchor s4 first val (L - first) := by
          apply runStages_congr
          intro L'' _ hL''
          rw [unitsAt_congr s7 s8 hl8 L'', hbelow L'' (by omega)]
          rfl
        refine ⟨jl, A', j1, by rw [hu8]; exact j2, fun j hj => ?_⟩
        obtain ⟨p1, p2, p3⟩ := j3 j hj
        refine ⟨p1, by rw [hus8]; exact List.mem_append_left _ p2, ?_⟩
        rw [hrs]
        exact p3
      · have e5' := e5
        rw [placeJobs_eq] at e5'
        obtain ⟨Ls, hLlen, _, _, hunits, _, _⟩ := placeJobsFrom_spec C [us] layer0 layer0 _ s7 last e5'
        have hJcols : (jobsOf Ls [col] [us]).map (·.col) = [col] := jobsOf_cols Ls [col] [us] hLlen rfl
        have hJnd : ((jobsOf Ls [col] [us]).map (·.col)).Nodup := by rw [hJcols]; exact List.nodup_singleton col
        have hlayer : ∀ n, layer0 ≤ n →
            unitsAt s8 n = ((jobsOf Ls [col] [us]).filter (fun j => decide (j.L = n))).flatMap (·.us) := by
          intro n hn1
          rw [unitsAt_congr s7 s8 hl8 n, hunits n]
          change unitsAt s4 n ++ _ = _
          rw [r2 n hn1, List.nil_append]
          exact (jobsOf_filter_flatMap Ls [col] [us] n hLlen rfl).symm
        have hkeep : ∀ c, (∀ j ∈ jobsOf Ls [col] [us], j.L < L → j.col ≠ c) →
            runStages C.sig C.anchor s8 first val (L - first) c = v4 c := by
          intro c hc
          have e : L - first = (layer0 - first) + (L - layer0) := by omega
          rw [e, runStages_keep C.sig C.anchor s8 first val (layer0 - first) c (L - layer0), hv8]
          intro n hn1 hn2 u hu
          rw [hlayer (first + n) (by omega)] at hu
          obtain ⟨j, hj, hju⟩ := List.mem_flatMap.mp hu
          have hj' := List.mem_filter.mp hj
          have hjL : j.L = first + n := by simpa using hj'.2
          have hmem := (mem_jobsOf Ls [col] [us] j hj'.1).2
          rw [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hmem
          have hjc : j.col = col := congrArg Prod.fst hmem
          have hju' : j.us = us := congrArg Prod.snd hmem
          rw [hju'] at hju
          exact evaluate_down' C z' _ col CODE_EXP us hev u hju c
            (fun e' => hc j hj'.1 (by omega) (by rw [hjc, e']))
        refine ⟨(jobsOf Ls [col] [us]).filter (fun j => decide (j.L = L)), fun c => c ∉ C.pool ∨ c ∈ s4.used,
          List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hJnd, hlayer L (by omega), ?_⟩
        intro j hj
        have hj' := List.mem_filter.mp hj
        have hjL : j.L = L := by simpa using hj'.2
        have hmem := (mem_jobsOf Ls [col] [us] j hj'.1).2
        rw [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hmem
        have hjc : j.col = col := congrArg Prod.fst hmem
        have hju' : j.us = us := congrArg Prod.snd hmem
        have hagree : ∀ c, (c ∉ C.pool ∨ c ∈ s4.used) → runStages C.sig C.anchor s8 first val (L - first) c = v4 c := by
          intro c hc
          apply hkeep c
          intro j'' hj'' _ e'
          have hmem'' := (mem_jobsOf Ls [col] [us] j'' hj'').2
          rw [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hmem''
          have : j''.col = col := congrArg Prod.fst hmem''
          exact hcolA c hc (by rw [← e', this])
        refine ⟨by rw [hjc]; exact hcp, by rw [hus8, hjc]; simp, ?_, ?_, z',
          ((List.range P.S).map fun (s : ℕ) => Lin.ofConst (s : ℤ)), ?_, ZOK.mono hz' (fun c hc => hc) hagree,
          by simp, fun st hst => ?_⟩
        · rw [hkeep j.col (fun j' hjm' hjl e' => by
            have := (List.inj_on_of_nodup_map hJnd) hjm' hj'.1 e'
            rw [this] at hjl
            omega), hjc]
          exact r3 col hcp hcu
        · intro u hu ch hch
          rw [hju'] at hu
          rw [hjc] at hch
          exact evaluate_down' C z' _ col CODE_EXP us hev u hu ch hch
        · rw [hjc, hju']
          exact hev
        · rw [htab st hst]
          exact zok_const C P.S _ _ st hst
    rw [pure_run] at e8
    cases e8
    exact ⟨rfl, hnp, hlay8, col, fun e => hpa (e ▸ hcp), rfl, hfinal⟩
  · -- the last object is the stored state
    rename_i z'
    obtain ⟨hz', zc, rfl⟩ := r5 (Obj.state z') (by simp)
    have hzc : zc ≠ C.anchor := (hz'.form.1 (zc, 1, CODE_EXP) (by rw [terms_stored]; simp)).2
    have hnp : ∀ c', c' ∉ C.pool → runStages C.sig C.anchor s4 first val (layer0 - first) c' = val c' := by
      intro c' hc'
      rw [hv4]
      exact r4 c' hc'
    rw [pure_run] at h8
    cases h8
    refine ⟨rfl, hnp, r8, zc, hzc, rfl, ?_⟩
    have hrun' := hfin 0 hS0
    rw [hv4]
    have e0 : objsRun v4 [Obj.state (Lin.stored zc CODE_EXP 0 ((P.S : ℤ) - 1))] 0 = (v4 zc).toNat := by
      show ((Lin.stored zc CODE_EXP 0 ((P.S : ℤ) - 1)).eval v4).toNat = _
      rw [Lin.eval_stored]
    have hnn : 0 ≤ v4 zc := by
      have := hz'.nonneg
      rwa [Lin.eval_stored] at this
    rw [← hrun', e0, Int.toNat_of_nonneg hnn]
  · -- any other end: the compiler refuses
    rw [throw_run] at h8
    cases h8

end VC
