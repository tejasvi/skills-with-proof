/-
VC.EvalSum: lemma M3a, the evaluation of a table at an integer is right in whole numbers.  The units that `evaluate` (VC.Compile)
makes add exactly g(z) 2^-14 into the output column at a mark (in the integer meaning of VC.IntSem), for every assignment of whole
numbers to the columns under which z lies in [0, zh], when the called program's name column and the constant column hold 1 (so that
the name veto adds 0).  The core is VC.ramp_identity.
-/
import VC.LinFacts
import VC.TemplateA

namespace VC

/-! ### small facts -/

theorem pow2_pos (e : ℤ) : 0 < pow2 e := by
  unfold pow2
  split_ifs <;> positivity

theorem pow2_ne (e : ℤ) : pow2 e ≠ 0 := (pow2_pos e).ne'

theorem bind_ok {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

/-- a list mapped by an Except function: every element and its image -/
theorem mapM_ok {α β ε : Type} (f : α → Except ε β) : ∀ (xs : List α) (ys : List β), xs.mapM f = .ok ys →
    List.Forall₂ (fun x y => f x = .ok y) xs ys
  | [], ys, h => by
    rw [List.mapM_nil] at h
    cases h
    exact List.Forall₂.nil
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h2⟩ := bind_ok h
    obtain ⟨ys', hys, h3⟩ := bind_ok h2
    cases h3
    exact List.Forall₂.cons hy (mapM_ok f xs ys' hys)

theorem sum_forall2 {α β : Type} {R : α → β → Prop} (F : α → ℚ) (G : β → ℚ) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → (∀ x ∈ xs, ∀ y, R x y → G y = F x) →
      (ys.map G).sum = (xs.map F).sum
  | _, _, .nil, _ => rfl
  | _, _, @List.Forall₂.cons _ _ _ a b _ _ h t, hFG => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hFG a (by simp) b h,
      sum_forall2 F G t (fun x hx y hxy => hFG x (by simp [hx]) y hxy)]

theorem sum_flatten_map {β : Type} (G : β → ℚ) (rs : List (List β)) :
    (rs.flatten.map G).sum = (rs.map fun r => (r.map G).sum).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.flatten_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- split8 adds up -/
theorem split8Aux_sum : ∀ (f : ℕ) (n : ℤ), n.natAbs < f → (split8Aux f n).sum = n
  | 0, n, h => by omega
  | f + 1, n, h => by
    by_cases hn : n = 0
    · subst hn
      simp [split8Aux]
    · rw [split8Aux, if_neg hn]
      dsimp only
      rw [List.sum_cons]
      have ha0 : n.natAbs ≠ 0 := by omega
      have hpow : 2 ^ ((Nat.log2 n.natAbs + 1) - 8) ≤ n.natAbs :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.log2_self_le ha0)
      have h1 : 1 ≤ n.natAbs / 2 ^ ((Nat.log2 n.natAbs + 1) - 8) := (Nat.one_le_div_iff (by positivity)).mpr hpow
      have h2 : 1 ≤ 2 ^ ((Nat.log2 n.natAbs + 1) - 8) := Nat.one_le_two_pow
      have htop2 := Nat.div_mul_le_self n.natAbs (2 ^ ((Nat.log2 n.natAbs + 1) - 8))
      have htop1 : 1 ≤ n.natAbs / 2 ^ ((Nat.log2 n.natAbs + 1) - 8) * 2 ^ ((Nat.log2 n.natAbs + 1) - 8) := by nlinarith
      generalize n.natAbs / 2 ^ ((Nat.log2 n.natAbs + 1) - 8) * 2 ^ ((Nat.log2 n.natAbs + 1) - 8) = top at htop1 htop2 ⊢
      rcases lt_or_ge n 0 with hneg | hpos
      · simp only [if_pos hneg]
        rw [split8Aux_sum f _ (by omega)]
        ring
      · simp only [if_neg (show ¬ n < 0 by omega)]
        rw [split8Aux_sum f _ (by omega)]
        ring

theorem split8_sum (n : ℤ) : (split8 n).sum = n := split8Aux_sum _ n (by omega)

/-! ### one unit -/

/-- the normalised entry of column c at a mark: 2^sig at the anchor, val c 2^(sig-14) at any other column -/
def hN (C : Ctx) (val : ℕ → ℤ) (c : ℕ) : ℚ := if c = C.anchor then pow2 C.sig else (val c : ℚ) * pow2 ((C.sig : ℤ) - 14)

theorem sum_map_cast (l : List (ℕ × ℤ × ℤ)) (val : ℕ → ℤ) (scale : ℚ) :
    (l.map fun e => scale * ((e.2.1 * val e.1 : ℤ) : ℚ)).sum = scale * (evalTerms l val : ℚ) := by
  induction l with
  | nil => simp [evalTerms]
  | cons e l ih => rw [List.map_cons, List.sum_cons, ih, evalTerms_cons]; push_cast; ring

/-- the weights of a form against the normalised row give scale times its terms' value -/
theorem weights_sum (C : Ctx) (val : ℕ → ℤ) (L : Lin) (scale : ℚ)
    (hL : ∀ e ∈ L.terms, e.2.2 = CODE_EXP ∧ e.1 ≠ C.anchor) :
    ((L.weights scale C.sig).1.map fun e => e.2 * hN C val e.1).sum = scale * (evalTerms L.terms val : ℚ) := by
  unfold Lin.weights
  rw [List.map_map]
  have key : ∀ e ∈ L.terms.filter (fun e => e.2.1 ≠ 0),
      ((fun e : ℕ × ℚ => e.2 * hN C val e.1) ∘ (fun e : ℕ × ℤ × ℤ => (e.1, scale * (e.2.1 : ℚ) / pow2 (e.2.2 + C.sig)))) e =
        scale * ((e.2.1 * val e.1 : ℤ) : ℚ) := by
    intro e he
    have he' := hL e (List.mem_of_mem_filter he)
    simp only [Function.comp, hN, if_neg he'.2, he'.1, CODE_EXP]
    have hp : pow2 ((-14 : ℤ) + (C.sig : ℤ)) = pow2 ((C.sig : ℤ) - 14) := by
      rw [show (-14 : ℤ) + (C.sig : ℤ) = (C.sig : ℤ) - 14 by ring]
    rw [hp]
    have := pow2_ne ((C.sig : ℤ) - 14)
    field_simp
    push_cast
    ring
  rw [List.map_congr_left key, sum_map_cast, evalTerms_filter]

theorem weights_keys (C : Ctx) (L : Lin) (scale : ℚ) (hL : ∀ e ∈ L.terms, e.2.2 = CODE_EXP ∧ e.1 ≠ C.anchor) :
    C.anchor ∉ (L.weights scale C.sig).1.map (·.1) := by
  unfold Lin.weights
  rw [List.map_map]
  intro hm
  rw [List.mem_map] at hm
  obtain ⟨e, he, hea⟩ := hm
  exact (hL e (List.mem_of_mem_filter he)).2 hea

theorem weights_anchor (C : Ctx) (val : ℕ → ℤ) (L : Lin) (scale : ℚ) :
    (L.weights scale C.sig).2 * hN C val C.anchor = scale * (L.const : ℚ) := by
  unfold Lin.weights hN
  simp only [if_true]
  have := pow2_ne (C.sig : ℤ)
  field_simp

theorem addAt_sum (C : Ctx) (val : ℕ → ℤ) (l : List (ℕ × ℚ)) (c : ℕ) (a : ℚ) (hc : c ∉ l.map (·.1)) :
    ((addAt l c a).map fun e => e.2 * hN C val e.1).sum = (l.map fun e => e.2 * hN C val e.1).sum + a * hN C val c := by
  unfold addAt
  split_ifs with ha hany
  · rw [ha, zero_mul, add_zero]
  · exfalso
    apply hc
    rw [List.any_eq_true] at hany
    obtain ⟨e, he, hec⟩ := hany
    exact List.mem_map.mpr ⟨e, he, by simpa using hec⟩
  · rw [List.map_append, List.sum_append]
    simp

/-- the rows of a unit that `mkUnit` makes, at a mark where the program is called: the gate is 128 times the gate form, the up
value is the up form, the down column is the given one -/
theorem mkUnit_rows (C : Ctx) (val : ℕ → ℤ) (gL uL : Lin) (down : List (ℕ × ℚ)) (u : SUnit)
    (hu : mkUnit C gL uL down = .ok u)
    (hg : ∀ e ∈ gL.terms, e.2.2 = CODE_EXP ∧ e.1 ≠ C.anchor) (hup : ∀ e ∈ uL.terms, e.2.2 = CODE_EXP ∧ e.1 ≠ C.anchor)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) :
    (u.gate.map fun e => e.2 * hN C val e.1).sum = 128 * (gL.eval val : ℚ) ∧
    (u.up.map fun e => e.2 * hN C val e.1).sum = (uL.eval val : ℚ) ∧ u.down = down := by
  unfold mkUnit at hu
  simp only at hu
  -- the refusing branches end in `.error _ = .ok u`; split_ifs may close them itself, so every split is followed by a try
  split_ifs at hu <;> try (cases hu; done)
  split at hu <;> try (cases hu; done)
  try simp only at hu
  split at hu <;> try (cases hu; done)
  cases hu
  have e1 : hN C val C.nameCol = hN C val C.constCol := by
    unfold hN
    rw [if_neg hna, if_neg hca, hname, hconst]
  refine ⟨?_, ?_, rfl⟩
  · simp only [vetoGate, baseRows, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [addAt_sum C val _ _ _ (weights_keys C gL 128 hg), weights_sum C val gL 128 hg, weights_anchor, e1, hnexp]
    unfold Lin.eval
    push_cast
    ring
  · simp only [baseRows]
    rw [addAt_sum C val _ _ _ (weights_keys C uL 1 hup), weights_sum C val uL 1 hup, weights_anchor]
    unfold Lin.eval
    push_cast
    ring

/-- what one unit adds at a mark where the program is called: down entry times max(128 g, 0) times u -/
theorem contrib_mkUnit (C : Ctx) (val : ℕ → ℤ) (gL uL : Lin) (down : List (ℕ × ℚ)) (u : SUnit)
    (hu : mkUnit C gL uL down = .ok u)
    (hg : ∀ e ∈ gL.terms, e.2.2 = CODE_EXP ∧ e.1 ≠ C.anchor) (hup : ∀ e ∈ uL.terms, e.2.2 = CODE_EXP ∧ e.1 ≠ C.anchor)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) (ch : ℕ) :
    SUnit.contrib C.sig C.anchor u val ch = ((down.lookup ch).getD 0) * max (128 * (gL.eval val : ℚ)) 0 * (uL.eval val : ℚ) := by
  obtain ⟨h1, h2, h3⟩ := mkUnit_rows C val gL uL down u hu hg hup hna hca hnexp hname hconst
  show ((u.down.lookup ch).getD 0) * max ((u.gate.map fun e => e.2 * hN C val e.1).sum) 0 *
    ((u.up.map fun e => e.2 * hN C val e.1).sum) = _
  rw [h1, h2, h3]

/-! ### the forms of an evaluation -/

/-- the forms the gates read: every term at scale 2^-14, none on the anchor, distinct columns -/
def FormOK (C : Ctx) (L : Lin) : Prop := (∀ e ∈ L.terms, e.2.2 = CODE_EXP ∧ e.1 ≠ C.anchor) ∧ L.WF

/-- every term of a merged list comes from one of the two lists, with its column and exponent -/
theorem mergeTerms_mem (u : List (ℕ × ℤ × ℤ)) : ∀ (t : List (ℕ × ℤ × ℤ)) (e : ℕ × ℤ × ℤ), e ∈ Lin.mergeTerms t u →
    (∃ f ∈ t, e.1 = f.1 ∧ e.2.2 = f.2.2) ∨ (∃ f ∈ u, e.1 = f.1 ∧ e.2.2 = f.2.2) := by
  induction u with
  | nil => intro t e he; exact Or.inl ⟨e, he, rfl, rfl⟩
  | cons a u ih =>
    intro t e he
    have hm : Lin.mergeTerms t (a :: u) = Lin.mergeTerms
        (if t.any (·.1 == a.1) then t.map (fun f => if f.1 == a.1 then (f.1, f.2.1 + a.2.1, f.2.2) else f) else t ++ [a]) u := rfl
    rw [hm] at he
    rcases ih _ e he with ⟨f, hf, h1, h2⟩ | ⟨f, hf, h1, h2⟩
    · split_ifs at hf
      · rw [List.mem_map] at hf
        obtain ⟨g, hg, hgf⟩ := hf
        left
        refine ⟨g, hg, ?_, ?_⟩
        · rw [h1, ← hgf]
          split_ifs
          · rfl
          · rfl
        · rw [h2, ← hgf]
          split_ifs
          · rfl
          · rfl
      · rw [List.mem_append] at hf
        rcases hf with hf | hf
        · exact Or.inl ⟨f, hf, h1, h2⟩
        · simp only [List.mem_singleton] at hf
          subst hf
          exact Or.inr ⟨f, by simp, h1, h2⟩
    · exact Or.inr ⟨f, by simp [hf], h1, h2⟩

theorem make_terms_mem {c : ℤ} {t : List (ℕ × ℤ × ℤ)} {lo hi : Option ℤ} {vs : Option (List ℤ)} {e : ℕ × ℤ × ℤ}
    (he : e ∈ (Lin.make c t lo hi vs).terms) : e ∈ t := by
  unfold Lin.make at he
  simp only at he
  split at he
  · exact List.mem_of_mem_filter he
  · exact List.mem_of_mem_filter he

theorem FormOK.plus {C : Ctx} {L M : Lin} (hL : FormOK C L) (hM : FormOK C M) : FormOK C (L.plus M) := by
  refine ⟨?_, Lin.wf_plus L M hL.2⟩
  intro e he
  unfold Lin.plus at he
  simp only at he
  have he' := List.mem_of_mem_filter (make_terms_mem he)
  rcases mergeTerms_mem M.terms L.terms e he' with ⟨f, hf, h1, h2⟩ | ⟨f, hf, h1, h2⟩
  · exact ⟨by rw [h2]; exact (hL.1 f hf).1, by rw [h1]; exact (hL.1 f hf).2⟩
  · exact ⟨by rw [h2]; exact (hM.1 f hf).1, by rw [h1]; exact (hM.1 f hf).2⟩

theorem FormOK.ofConst (C : Ctx) (c : ℤ) : FormOK C (Lin.ofConst c) := by
  refine ⟨?_, Lin.wf_ofConst c⟩
  intro e he
  unfold Lin.ofConst at he
  have := make_terms_mem he
  simp at this

theorem FormOK.scaled {C : Ctx} {L : Lin} (hL : FormOK C L) (a : ℤ) : FormOK C (L.scaled a) := by
  refine ⟨?_, Lin.wf_scaled L hL.2 a⟩
  intro e he
  have key : ∀ (lo hi : Option ℤ) (vs : Option (List ℤ)),
      e ∈ (Lin.make (L.const * a) (L.terms.map fun e => (e.1, e.2.1 * a, e.2.2)) lo hi vs).terms →
      e.2.2 = CODE_EXP ∧ e.1 ≠ C.anchor := by
    intro lo hi vs h
    have h' := make_terms_mem h
    rw [List.mem_map] at h'
    obtain ⟨f, hf, rfl⟩ := h'
    exact hL.1 f hf
  unfold Lin.scaled at he
  simp only at he
  split at he
  · exact key _ _ _ he
  · split_ifs at he
    · exact key _ _ _ he
    · exact key _ _ _ he
  · exact key _ _ _ he

theorem default_terms : (default : Lin).terms = [] := rfl

/-- (named so that `default` inside the namespace FormOK still means the default form) -/
theorem FormOK.ofDefault (C : Ctx) : FormOK C (default : Lin) := by
  refine ⟨?_, ?_⟩
  · intro e he
    rw [default_terms] at he
    cases he
  · unfold Lin.WF
    rw [default_terms]
    simp

theorem FormOK.getD {C : Ctx} {table : List Lin} (h : ∀ L ∈ table, FormOK C L) (i : ℕ) :
    FormOK C (table.getD i (default : Lin)) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : table[i]? with
  | none => exact FormOK.ofDefault C
  | some L => exact h L (List.mem_of_getElem? hi)

/-! ### lists of units with one gate -/

theorem lookup_single (c : ℕ) (x : ℚ) : ([(c, x)].lookup c).getD 0 = x := by
  simp [List.lookup]

theorem cast_list_sum (l : List ℤ) : ((l.sum : ℤ) : ℚ) = (l.map fun (x : ℤ) => ((x : ℤ) : ℚ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.sum_cons, ih]

theorem list_range_sum (f : ℕ → ℚ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- units with one gate form and several up forms, all with the down column [(outCol, w)] -/
theorem sum_units_ups (C : Ctx) (val : ℕ → ℤ) (gL : Lin) (ups : List Lin) (outCol : ℕ) (w : ℚ) (us : List SUnit)
    (h : List.Forall₂ (fun p u => mkUnit C gL p [(outCol, w)] = .ok u) ups us) (hg : FormOK C gL)
    (hups : ∀ p ∈ ups, FormOK C p)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) :
    (us.map fun u => SUnit.contrib C.sig C.anchor u val outCol).sum =
      w * max (128 * (gL.eval val : ℚ)) 0 * (ups.map fun p => (p.eval val : ℚ)).sum := by
  have key : (us.map fun u => SUnit.contrib C.sig C.anchor u val outCol).sum =
      (ups.map fun p => w * max (128 * (gL.eval val : ℚ)) 0 * (p.eval val : ℚ)).sum := by
    apply sum_forall2 _ _ h
    intro p hp u hpu
    rw [contrib_mkUnit C val gL p _ u hpu hg.1 (hups p hp).1 hna hca hnexp hname hconst outCol, lookup_single]
  rw [key, List.sum_map_mul_left]

/-- units with one gate form, up = 1, and the down entries w * part -/
theorem sum_units_parts (C : Ctx) (val : ℕ → ℤ) (gL : Lin) (parts : List ℤ) (outCol : ℕ) (w : ℚ) (us : List SUnit)
    (h : List.Forall₂ (fun (part : ℤ) u => mkUnit C gL (Lin.ofConst 1) [(outCol, w * (part : ℚ))] = .ok u) parts us)
    (hg : FormOK C gL)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) :
    (us.map fun u => SUnit.contrib C.sig C.anchor u val outCol).sum =
      w * max (128 * (gL.eval val : ℚ)) 0 * ((parts.sum : ℤ) : ℚ) := by
  have key : (us.map fun u => SUnit.contrib C.sig C.anchor u val outCol).sum =
      (parts.map fun (part : ℤ) => w * max (128 * (gL.eval val : ℚ)) 0 * ((part : ℤ) : ℚ)).sum := by
    apply sum_forall2 _ _ h
    intro part _ u hpu
    rw [contrib_mkUnit C val gL (Lin.ofConst 1) _ u hpu hg.1 (FormOK.ofConst C 1).1 hna hca hnexp hname hconst outCol,
      lookup_single, Lin.eval_ofConst]
    push_cast
    ring
  rw [key, List.sum_map_mul_left, cast_list_sum]

theorem max_128 (y : ℤ) : max (128 * (y : ℚ)) 0 = 128 * ((max y 0 : ℤ) : ℚ) := by
  push_cast
  rcases le_total y 0 with hy | hy
  · have : (y : ℚ) ≤ 0 := by exact_mod_cast hy
    rw [max_eq_right (by linarith), max_eq_right this, mul_zero]
  · have : (0 : ℚ) ≤ y := by exact_mod_cast hy
    rw [max_eq_left (by linarith), max_eq_left this]

theorem fmap_ok {α β ε : Type} {f : α → β} {x : Except ε α} {b : β} (h : (f <$> x) = .ok b) :
    ∃ a, x = .ok a ∧ b = f a := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; cases h; exact ⟨a, rfl, rfl⟩

theorem ite_split8_sum (d : ℤ) : (if d ≠ 0 then split8 d else []).sum = d := by
  split_ifs with hd
  · exact split8_sum d
  · have hd' : d = 0 := by omega
    simp [hd']

theorem d2c_eq (g : List ℤ) (x : ℕ) : d2c g x = VC.d2 (fun i => g.getD i 0) x := rfl

theorem max_128_one : max (128 * ((1 : ℤ) : ℚ)) 0 = 128 := by
  rw [max_eq_left] <;> norm_num

/-- the ramp identity in rationals, over a list range -/
theorem ramp_identity_q (gf : ℕ → ℤ) (zh Z : ℕ) (hZ : Z ≤ zh) :
    (gf 0 : ℚ) + ((List.range zh).map fun (x : ℕ) => ((max ((Z : ℤ) - (x : ℤ)) 0 : ℤ) : ℚ) * ((VC.d2 gf x : ℤ) : ℚ)).sum =
      (gf Z : ℚ) := by
  rw [list_range_sum]
  first
  | (have h := congrArg (fun t : ℤ => (t : ℚ)) (ramp_identity gf zh Z hZ)
     simp only [Int.cast_add, Int.cast_sum, Int.cast_mul] at h
     exact h)
  | exact_mod_cast ramp_identity gf zh Z hZ

/-- the units of a fixed table add 2^-14 times g(z) -/
theorem evalConst_sum (C : Ctx) (val : ℕ → ℤ) (z : Lin) (g : List ℤ) (outCol : ℕ) (downW : ℚ) (zh : ℕ) (us : List SUnit)
    (hrun : evalConst C z g outCol downW (List.range zh) = .ok us) (hz : FormOK C z)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) (Z : ℕ) (hZ : z.eval val = Z) (hZh : Z ≤ zh) :
    (us.map fun u => SUnit.contrib C.sig C.anchor u val outCol).sum = 128 * downW * (g.getD Z 0 : ℚ) := by
  unfold evalConst at hrun
  obtain ⟨c0, hc0, h2⟩ := bind_ok hrun
  obtain ⟨rs, hrs, h3⟩ := bind_ok h2
  cases h3
  rw [List.map_append, List.sum_append, sum_flatten_map,
    sum_units_parts C val (Lin.ofConst 1) _ outCol downW c0 (mapM_ok _ _ _ hc0) (FormOK.ofConst C 1) hna hca hnexp hname hconst,
    Lin.eval_ofConst, ite_split8_sum, max_128_one]
  have hr : (rs.map fun r => (r.map fun u => SUnit.contrib C.sig C.anchor u val outCol).sum).sum =
      ((List.range zh).map fun (x : ℕ) => 128 * downW *
        (((max ((Z : ℤ) - (x : ℤ)) 0 : ℤ) : ℚ) * ((VC.d2 (fun i => g.getD i 0) x : ℤ) : ℚ))).sum := by
    apply sum_forall2 _ _ (mapM_ok _ _ _ hrs)
    intro x _ r hxr
    rw [sum_units_parts C val (z.plus (Lin.ofConst (-(x : ℤ)))) _ outCol downW r (mapM_ok _ _ _ hxr)
      (FormOK.plus hz (FormOK.ofConst C _)) hna hca hnexp hname hconst, Lin.eval_plus _ _ hz.2, Lin.eval_ofConst, hZ,
      max_128, ite_split8_sum, d2c_eq]
    have hm : (Z : ℤ) + -(x : ℤ) = (Z : ℤ) - (x : ℤ) := by ring
    rw [hm]
    ring
  have hRI : (g.getD 0 0 : ℚ) + ((List.range zh).map fun (x : ℕ) => ((max ((Z : ℤ) - (x : ℤ)) 0 : ℤ) : ℚ) *
      ((VC.d2 (fun i => g.getD i 0) x : ℤ) : ℚ)).sum = (g.getD Z 0 : ℚ) :=
    ramp_identity_q (fun i => g.getD i 0) zh Z hZh
  rw [hr, List.sum_map_mul_left, ← hRI]
  ring

theorem filter_isZero_sum (val : ℕ → ℤ) (l : List Lin) :
    ((l.filter fun p => !p.isZero).map fun p => (p.eval val : ℚ)).sum = (l.map fun p => (p.eval val : ℚ)).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases hp : p.isZero = true
    · have e : (p.eval val : ℚ) = 0 := by simp [Lin.eval_isZero p hp]
      have hf : (p :: l).filter (fun q => !q.isZero) = l.filter (fun q => !q.isZero) :=
        List.filter_cons_of_neg (by simp [hp])
      rw [hf, ih]
      simp only [List.map_cons, List.sum_cons, e, zero_add]
    · have hf : (p :: l).filter (fun q => !q.isZero) = p :: l.filter (fun q => !q.isZero) :=
        List.filter_cons_of_pos (by simpa using hp)
      rw [hf]
      simp only [List.map_cons, List.sum_cons]
      rw [ih]

/-- the up parts of a ramp of a table of forms add up to the table's second difference there -/
theorem rampParts_sum (C : Ctx) (val : ℕ → ℤ) (table : List Lin) (x nOn : ℕ) (parts : List Lin)
    (h : rampParts table x nOn = .ok parts) (htab : ∀ L ∈ table, FormOK C L) :
    (∀ p ∈ parts, FormOK C p) ∧ (parts.map fun p => (p.eval val : ℚ)).sum =
      ((table.getD (x + 1) default).eval val : ℚ) - 2 * ((table.getD x default).eval val : ℚ) +
        ((if x ≥ 1 then table.getD (x - 1) default else table.getD 0 default).eval val : ℚ) := by
  have hF : ∀ i, FormOK C (table.getD i default) := FormOK.getD htab
  have hgm : FormOK C (if x ≥ 1 then table.getD (x - 1) default else table.getD 0 default) := by
    split_ifs
    · exact hF _
    · exact hF _
  unfold rampParts at h
  simp only at h
  -- the table entry at x - 1 (or 0) becomes a variable, so that split_ifs splits only the three decisions of rampParts
  generalize (if x ≥ 1 then table.getD (x - 1) default else table.getD 0 default) = gm at h hgm ⊢
  have hA : FormOK C ((table.getD (x + 1) default).plus ((table.getD x default).scaled (-2))) :=
    FormOK.plus (hF _) (FormOK.scaled (hF _) _)
  have hD : FormOK C (((table.getD (x + 1) default).plus ((table.getD x default).scaled (-2))).plus gm) :=
    FormOK.plus hA hgm
  have hDv : ((((table.getD (x + 1) default).plus ((table.getD x default).scaled (-2))).plus gm).eval val : ℚ) =
      ((table.getD (x + 1) default).eval val : ℚ) - 2 * ((table.getD x default).eval val : ℚ) + (gm.eval val : ℚ) := by
    rw [Lin.eval_plus _ _ hA.2, Lin.eval_plus _ _ (hF _).2, Lin.eval_scaled]
    push_cast
    ring
  split_ifs at h with h1 h2 h3 <;> try (cases h; done)
  · cases h
    refine ⟨fun p hp => absurd hp List.not_mem_nil, ?_⟩
    rw [← hDv, Lin.eval_isZero _ h1]
    simp
  · cases h
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [List.mem_singleton] at hp
      rw [hp]
      exact hD
    · rw [← hDv]
      simp
  · cases h
    refine ⟨fun p hp => ?_, ?_⟩
    · have hp' := List.mem_of_mem_filter hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact hF _
      · exact hgm
      · exact FormOK.scaled (hF _) _
    · rw [filter_isZero_sum]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Lin.eval_scaled]
      push_cast
      ring

/-- the ramps of a table of forms: the units of the ramp at x add 2^-14 max(z - x, 0) D2g(x) -/
theorem evalForms_ramps (C : Ctx) (val : ℕ → ℤ) (z : Lin) (table : List Lin) (outCol : ℕ) (downW : ℚ) (zhN : ℕ) (zh : ℤ)
    (rs : List (List SUnit))
    (hrs : (List.range zhN).mapM (fun (x : ℕ) => rampParts table x (zh - (x : ℤ)).toNat >>= fun parts =>
      parts.mapM fun p => mkUnit C (z.plus (Lin.ofConst (-(x : ℤ)))) p [(outCol, downW)]) = .ok rs)
    (hz : FormOK C z) (htab : ∀ L ∈ table, FormOK C L)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) (Z : ℕ) (hZ : z.eval val = Z) :
    (rs.map fun r => (r.map fun u => SUnit.contrib C.sig C.anchor u val outCol).sum).sum =
      ((List.range zhN).map fun (x : ℕ) => 128 * downW *
        (((max ((Z : ℤ) - (x : ℤ)) 0 : ℤ) : ℚ) * ((VC.d2 (fun i => (table.getD i default).eval val) x : ℤ) : ℚ))).sum := by
  apply sum_forall2 _ _ (mapM_ok _ _ _ hrs)
  intro x _ r hxr
  obtain ⟨parts, hparts, hr2⟩ := bind_ok hxr
  obtain ⟨hpOK, hpsum⟩ := rampParts_sum C val table x _ parts hparts htab
  rw [sum_units_ups C val (z.plus (Lin.ofConst (-(x : ℤ)))) parts outCol downW r (mapM_ok _ _ _ hr2)
    (FormOK.plus hz (FormOK.ofConst C _)) hpOK hna hca hnexp hname hconst, hpsum, Lin.eval_plus _ _ hz.2,
    Lin.eval_ofConst, hZ, max_128]
  have hm : (Z : ℤ) + -(x : ℤ) = (Z : ℤ) - (x : ℤ) := by ring
  rw [hm]
  by_cases hx : 1 ≤ x
  · simp only [VC.d2, hx, ite_true, ge_iff_le]
    push_cast
    ring
  · simp only [VC.d2, hx, ite_false, ge_iff_le]
    push_cast
    ring

/-- the units of a table of forms add 2^-14 times g(z) -/
theorem evalForms_sum (C : Ctx) (val : ℕ → ℤ) (z : Lin) (table : List Lin) (outCol : ℕ) (downW : ℚ) (zhN : ℕ) (zh : ℤ)
    (us : List SUnit) (hrun : evalForms C z table outCol downW (List.range zhN) zh = .ok us) (hz : FormOK C z)
    (htab : ∀ L ∈ table, FormOK C L)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) (Z : ℕ) (hZ : z.eval val = Z) (hZh : Z ≤ zhN) :
    (us.map fun u => SUnit.contrib C.sig C.anchor u val outCol).sum = 128 * downW * ((table.getD Z default).eval val : ℚ) := by
  have hR := fun rs hrs => evalForms_ramps C val z table outCol downW zhN zh rs hrs hz htab hna hca hnexp hname hconst Z hZ
  have hRI : ((table.getD 0 default).eval val : ℚ) + ((List.range zhN).map fun (x : ℕ) =>
      ((max ((Z : ℤ) - (x : ℤ)) 0 : ℤ) : ℚ) * ((VC.d2 (fun i => (table.getD i default).eval val) x : ℤ) : ℚ)).sum =
      ((table.getD Z default).eval val : ℚ) :=
    ramp_identity_q (fun i => (table.getD i default).eval val) zhN Z hZh
  unfold evalForms at hrun
  try simp only at hrun
  -- the constant unit is left out when g(0) is the zero form (the elaborated do block may carry this decision outside)
  split_ifs at hrun with ht0
  · obtain ⟨c0, hc0, h2⟩ := bind_ok hrun
    obtain ⟨rs, hrs, h3⟩ := bind_ok h2
    cases h3
    cases hc0
    rw [List.map_append, List.sum_append, sum_flatten_map, hR rs hrs, List.sum_map_mul_left, ← hRI,
      Lin.eval_isZero _ ht0]
    simp only [List.map_nil, List.sum_nil, Int.cast_zero]
    ring
  · obtain ⟨c0, hc0, h2⟩ := bind_ok hrun
    obtain ⟨rs, hrs, h3⟩ := bind_ok h2
    cases h3
    obtain ⟨u, hu, rfl⟩ := fmap_ok hc0
    rw [List.map_append, List.sum_append, sum_flatten_map, hR rs hrs, List.sum_map_mul_left, ← hRI]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [contrib_mkUnit C val (Lin.ofConst 1) _ _ u hu (FormOK.ofConst C 1).1 (FormOK.getD htab 0).1 hna hca hnexp hname
      hconst outCol, lookup_single, Lin.eval_ofConst, max_128_one]
    ring

/-- the terms of a fixed table are empty, so its constants are its values -/
theorem getD_const_eval (table : List Lin) (h : table.all (fun g => g.terms.isEmpty) = true) (Z : ℕ) (val : ℕ → ℤ) :
    (table.map (·.const)).getD Z 0 = (table.getD Z default).eval val := by
  have h0 : (0 : ℤ) = (default : Lin).const := rfl
  rw [h0, List.getD_map]
  unfold Lin.eval
  have ht : (table.getD Z default).terms = [] := by
    rw [List.getD_eq_getElem?_getD]
    cases hi : table[Z]? with
    | none => rfl
    | some L =>
      simp only [Option.getD_some]
      rw [List.all_eq_true] at h
      have := h L (List.mem_of_getElem? hi)
      simpa using this
  rw [ht, evalTerms_nil, add_zero]

/-- **(M3a) The evaluation of a table at an integer is right in whole numbers**: the units that `evaluate` makes add exactly
g(z) 2^-14 into the output column, for every assignment of whole numbers to the columns under which z lies in [0, zh] (the program's
name column and the constant column holding 1, so that the name veto adds 0). -/
theorem evaluate_sum (C : Ctx) (z : Lin) (table : List Lin) (outCol : ℕ) (us : List SUnit)
    (hrun : evaluate C z table outCol CODE_EXP = .ok us) (val : ℕ → ℤ)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1)
    (hz : FormOK C z) (htab : ∀ L ∈ table, FormOK C L)
    (hzv : 0 ≤ z.eval val ∧ z.eval val ≤ z.hi.getD ((table.length : ℤ) - 1)) :
    (us.map fun u => SUnit.contrib C.sig C.anchor u val outCol).sum =
      ((table.getD (z.eval val).toNat default).eval val : ℚ) * pow2 CODE_EXP := by
  unfold evaluate at hrun
  simp only at hrun
  have hZ : z.eval val = ((z.eval val).toNat : ℤ) := (Int.toNat_of_nonneg hzv.1).symm
  have hZh : (z.eval val).toNat ≤ (z.hi.getD ((table.length : ℤ) - 1)).toNat := Int.toNat_le_toNat hzv.2
  -- the two refusals end in `.error _ = .ok us` (closed by split_ifs itself or by the try); then the fixed table, then forms
  split_ifs at hrun <;> try (cases hrun; done)
  · rw [evalConst_sum C val z _ outCol _ _ us hrun hz hna hca hnexp hname hconst _ hZ hZh,
      getD_const_eval table (by assumption) _ val]
    ring
  · rw [evalForms_sum C val z table outCol _ _ _ us hrun hz htab hna hca hnexp hname hconst _ hZ hZh]
    ring

end VC
