/-
VC.TemplateBWriterB16: the bf16 side of lemma M7, the answer writer (its whole-number side is VC.Writer).
* (W1) `writer_size`: in whole numbers, every contribution of a writer unit at a channel c < d is a whole multiple of 2^eZ, and
  their sizes add up to at most 2^24 2^eZ (the writer's 24-bit check);
* (W2) `writer_down_exact`: under the kernel contract (Ok3, lin_exact24) the down projection at the mark adds such products exactly
  when their sum U 2^eZ is a bf16 number (`rep_of_sigbits`: U a whole number of at most 8 significant bits and at most 2^15);
* (W3) `writer_res_ch`, `writer_held_real`: the residual addition keeps an answer entry u_c 2^eZ exactly (absorption: the entry
  before it is at most 1 <= 2^eZ / 1024) and every other entry at the mark, so the row is `Held` with Y = 1.
-/
import VC.EvalSum
import VC.TemplateBRun
import NetSem.Orig
import NetSem2.Contract3

open NetSem NetSem2 B16

namespace VC.TB

open VC

/-! ## Small facts -/

theorem pow2_eq_zpowW (e : ℤ) : pow2 e = (2 : ℚ) ^ e := by
  unfold pow2
  split_ifs with h
  · have he : e = ((e.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg h).symm
    conv_rhs => rw [he]
    rw [zpow_natCast]
    push_cast
    ring
  · have he : e = -(((-e).toNat : ℕ) : ℤ) := by omega
    conv_rhs => rw [he]
    rw [zpow_neg, zpow_natCast]
    push_cast
    ring

theorem pow2_sub7W (e : ℤ) : pow2 (e - 7) * 128 = pow2 e := by
  rw [pow2_eq_zpowW, pow2_eq_zpowW, show (128 : ℚ) = (2 : ℚ) ^ (7 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero, sub_add_cancel]

theorem lookup_filterMap_keyW {β : Type} (P : ℕ → Prop) [DecidablePred P] (f : ℕ → β) (c : ℕ) :
    ∀ (l : List ℕ), l.Nodup →
    ((l.filterMap fun c' => if P c' then some (c', f c') else none).lookup c) = if c ∈ l ∧ P c then some (f c) else none
  | [], _ => by simp
  | a :: l, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := lookup_filterMap_keyW P f c l hnd.2
    by_cases hca : c = a
    · subst hca
      by_cases hP : P c
      · simp [List.filterMap_cons, hP, List.lookup]
      · simp [List.filterMap_cons, hP, ih, hnd.1]
    · have hb : (c == a) = false := beq_eq_false_iff_ne.mpr hca
      by_cases hP : P a
      · simp [hP, List.lookup, hb, hca, ih]
      · simp [hP, ih, hca]

theorem downOfW_lookup (d : ℕ) (w : ℚ) (v : List ℤ) (c : ℕ) (hc : c < d) :
    ((downOf d w v).lookup c).getD 0 = w * (v.getD c 0 : ℚ) := by
  unfold downOf
  rw [lookup_filterMap_keyW (fun c' => v.getD c' 0 ≠ 0) (fun c' => w * (v.getD c' 0 : ℚ)) c _ List.nodup_range]
  split_ifs with h
  · rfl
  · have hv : v.getD c 0 = 0 := by
      by_contra hne
      exact h ⟨List.mem_range.mpr hc, hne⟩
    rw [hv]
    simp

/-- a form plus a constant: its value plus the constant (no condition on the columns of the form) -/
theorem eval_plus_ofConstW (z : Lin) (a : ℤ) (val : ℕ → ℤ) : (z.plus (Lin.ofConst a)).eval val = z.eval val + a := by
  have hT : (Lin.ofConst a).terms = [] := by
    first
      | rfl
      | (unfold Lin.ofConst Lin.make; rfl)
  have hC : (Lin.ofConst a).const = a := by
    first
      | rfl
      | (unfold Lin.ofConst Lin.make; rfl)
  have hm : Lin.mergeTerms z.terms [] = z.terms := rfl
  unfold Lin.plus
  simp only
  rw [Lin.eval_make, evalTerms_filter, hT, hm, hC]
  unfold Lin.eval
  ring

theorem terms_plus_ofConstW (z : Lin) (a : ℤ) : ∀ e ∈ (z.plus (Lin.ofConst a)).terms, e ∈ z.terms := by
  intro e he
  have hT : (Lin.ofConst a).terms = [] := by
    first
      | rfl
      | (unfold Lin.ofConst Lin.make; rfl)
  have hm : Lin.mergeTerms z.terms [] = z.terms := rfl
  unfold Lin.plus at he
  simp only at he
  have h2 := List.mem_of_mem_filter (make_terms_mem he)
  rw [hT, hm] at h2
  exact h2

theorem foldl_max_ge : ∀ (l : List ℤ) (m : ℤ), m ≤ l.foldl max m ∧ ∀ x ∈ l, x ≤ l.foldl max m
  | [], m => ⟨le_refl m, fun x hx => by simp at hx⟩
  | a :: l, m => by
    obtain ⟨h1, h2⟩ := foldl_max_ge l (max m a)
    rw [List.foldl_cons]
    refine ⟨(le_max_left m a).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with hx | hx
    · rw [hx]
      exact (le_max_right m a).trans h1
    · exact h2 x hx

theorem foldl_maxabs_ge : ∀ (v : List ℤ) (m : ℤ),
    m ≤ v.foldl (fun m x => max m |x|) m ∧ ∀ x ∈ v, |x| ≤ v.foldl (fun m x => max m |x|) m
  | [], m => ⟨le_refl m, fun x hx => by simp at hx⟩
  | a :: l, m => by
    obtain ⟨h1, h2⟩ := foldl_maxabs_ge l (max m |a|)
    rw [List.foldl_cons]
    refine ⟨(le_max_left m |a|).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with hx | hx
    · rw [hx]
      exact (le_max_right m |a|).trans h1
    · exact h2 x hx

theorem vmax_ge : ∀ (vecs : List (List ℤ)) (m : ℤ),
    m ≤ vecs.foldl (fun m v => v.foldl (fun m x => max m |x|) m) m ∧
      ∀ v ∈ vecs, ∀ x ∈ v, |x| ≤ vecs.foldl (fun m v => v.foldl (fun m x => max m |x|) m) m
  | [], m => ⟨le_refl m, fun v hv => by simp at hv⟩
  | v0 :: vs, m => by
    obtain ⟨a1, a2⟩ := foldl_maxabs_ge v0 m
    obtain ⟨h1, h2⟩ := vmax_ge vs (v0.foldl (fun m x => max m |x|) m)
    rw [List.foldl_cons]
    refine ⟨a1.trans h1, fun v hv x hx => ?_⟩
    rcases List.mem_cons.mp hv with hv | hv
    · rw [hv] at hx
      exact (a2 x hx).trans h1
    · exact h2 v hv x hx

theorem getD_default_or_mem {α : Type} (l : List α) (c : ℕ) (d : α) : l.getD c d = d ∨ l.getD c d ∈ l := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hc : c < l.length
  · right
    have h1 : l[c]? = some l[c] := List.getElem?_eq_getElem hc
    rw [h1, Option.getD_some]
    exact List.getElem_mem hc
  · left
    have h1 : l[c]? = none := List.getElem?_eq_none (by omega)
    rw [h1, Option.getD_none]

theorem abs_getD_le_vmax (vecs : List (List ℤ)) (i c : ℕ) :
    |(vecs.getD i []).getD c 0| ≤ vecs.foldl (fun m v => v.foldl (fun m x => max m |x|) m) 0 := by
  have h0 := (vmax_ge vecs 0).1
  rcases getD_default_or_mem vecs i [] with h1 | h1
  · rw [h1]
    simpa using h0
  · rcases getD_default_or_mem (vecs.getD i []) c 0 with h2 | h2
    · rw [h2]
      simpa using h0
    · exact (vmax_ge vecs 0).2 _ h1 _ h2

theorem sum_filter_leW {α : Type} (q : α → Bool) (F : α → ℚ) : ∀ l : List α, (∀ x ∈ l, 0 ≤ F x) →
    ((l.filter q).map F).sum ≤ (l.map F).sum
  | [], _ => le_refl _
  | x :: l, h => by
    have ih := sum_filter_leW q F l (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
    have hx := h x (List.mem_cons.mpr (Or.inl rfl))
    by_cases hq : q x = true
    · rw [List.filter_cons_of_pos hq, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      linarith
    · rw [List.filter_cons_of_neg hq, List.map_cons, List.sum_cons]
      linarith

theorem sum_le_sumW {α : Type} (F G : α → ℚ) : ∀ l : List α, (∀ x ∈ l, F x ≤ G x) → (l.map F).sum ≤ (l.map G).sum
  | [], _ => le_refl _
  | x :: l, h => by
    have ih := sum_le_sumW F G l (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
    have hx := h x (List.mem_cons.mpr (Or.inl rfl))
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    linarith

/-! ## (W1) The sizes of the writer's sums -/

/-- the second differences of the answer vectors at x (`d2` of `writerUnits`, with g(-1) = g(0)) -/
def d2W (d : ℕ) (vecs : List (List ℤ)) (x : ℕ) : List ℤ :=
  let gm1 := if x ≥ 1 then vecs.getD (x - 1) [] else vecs.getD 0 []
  (List.range d).map fun c => (vecs.getD (x + 1) []).getD c 0 - 2 * (vecs.getD x []).getD c 0 + gm1.getD c 0

theorem writer_size_core (C : Ctx) (val : ℕ → ℤ) (z : Lin) (vecs : List (List ℤ)) (n : ℕ) (zh eZ : ℤ)
    (c0 rs : List SUnit)
    (hc0 : c0 = [] ∨ ∃ u0, c0 = [u0] ∧
      mkUnit C (Lin.ofConst 1) (Lin.ofConst 1) (downOf C.d (pow2 (eZ - 7)) (vecs.getD 0 [])) = .ok u0)
    (hrs : ((((List.range (n - 1)).filter fun (x : ℕ) => decide ((x : ℤ) < zh)).filter
        fun (x : ℕ) => (d2W C.d vecs x).any fun y => decide (y ≠ 0)).mapM
      (fun (x : ℕ) => mkUnit C (z.plus (Lin.ofConst (-(x : ℤ)))) (Lin.ofConst 1)
        (downOf C.d (pow2 (eZ - 7)) (d2W C.d vecs x)))) = .ok rs)
    (hmx : ¬ (((List.range C.d).map fun c => ((((List.range (n - 1)).filter fun (x : ℕ) => decide ((x : ℤ) < zh)).map
        fun (x : ℕ) => |(d2W C.d vecs x).getD c 0| * (zh - (x : ℤ))).sum)).foldl max 0 +
      vecs.foldl (fun m v => v.foldl (fun m x => max m |x|) m) 0 > 2 ^ 24))
    (hg : ∀ e ∈ z.terms, e.2.2 = CODE_EXP ∧ e.1 ≠ C.anchor)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1)
    (sv : ℕ) (hz : z.eval val = sv) (hzh : (sv : ℤ) ≤ zh) (c : ℕ) (hc : c < C.d) :
    (∀ w ∈ c0 ++ rs, ∃ k : ℤ, SUnit.contrib C.sig C.anchor w val c = (k : ℚ) * pow2 eZ) ∧
    ((c0 ++ rs).map fun w => |SUnit.contrib C.sig C.anchor w val c|).sum ≤ 2 ^ 24 * pow2 eZ := by
  have hp : 0 < pow2 eZ := pow2_pos eZ
  -- what each unit adds
  have hcu : ∀ u, mkUnit C (Lin.ofConst 1) (Lin.ofConst 1) (downOf C.d (pow2 (eZ - 7)) (vecs.getD 0 [])) = .ok u →
      SUnit.contrib C.sig C.anchor u val c = (((vecs.getD 0 []).getD c 0 : ℤ) : ℚ) * pow2 eZ := by
    intro u hu
    rw [contrib_mkUnit C val _ _ _ u hu (FormOK.ofConst C 1).1 (FormOK.ofConst C 1).1 hna hca hnexp hname hconst c,
      downOfW_lookup _ _ _ c hc, Lin.eval_ofConst, max_128_one, ← pow2_sub7W eZ]
    push_cast
    ring
  have hru : ∀ (x : ℕ) u, mkUnit C (z.plus (Lin.ofConst (-(x : ℤ)))) (Lin.ofConst 1)
      (downOf C.d (pow2 (eZ - 7)) (d2W C.d vecs x)) = .ok u →
      SUnit.contrib C.sig C.anchor u val c =
        (((d2W C.d vecs x).getD c 0 * max ((sv : ℤ) - (x : ℤ)) 0 : ℤ) : ℚ) * pow2 eZ := by
    intro x u hu
    have hgx : ∀ e ∈ (z.plus (Lin.ofConst (-(x : ℤ)))).terms, e.2.2 = CODE_EXP ∧ e.1 ≠ C.anchor :=
      fun e he => hg e (terms_plus_ofConstW z _ e he)
    rw [contrib_mkUnit C val _ _ _ u hu hgx (FormOK.ofConst C 1).1 hna hca hnexp hname hconst c,
      downOfW_lookup _ _ _ c hc, eval_plus_ofConstW, Lin.eval_ofConst, hz,
      show (sv : ℤ) + -(x : ℤ) = (sv : ℤ) - (x : ℤ) by ring, max_128, ← pow2_sub7W eZ]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · -- every contribution is a whole multiple of 2^eZ
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases hc0 with h0 | ⟨u0, h0, hu0⟩
      · rw [h0] at hw
        cases hw
      · rw [h0, List.mem_singleton] at hw
        rw [hw]
        exact ⟨_, hcu u0 hu0⟩
    · obtain ⟨x, _, hxw⟩ := mapM_ok_mem _ _ _ hrs w hw
      exact ⟨_, hru x w hxw⟩
  · -- the sizes
    rw [List.map_append, List.sum_append]
    have h1 : (c0.map fun w => |SUnit.contrib C.sig C.anchor w val c|).sum ≤
        ((|(vecs.getD 0 []).getD c 0| : ℤ) : ℚ) * pow2 eZ := by
      rcases hc0 with h0 | ⟨u0, h0, hu0⟩
      · rw [h0, List.map_nil, List.sum_nil]
        exact mul_nonneg (by positivity) hp.le
      · rw [h0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcu u0 hu0, abs_mul, abs_of_pos hp,
          Int.cast_abs]
    have h2 : (rs.map fun w => |SUnit.contrib C.sig C.anchor w val c|).sum ≤
        (((((List.range (n - 1)).filter fun (x : ℕ) => decide ((x : ℤ) < zh)).map
          fun (x : ℕ) => |(d2W C.d vecs x).getD c 0| * (zh - (x : ℤ))).sum : ℤ) : ℚ) * pow2 eZ := by
      rw [sum_forall2 (fun (x : ℕ) => |(((d2W C.d vecs x).getD c 0 * max ((sv : ℤ) - (x : ℤ)) 0 : ℤ) : ℚ) * pow2 eZ|)
        (fun w => |SUnit.contrib C.sig C.anchor w val c|) (mapM_ok _ _ _ hrs) (fun x _ u hxu => by rw [hru x u hxu])]
      refine (sum_filter_leW _ _ _ (fun x _ => abs_nonneg _)).trans ?_
      refine (sum_le_sumW _ (fun (x : ℕ) => (((|(d2W C.d vecs x).getD c 0| * (zh - (x : ℤ)) : ℤ) : ℚ) * pow2 eZ)) _
        (fun x hx => ?_)).trans (le_of_eq ?_)
      · have hx' : (x : ℤ) < zh := by
          have := (List.mem_filter.mp hx).2
          simpa using this
        rw [abs_mul, abs_of_pos hp]
        apply mul_le_mul_of_nonneg_right _ hp.le
        rw [← Int.cast_abs]
        have hle : |(d2W C.d vecs x).getD c 0 * max ((sv : ℤ) - (x : ℤ)) 0| ≤
            |(d2W C.d vecs x).getD c 0| * (zh - (x : ℤ)) := by
          rw [abs_mul, abs_of_nonneg (le_max_right ((sv : ℤ) - (x : ℤ)) 0)]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply max_le
          · omega
          · omega
        exact_mod_cast hle
      · rw [List.sum_map_mul_right, cast_list_sum, List.map_map]
        rfl
    -- the 24-bit check of the writer
    have h3 : |(vecs.getD 0 []).getD c 0| + (((List.range (n - 1)).filter fun (x : ℕ) => decide ((x : ℤ) < zh)).map
        fun (x : ℕ) => |(d2W C.d vecs x).getD c 0| * (zh - (x : ℤ))).sum ≤ 2 ^ 24 := by
      have hA := (foldl_max_ge ((List.range C.d).map fun c => ((((List.range (n - 1)).filter
        fun (x : ℕ) => decide ((x : ℤ) < zh)).map fun (x : ℕ) => |(d2W C.d vecs x).getD c 0| * (zh - (x : ℤ))).sum)) 0).2
        _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)
      have hB := abs_getD_le_vmax vecs 0 c
      push_neg at hmx
      linarith
    calc (c0.map fun w => |SUnit.contrib C.sig C.anchor w val c|).sum +
          (rs.map fun w => |SUnit.contrib C.sig C.anchor w val c|).sum
        ≤ ((|(vecs.getD 0 []).getD c 0| : ℤ) : ℚ) * pow2 eZ +
          (((((List.range (n - 1)).filter fun (x : ℕ) => decide ((x : ℤ) < zh)).map
            fun (x : ℕ) => |(d2W C.d vecs x).getD c 0| * (zh - (x : ℤ))).sum : ℤ) : ℚ) * pow2 eZ := add_le_add h1 h2
      _ = (((|(vecs.getD 0 []).getD c 0| + (((List.range (n - 1)).filter fun (x : ℕ) => decide ((x : ℤ) < zh)).map
            fun (x : ℕ) => |(d2W C.d vecs x).getD c 0| * (zh - (x : ℤ))).sum : ℤ) : ℚ)) * pow2 eZ := by
          push_cast
          ring
      _ ≤ 2 ^ 24 * pow2 eZ := by
          apply mul_le_mul_of_nonneg_right _ hp.le
          exact_mod_cast h3

/-- **(W1) the sizes of the writer's sums**: at a mark where the writer's integer z holds sv, every unit of the writer adds a whole
multiple of 2^eZ at a channel c below the width, and the sizes of what the units add there are at most 2^24 2^eZ in all (the
writer's check "the down sums exceed 24 bits") -/
theorem writer_size (C : Ctx) (lib : AnsLib) (z : Lin) (labels : List (Option String)) (us : List SUnit)
    (hrun : writerUnits C lib z labels = .ok us) (val : ℕ → ℤ)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) (hz : FormOK C z)
    (sv : ℕ) (hzv : z.eval val = sv) (hzh : (sv : ℤ) ≤ z.hi.getD ((labels.length : ℤ) - 1))
    (c : ℕ) (hc : c < C.d) :
    (∀ w ∈ us, ∃ k : ℤ, SUnit.contrib C.sig C.anchor w val c = (k : ℚ) * pow2 lib.eZ) ∧
    (us.map fun w => |SUnit.contrib C.sig C.anchor w val c|).sum ≤ 2 ^ 24 * pow2 lib.eZ := by
  unfold writerUnits at hrun
  obtain ⟨vecs, hvecs, h2⟩ := bind_ok hrun
  simp only at h2
  by_cases hv : ((vecs.getD 0 []).any fun (x : ℤ) => decide (x ≠ 0)) = true
  · rw [if_pos hv] at h2
    obtain ⟨c0, hc0, h3⟩ := bind_ok h2
    obtain ⟨u0, hu0, rfl⟩ := fmap_ok hc0
    obtain ⟨rs, hrs, h4⟩ := bind_ok h3
    split_ifs at h4 with hmx
    · obtain ⟨r, hr, _⟩ := bind_ok h4
      cases hr
    · cases h4
      exact writer_size_core C val z vecs labels.length (z.hi.getD ((labels.length : ℤ) - 1)) lib.eZ _ rs
        (Or.inr ⟨u0, rfl, hu0⟩) hrs hmx hz.1 hna hca hnexp hname hconst sv hzv hzh c hc
  · rw [if_neg hv] at h2
    obtain ⟨c0, hc0, h3⟩ := bind_ok h2
    cases hc0
    obtain ⟨rs, hrs, h4⟩ := bind_ok h3
    split_ifs at h4 with hmx
    · obtain ⟨r, hr, _⟩ := bind_ok h4
      cases hr
    · cases h4
      exact writer_size_core C val z vecs labels.length (z.hi.getD ((labels.length : ℤ) - 1)) lib.eZ [] rs
        (Or.inl rfl) hrs hmx hz.1 hna hca hnexp hname hconst sv hzv hzh c hc

/-! ## Answer entries are bf16 numbers -/

theorem oddPart_spec : ∀ (f n : ℕ), ∃ k : ℕ, n = oddPart f n * 2 ^ k
  | 0, n => ⟨0, by simp [oddPart]⟩
  | f + 1, n => by
    by_cases h : n ≠ 0 ∧ n % 2 = 0
    · obtain ⟨k, hk⟩ := oddPart_spec f (n / 2)
      refine ⟨k + 1, ?_⟩
      have e : oddPart (f + 1) n = oddPart f (n / 2) := by rw [oddPart, if_pos h]
      rw [e, pow_succ, ← mul_assoc, ← hk]
      omega
    · refine ⟨0, ?_⟩
      have e : oddPart (f + 1) n = n := by rw [oddPart, if_neg h]
      rw [e]
      simp

theorem sigbits_rep (U : ℤ) (hs : sigbits U ≤ 8) : ∃ (o k : ℕ), o < 256 ∧ U.natAbs = o * 2 ^ k := by
  by_cases h0 : U.natAbs = 0
  · exact ⟨0, 0, by norm_num, by simp [h0]⟩
  · unfold sigbits at hs
    rw [if_neg h0] at hs
    obtain ⟨k, hk⟩ := oddPart_spec (Nat.log2 U.natAbs + 1) U.natAbs
    refine ⟨oddPart (Nat.log2 U.natAbs + 1) U.natAbs, k, ?_, hk⟩
    have hlt : Nat.log2 (oddPart (Nat.log2 U.natAbs + 1) U.natAbs) < 8 := by omega
    by_cases ho : oddPart (Nat.log2 U.natAbs + 1) U.natAbs = 0
    · rw [ho]
      norm_num
    · have h8 := (Nat.log2_lt ho).mp hlt
      simpa using h8

/-- **an answer entry times 2^eZ is a bf16 number**: a whole number of at most 8 significant bits and at most 2^15 -/
theorem rep_of_sigbits (U : ℤ) (hs : sigbits U ≤ 8) (hU : U.natAbs ≤ 2 ^ 15) (e : ℤ) (he1 : -133 ≤ e) (he2 : e ≤ 104) :
    ∃ b : B16, b.fin ∧ b.val = (U : ℝ) * (2:ℝ) ^ e := by
  obtain ⟨o, k, ho, hk⟩ := sigbits_rep U hs
  by_cases hU0 : U = 0
  · obtain ⟨b, hb1, hb2⟩ := exists_val 0 e (by norm_num) he1 (by omega)
    exact ⟨b, hb1, by simp [hb2, hU0]⟩
  · have hk15 : k ≤ 15 := by
      by_contra hk16
      have ho1 : 1 ≤ o := by
        rcases Nat.eq_zero_or_pos o with h | h
        · rw [h, zero_mul] at hk
          exact absurd (Int.natAbs_eq_zero.mp hk) hU0
        · exact h
      have h16 : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ 16 ≤ U.natAbs := by
        rw [hk]
        calc 2 ^ 16 ≤ 2 ^ k := h16
          _ = 1 * 2 ^ k := (one_mul _).symm
          _ ≤ o * 2 ^ k := Nat.mul_le_mul_right _ ho1
      omega
    have hsgn : U = (if 0 ≤ U then (o : ℤ) else -(o : ℤ)) * 2 ^ k := by
      have hk' : (U.natAbs : ℤ) = (o : ℤ) * 2 ^ k := by exact_mod_cast hk
      split_ifs with hpos
      · rw [← hk', Int.natAbs_of_nonneg hpos]
      · have hneg : (U.natAbs : ℤ) = -U := Int.ofNat_natAbs_of_nonpos (by omega)
        linarith
    have hz : |(if 0 ≤ U then (o : ℤ) else -(o : ℤ))| ≤ 256 := by
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
        exact_mod_cast ho.le
      · rw [abs_neg, abs_of_nonneg (by positivity)]
        exact_mod_cast ho.le
    obtain ⟨b, hb1, hb2⟩ := exists_val (if 0 ≤ U then (o : ℤ) else -(o : ℤ)) (e + k) hz (by omega) (by omega)
    refine ⟨b, hb1, ?_⟩
    rw [hb2, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    conv_rhs => rw [hsgn]
    push_cast
    rw [zpow_natCast]
    ring

/-! ## (W2) The down projection at the mark -/

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **(W2) the writer's down projection is exact**: products of the down entries and the hidden values that are whole multiples z_k
of 2^eZ with sizes adding up to at most 2^24 units add up exactly when their sum is a bf16 number -/
theorem writer_down_exact (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {d H G m F T : ℕ} {L : Layer d H G m F}
    (hsd : Sh2 Ws (Fin d) (Fin F)) (y : Fin T → Fin d → B16) (p : Fin T) (c : Fin d)
    (hdf : ∀ k, (L.dn c k).fin) (hhf : ∀ k, (K.hidden L (K.norm L.n2 y) p k).fin)
    (eZ : ℤ) (he1 : -126 ≤ eZ) (he2 : eZ ≤ 90)
    (z : Fin F → ℤ) (hz : ∀ k, (L.dn c k).val * (K.hidden L (K.norm L.n2 y) p k).val = (z k : ℝ) * (2:ℝ) ^ eZ)
    (hnrm : ∀ k, z k = 0 ∨ (Nrm (L.dn c k) ∧ Nrm (K.hidden L (K.norm L.n2 y) p k)))
    (hsz : ∑ k, |z k| ≤ 2 ^ 24) (b : B16) (hb : b.fin) (hbv : b.val = ((∑ k, z k : ℤ) : ℝ) * (2:ℝ) ^ eZ) :
    (K.mlpPart L y p c).fin ∧ (K.mlpPart L y p c).val = ((∑ k, z k : ℤ) : ℝ) * (2:ℝ) ^ eZ := by
  have hpos : (0:ℝ) < (2:ℝ) ^ eZ := by positivity
  have hs : ∑ k, |(L.dn c k).val * (K.hidden L (K.norm L.n2 y) p k).val| = ((∑ k, |z k| : ℤ) : ℝ) * (2:ℝ) ^ eZ := by
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [hz k, abs_mul, abs_of_pos hpos]
  have hs2 : ((∑ k, |z k| : ℤ) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hsz
  have h1 : ∑ k, |(L.dn c k).val * (K.hidden L (K.norm L.n2 y) p k).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ eZ := by
    rw [hs]
    have h24 : (2:ℝ) ^ (24:ℤ) = 2 ^ 24 := by norm_num
    rw [h24]
    exact mul_le_mul_of_nonneg_right hs2 hpos.le
  have h2 : ∑ k, |(L.dn c k).val * (K.hidden L (K.norm L.n2 y) p k).val| ≤ (2:ℝ) ^ (120:ℤ) := by
    refine h1.trans ?_
    rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hround := hK.lin_exact24 L.dn (K.hidden L (K.norm L.n2 y)) p c hsd hdf hhf eZ he1
    (fun k => by
      rcases hnrm k with h | h
      · left
        rw [hz k, h]
        simp
      · right
        exact h)
    (fun k => ⟨z k, hz k⟩) h1 h2
  have hsum : ∑ k, (L.dn c k).val * (K.hidden L (K.norm L.n2 y) p k).val = ((∑ k, z k : ℤ) : ℝ) * (2:ℝ) ^ eZ := by
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => hz k
  refine ⟨hround.fin, ?_⟩
  show (K.lin L.dn (K.hidden L (K.norm L.n2 y)) p c).val = _
  rw [hround.exact hb (by rw [hsum, hbv]), hbv]

/-! ## (W3) The residual addition -/

/-- one entry of the residual addition after the writer: an answer entry u 2^eZ (u ≠ 0) absorbs an entry of size at most 1; a zero
entry leaves the entry unchanged -/
theorem writer_res_ch (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {d T : ℕ} (x y : Fin T → Fin d → B16) (p : Fin T) (c : Fin d)
    (hx : (x p c).fin) (hx1 : |(x p c).val| ≤ 1) (hy : (y p c).fin) (U eZ : ℤ) (he1 : 10 ≤ eZ) (he2 : eZ ≤ 100)
    (hU : |U| ≤ 2 ^ 15) (hyv : (y p c).val = (U : ℝ) * (2:ℝ) ^ eZ) :
    (K.res x y p c).fin ∧ (U ≠ 0 → (K.res x y p c).val = (U : ℝ) * (2:ℝ) ^ eZ) ∧
      (U = 0 → (K.res x y p c).val = (x p c).val) := by
  have hpos : (0:ℝ) < (2:ℝ) ^ eZ := by positivity
  have hUr : |(U : ℝ)| ≤ 2 ^ 15 := by exact_mod_cast hU
  have hZ100 : (2:ℝ) ^ eZ ≤ 2 ^ 100 := by
    rw [show (2:ℝ) ^ 100 = (2:ℝ) ^ (100:ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) he2
  have hb : |(x p c).val + (y p c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
    have h1 : |(y p c).val| ≤ 2 ^ 15 * 2 ^ 100 := by
      rw [hyv, abs_mul, abs_of_pos hpos]
      exact mul_le_mul hUr hZ100 hpos.le (by norm_num)
    have h2 := abs_add_le (x p c).val (y p c).val
    have h3 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
    rw [h3]
    have h4 : (1:ℝ) + 2 ^ 15 * 2 ^ 100 ≤ 2 ^ 120 := by norm_num
    linarith
  have hr := hK.add_ok (fun i : Fin T × Fin d => x i.1 i.2) (fun i => y i.1 i.2) (p, c) hx hy hb
  have hr' : IsRound ((x p c).val + (y p c).val) (K.res x y p c) := hr
  refine ⟨hr'.fin, fun hU0 => ?_, fun hU0 => ?_⟩
  · have hr2 : IsRound ((y p c).val + (x p c).val) (K.res x y p c) := by
      rw [add_comm]
      exact hr'
    have hU1 : (1:ℝ) ≤ |(U : ℝ)| := by exact_mod_cast Int.one_le_abs hU0
    have hy0 : (y p c).val ≠ 0 := by
      rw [hyv]
      exact mul_ne_zero (by exact_mod_cast hU0) hpos.ne'
    have h1024 : (1024:ℝ) ≤ (2:ℝ) ^ eZ := by
      rw [show (1024:ℝ) = (2:ℝ) ^ (10:ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) he1
    have hsmall : |(x p c).val| ≤ |(y p c).val| / 1024 := by
      rw [hyv, abs_mul, abs_of_pos hpos]
      have : (2:ℝ) ^ eZ ≤ |(U : ℝ)| * (2:ℝ) ^ eZ := by nlinarith
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1024)]
      nlinarith
    rw [hr2.absorb hy rfl hy0 hsmall, hyv]
  · have hy0 : (y p c).val = 0 := by
      rw [hyv, hU0]
      simp
    exact hr'.exact hx (by rw [hy0, add_zero])

/-- **(W3) after the writer the row at the mark is `Held` with Y = 1**: the answer entries u_c 2^eZ exactly, every other entry of
the row as before (at most 1), all entries at most X (given at the other positions) -/
theorem writer_held_real (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {d T : ℕ} (x y : Fin T → Fin d → B16) (p : Fin T)
    (u : Fin d → ℤ) (eZ : ℤ) (X : ℝ) (he1 : 10 ≤ eZ) (he2 : eZ ≤ 100)
    (hx : ∀ c, (x p c).fin ∧ |(x p c).val| ≤ 1)
    (hy : ∀ c, (y p c).fin ∧ (y p c).val = (u c : ℝ) * (2:ℝ) ^ eZ)
    (hu : ∀ c, |u c| ≤ 2 ^ 15) (hX : ∀ c, |(u c : ℝ)| * (2:ℝ) ^ eZ ≤ X) (hX1 : 1 ≤ X)
    (hother : ∀ j, j ≠ p → ∀ c, (K.res x y j c).fin ∧ |(K.res x y j c).val| ≤ X) :
    Held (K.res x y) p u eZ X 1 := by
  have hch := fun c => writer_res_ch hK x y p c (hx c).1 (hx c).2 (hy c).1 (u c) eZ he1 he2 (hu c) (hy c).2
  refine ⟨fun j c => ?_, fun c hu0 => (hch c).2.1 hu0, fun c hu0 => ?_⟩
  · by_cases hj : j = p
    · rw [hj]
      refine ⟨(hch c).1, ?_⟩
      by_cases hu0 : u c = 0
      · rw [(hch c).2.2 hu0]
        exact (hx c).2.trans hX1
      · rw [(hch c).2.1 hu0, abs_mul, abs_of_pos (show (0:ℝ) < (2:ℝ) ^ eZ by positivity)]
        exact hX c
    · exact hother j hj c
  · rw [(hch c).2.2 hu0]
    exact (hx c).2

end VC.TB
