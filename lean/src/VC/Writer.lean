/-
VC.Writer: lemma M7 of the plan in whole numbers, the answer writer.  The units that `writerUnits` makes add exactly 2^eZ u_c into
channel c at a mark whose final state s is held exactly, u the answer vector of the label of s (0 when s has no label): the constant
unit writes 2^eZ u(0), the ramps x below the largest state write 2^eZ max(s - x, 0) D2u(x), and the discrete Taylor formula
(VC.ramp_identity) adds them up per channel.
-/
import VC.EvalSum
import VC.TemplateARun

namespace VC

/-! ## Small facts -/

theorem pow2_eq_zpow (e : ℤ) : pow2 e = (2 : ℚ) ^ e := by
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

theorem pow2_sub7 (e : ℤ) : pow2 (e - 7) * 128 = pow2 e := by
  rw [pow2_eq_zpow, pow2_eq_zpow, show (128 : ℚ) = (2 : ℚ) ^ (7 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero, sub_add_cancel]

/-- the lookup of a key in a list of entries made from distinct keys -/
theorem lookup_filterMap_key {β : Type} (P : ℕ → Prop) [DecidablePred P] (f : ℕ → β) (c : ℕ) :
    ∀ (l : List ℕ), l.Nodup →
    ((l.filterMap fun c' => if P c' then some (c', f c') else none).lookup c) = if c ∈ l ∧ P c then some (f c) else none
  | [], _ => by simp
  | a :: l, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := lookup_filterMap_key P f c l hnd.2
    by_cases hca : c = a
    · subst hca
      by_cases hP : P c
      · simp [List.filterMap_cons, hP, List.lookup]
      · simp [List.filterMap_cons, hP, ih, hnd.1]
    · have hb : (c == a) = false := beq_eq_false_iff_ne.mpr hca
      by_cases hP : P a
      · simp [hP, List.lookup, hb, hca, ih]
      · simp [hP, ih, hca]

/-- the down column of an answer vector holds w times its entry at every channel below d -/
theorem downOf_lookup (d : ℕ) (w : ℚ) (v : List ℤ) (c : ℕ) (hc : c < d) :
    ((downOf d w v).lookup c).getD 0 = w * (v.getD c 0 : ℚ) := by
  unfold downOf
  rw [lookup_filterMap_key (fun c' => v.getD c' 0 ≠ 0) (fun c' => w * (v.getD c' 0 : ℚ)) c _ List.nodup_range]
  split_ifs with h
  · rfl
  · have hv : v.getD c 0 = 0 := by
      by_contra hne
      exact h ⟨List.mem_range.mpr hc, hne⟩
    rw [hv]
    simp

/-- the ramps below the largest state: the first min(m, zh) places -/
theorem filter_range_lt (zh : ℤ) : ∀ m : ℕ,
    (List.range m).filter (fun (x : ℕ) => decide ((x : ℤ) < zh)) = List.range (min m zh.toNat)
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.filter_append, filter_range_lt zh m]
    by_cases h : (m : ℤ) < zh
    · have e1 : min (m + 1) zh.toNat = m + 1 := by omega
      have e2 : min m zh.toNat = m := by omega
      rw [e1, e2, List.range_succ]
      simp [h]
    · have e1 : min (m + 1) zh.toNat = min m zh.toNat := by omega
      rw [e1]
      simp [h]

/-- a sum over a filtered list, when the left-out elements add 0 -/
theorem sum_filter_zero {α : Type} (p : α → Bool) (f : α → ℚ) :
    ∀ (l : List α), (∀ x ∈ l, p x = false → f x = 0) → ((l.filter p).map f).sum = (l.map f).sum
  | [], _ => rfl
  | x :: l, h => by
    have ih := sum_filter_zero p f l (fun y hy => h y (by simp [hy]))
    by_cases hp : p x = true
    · simp [List.filter_cons, hp, ih]
    · have hx : f x = 0 := h x (by simp) (by simpa using hp)
      simp [List.filter_cons, hp, ih, hx]

/-- a list without a nonzero entry holds 0 everywhere -/
theorem getD_of_not_any (v : List ℤ) (h : ¬ (v.any fun x => decide (x ≠ 0)) = true) (c : ℕ) : v.getD c 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hc : v[c]? with
  | none => rfl
  | some x =>
    simp only [Option.getD_some]
    have hx : x ∈ v := List.mem_of_getElem? hc
    by_contra hne
    exact h (List.any_eq_true.mpr ⟨x, hx, by simpa using hne⟩)

/-! ## The units of the writer -/

/-- **(M7, plan L5) The writer in whole numbers**: at a mark whose final state sv is held exactly (z = sv, sv below the number of
end states and at most the largest value of z), the units of `writerUnits` add exactly 2^eZ times the entry at channel c of the
answer vector of the label of sv (vecs, the vectors the writer read: the label's certified vector, 0 for no label). -/
theorem writer_sum_vecs (C : Ctx) (lib : AnsLib) (z : Lin) (labels : List (Option String)) (us : List SUnit)
    (hrun : writerUnits C lib z labels = .ok us) (val : ℕ → ℤ)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) (hz : FormOK C z)
    (sv : ℕ) (hzv : z.eval val = sv) (hzh : (sv : ℤ) ≤ z.hi.getD ((labels.length : ℤ) - 1)) (hsv : sv < labels.length)
    (c : ℕ) (hc : c < C.d) :
    ∃ vecs : List (List ℤ), List.Forall₂ (fun L v => (match L with
        | none => pure (List.replicate C.d 0)
        | some L => match lib.vec L with
          | none => throw (toString "answer label " ++ toString L ++ toString " has no certified answer vector")
          | some u =>
            if (u.any fun (x : ℤ) => decide (sigbits x > 8) || decide (x.natAbs > 2 ^ 15)) = true then
              throw (toString "answer label " ++ toString L ++
                toString ": an entry of its answer vector is not a whole number of at most 8 significant bits")
            else pure u : Except String (List ℤ)) = .ok v) labels vecs ∧
      (us.map fun w => SUnit.contrib C.sig C.anchor w val c).sum = ((vecs.getD sv []).getD c 0 : ℚ) * pow2 lib.eZ := by
  unfold writerUnits at hrun
  obtain ⟨vecs, hvecs, h2⟩ := bind_ok hrun
  refine ⟨vecs, mapM_ok _ _ _ hvecs, ?_⟩
  simp only at h2
  -- the ramps: their second differences at channel c are those of g s = (vecs s)_c
  have hd2 : ∀ x : ℕ, ((List.range C.d).map (fun (c' : ℕ) => (vecs.getD (x + 1) []).getD c' 0 - 2 * (vecs.getD x []).getD c' 0 +
      (if x ≥ 1 then vecs.getD (x - 1) [] else vecs.getD 0 []).getD c' 0)).getD c 0 =
      VC.d2 (fun s => (vecs.getD s []).getD c 0) x := by
    intro x
    rw [getD_range_map C.d _ 0 c hc]
    by_cases hx : 1 ≤ x
    · simp [VC.d2, hx]
    · simp [VC.d2, hx]
  have hzN : sv ≤ min (labels.length - 1) (z.hi.getD ((labels.length : ℤ) - 1)).toNat := by omega
  have hRI := ramp_identity_q (fun s => (vecs.getD s []).getD c 0) _ sv hzN
  -- what the ramp units add, whatever the constant unit
  have hramps : ∀ rs : List SUnit, List.mapM (fun (x : ℕ) => mkUnit C (z.plus (Lin.ofConst (-(x : ℤ)))) (Lin.ofConst 1)
      (downOf C.d (pow2 (lib.eZ - 7)) ((List.range C.d).map (fun (c' : ℕ) => (vecs.getD (x + 1) []).getD c' 0 -
        2 * (vecs.getD x []).getD c' 0 + (if x ≥ 1 then vecs.getD (x - 1) [] else vecs.getD 0 []).getD c' 0))))
      (List.filter (fun (x : ℕ) => ((List.range C.d).map (fun (c' : ℕ) => (vecs.getD (x + 1) []).getD c' 0 -
        2 * (vecs.getD x []).getD c' 0 + (if x ≥ 1 then vecs.getD (x - 1) [] else vecs.getD 0 []).getD c' 0)).any
          fun (x : ℤ) => decide (x ≠ 0))
        (List.filter (fun (x : ℕ) => decide ((x : ℤ) < z.hi.getD ((labels.length : ℤ) - 1)))
          (List.range (labels.length - 1)))) = .ok rs →
      (rs.map fun w => SUnit.contrib C.sig C.anchor w val c).sum =
        pow2 lib.eZ * (((List.range (min (labels.length - 1) (z.hi.getD ((labels.length : ℤ) - 1)).toNat)).map
          fun (x : ℕ) => ((max ((sv : ℤ) - (x : ℤ)) 0 : ℤ) : ℚ) *
            ((VC.d2 (fun s => (vecs.getD s []).getD c 0) x : ℤ) : ℚ)).sum) := by
    intro rs hrs
    rw [sum_forall2 (fun (x : ℕ) => pow2 lib.eZ * (((max ((sv : ℤ) - (x : ℤ)) 0 : ℤ) : ℚ) *
        ((VC.d2 (fun s => (vecs.getD s []).getD c 0) x : ℤ) : ℚ)))
      (fun w => SUnit.contrib C.sig C.anchor w val c) (mapM_ok _ _ _ hrs) (fun x _ u hxu => by
        rw [contrib_mkUnit C val _ _ _ u hxu (FormOK.plus hz (FormOK.ofConst C _)).1 (FormOK.ofConst C 1).1 hna hca hnexp
          hname hconst c, downOf_lookup _ _ _ c hc, hd2 x, Lin.eval_plus _ _ hz.2, Lin.eval_ofConst, Lin.eval_ofConst, hzv,
          max_128]
        have hm : (sv : ℤ) + -(x : ℤ) = (sv : ℤ) - (x : ℤ) := by ring
        rw [hm, ← pow2_sub7 lib.eZ]
        push_cast
        ring)]
    rw [sum_filter_zero _ _ _ (fun x _ hx => by
      have hz0 : VC.d2 (fun s => (vecs.getD s []).getD c 0) x = 0 := by
        rw [← hd2 x]
        exact getD_of_not_any _ (by simpa using hx) c
      rw [hz0]
      simp)]
    rw [filter_range_lt, List.sum_map_mul_left]
  -- the constant unit, then the ramps
  by_cases hv : ((vecs.getD 0 []).any fun (x : ℤ) => decide (x ≠ 0)) = true
  · rw [if_pos hv] at h2
    obtain ⟨c0, hc0, h3⟩ := bind_ok h2
    obtain ⟨u0, hu0, rfl⟩ := fmap_ok hc0
    obtain ⟨rs, hrs, h4⟩ := bind_ok h3
    split_ifs at h4 with hmx
    · obtain ⟨r, hr, _⟩ := bind_ok h4
      cases hr
    · cases h4
      rw [List.map_append, List.sum_append, hramps rs hrs]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [contrib_mkUnit C val _ _ _ u0 hu0 (FormOK.ofConst C 1).1 (FormOK.ofConst C 1).1 hna hca hnexp hname hconst c,
        downOf_lookup _ _ _ c hc, Lin.eval_ofConst, max_128_one, ← hRI, ← pow2_sub7 lib.eZ]
      push_cast
      ring
  · rw [if_neg hv] at h2
    obtain ⟨c0, hc0, h3⟩ := bind_ok h2
    cases hc0
    obtain ⟨rs, hrs, h4⟩ := bind_ok h3
    split_ifs at h4 with hmx
    · obtain ⟨r, hr, _⟩ := bind_ok h4
      cases hr
    · cases h4
      rw [List.nil_append, hramps rs hrs, ← hRI, getD_of_not_any _ hv c]
      push_cast
      ring

/-- **(M7, plan L5) The writer in whole numbers**: at a mark whose final state sv is held exactly, the writer's units add exactly
2^eZ u_c to channel c (c below the width) when sv has the label L with certified vector u, and nothing when sv has no label. -/
theorem writer_sum (C : Ctx) (lib : AnsLib) (z : Lin) (labels : List (Option String)) (us : List SUnit)
    (hrun : writerUnits C lib z labels = .ok us) (val : ℕ → ℤ)
    (hna : C.nameCol ≠ C.anchor) (hca : C.constCol ≠ C.anchor) (hnexp : C.nameExp = CODE_EXP)
    (hname : val C.nameCol = 1) (hconst : val C.constCol = 1) (hz : FormOK C z)
    (sv : ℕ) (hzv : z.eval val = sv) (hzh : (sv : ℤ) ≤ z.hi.getD ((labels.length : ℤ) - 1)) (hsv : sv < labels.length)
    (c : ℕ) (hc : c < C.d) :
    (∀ L u, labels.getD sv none = some L → lib.vec L = some u →
      (us.map fun w => SUnit.contrib C.sig C.anchor w val c).sum = (u.getD c 0 : ℚ) * pow2 lib.eZ) ∧
    (labels.getD sv none = none → (us.map fun w => SUnit.contrib C.sig C.anchor w val c).sum = 0) := by
  obtain ⟨vecs, hv, hsum⟩ := writer_sum_vecs C lib z labels us hrun val hna hca hnexp hname hconst hz sv hzv hzh hsv c hc
  have hF := forall2_getD none [] hv sv hsv
  refine ⟨fun L u hL hu => ?_, fun hL => ?_⟩
  · rw [hL] at hF
    simp only [hu] at hF
    split_ifs at hF with hbad
    all_goals (cases hF; try exact hsum)
  · rw [hL] at hF
    injection hF with hF'
    rw [hsum, ← hF']
    have h0 : (List.replicate C.d (0 : ℤ)).getD c 0 = 0 := by
      rw [List.getD_eq_getElem?_getD]
      simp
    rw [h0]
    simp

end VC
