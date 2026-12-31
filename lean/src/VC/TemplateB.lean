/-
VC.TemplateB: the lemmas of Template B (lemma group L10 of the general theorem) about its port, VC.TemplateBCompile.
* B2, the period rule (one sum whose range has more than 256 values): the period found by `periodOf` makes the lookup constant on
  the residue classes of the range (`period_const`); the least integer of the range with a given residue (`repOf`) has that residue
  (`repOf_spec`) and exists for every residue of an integer of the range (`repOf_isSome`); so the writer's label at any x with the
  residue of the sum s is the lookup at s (`period_label`).  Pairwise reductions keep the sum of the residues modulo M
  (`pairRed_sum_emod`) and their range (`pairRed_range`).
-/
import VC.TemplateBCompile

namespace VC.TB

open VC

/-! ## Tools -/

/-- (`rangeZ` is elaborated as the map of `lo + ·` over the list `List.range n` coerced to integers, `do let a ← ...; pure ↑a`) -/
theorem mem_rangeZ (lo hi s : ℤ) : s ∈ rangeZ lo hi ↔ lo ≤ s ∧ s ≤ hi := by
  unfold rangeZ
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi', his⟩
    have his' : lo + i = s := his
    simp at hi'
    first
      | (obtain ⟨a, ha, hai⟩ := hi'; omega)
      | omega
  · intro h
    refine ⟨s - lo, ?_, by simp⟩
    simp
    first
      | exact ⟨(s - lo).toNat, by omega, by omega⟩
      | omega
      | (constructor <;> omega)

/-- what `leastFrom` returns satisfies the test and lies in the range tried -/
theorem leastFrom_spec (p : ℕ → Bool) (fuel : ℕ) : ∀ (k0 k : ℕ), leastFrom p fuel k0 = some k →
    p k = true ∧ k0 ≤ k ∧ k < k0 + fuel := by
  induction fuel with
  | zero => intro k0 k h; simp [leastFrom] at h
  | succ f ih =>
    intro k0 k h
    simp only [leastFrom] at h
    by_cases hp : p k0 = true
    · rw [if_pos hp] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨hp, le_refl _, by omega⟩
    · rw [if_neg hp] at h
      obtain ⟨h1, h2, h3⟩ := ih (k0 + 1) k h
      exact ⟨h1, by omega, by omega⟩

/-! ## B2: the period rule -/

/-- **(B2) the period found**: M >= 1 and f(s) = f(s - M) for every s in lo + M .. hi -/
theorem periodOf_spec (f : ℤ → Option String) (lo hi : ℤ) (M : ℕ) (h : periodOf f lo hi = some M) :
    1 ≤ M ∧ ∀ s, lo + M ≤ s → s ≤ hi → f s = f (s - M) := by
  unfold periodOf at h
  obtain ⟨h1, h2, _⟩ := leastFrom_spec _ _ _ _ h
  refine ⟨h2, fun s hs1 hs2 => ?_⟩
  have h3 := List.all_eq_true.mp h1 s ((mem_rangeZ _ _ _).mpr ⟨hs1, hs2⟩)
  simpa using h3

/-- one step of the period, k times -/
theorem period_steps {α : Type} (f : ℤ → α) (lo hi M : ℤ) (hM : 0 ≤ M)
    (hper : ∀ s, lo + M ≤ s → s ≤ hi → f s = f (s - M)) (s : ℤ) (hs : lo ≤ s) :
    ∀ k : ℕ, s + k * M ≤ hi → f (s + k * M) = f s := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hkM : 0 ≤ (k : ℤ) * M := mul_nonneg (Nat.cast_nonneg k) hM
    have h1 : f (s + ((k + 1 : ℕ) : ℤ) * M) = f (s + ((k + 1 : ℕ) : ℤ) * M - M) :=
      hper _ (by push_cast; linarith) hk
    have h2 : s + ((k + 1 : ℕ) : ℤ) * M - M = s + (k : ℤ) * M := by push_cast; ring
    rw [h1, h2]
    exact ih (by push_cast at hk; linarith)

/-- **(B2) the lookup is a function of the residue**: with f(s) = f(s - M) on lo + M .. hi, two integers of lo .. hi with the same
residue modulo M have the same value -/
theorem period_const {α : Type} (f : ℤ → α) (lo hi M : ℤ) (hM : 0 < M)
    (hper : ∀ s, lo + M ≤ s → s ≤ hi → f s = f (s - M)) (s s' : ℤ)
    (hs : lo ≤ s ∧ s ≤ hi) (hs' : lo ≤ s' ∧ s' ≤ hi) (hmod : s % M = s' % M) : f s = f s' := by
  -- the larger one is the smaller one plus k periods
  have key : ∀ a b : ℤ, lo ≤ a → b ≤ hi → a ≤ b → a % M = b % M → f b = f a := by
    intro a b ha hb hab hm
    obtain ⟨c, hc⟩ : M ∣ b - a := Int.ModEq.dvd (show a ≡ b [ZMOD M] from hm)
    have hc0 : 0 ≤ c := by
      by_contra hneg
      push_neg at hneg
      have := mul_neg_of_pos_of_neg hM hneg
      linarith
    have hb' : b = a + ((c.toNat : ℕ) : ℤ) * M := by
      rw [Int.toNat_of_nonneg hc0, mul_comm]; linarith
    rw [hb']
    exact period_steps f lo hi M hM.le hper a ha c.toNat (by rw [← hb']; exact hb)
  rcases le_total s s' with h | h
  · exact (key s s' hs.1 hs'.2 h hmod).symm
  · exact key s' s hs'.1 hs.2 h hmod.symm

/-- the integer that `repOf` returns lies in the range and has the residue asked for -/
theorem repOf_spec (lo hi M t s' : ℤ) (hM : 0 < M) (h : repOf lo hi M t = some s') :
    lo ≤ s' ∧ s' ≤ hi ∧ s' % M = t % M := by
  unfold repOf at h
  by_cases hle : lo + (t - lo) % M ≤ hi
  · rw [if_pos hle] at h
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨?_, hle, ?_⟩
    · have := Int.emod_nonneg (t - lo) (ne_of_gt hM)
      linarith
    · rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1
      ring
  · rw [if_neg hle] at h
    simp at h

/-- `repOf` finds an integer for every residue of an integer of the range -/
theorem repOf_isSome (lo hi M t s : ℤ) (hM : 0 < M) (hs : lo ≤ s ∧ s ≤ hi) (hmod : s % M = t % M) :
    (repOf lo hi M t).isSome := by
  unfold repOf
  have e1 : (t - lo) % M = (s - lo) % M := by
    rw [Int.sub_emod, ← hmod, ← Int.sub_emod]
  have e2 : (s - lo) % M ≤ s - lo := by
    have hq : 0 ≤ (s - lo) / M := Int.ediv_nonneg (by linarith) hM.le
    have hd := Int.emod_def (s - lo) M
    have hMq := mul_nonneg hM.le hq
    linarith
  have hle : lo + (t - lo) % M ≤ hi := by rw [e1]; linarith
  rw [if_pos hle]
  rfl

/-- **(B2) the writer's label under the period rule**: at any x with the residue of the sum s (s in the range lo .. hi, f periodic
with period M there), the label of x, the lookup at the least integer of the range with the residue x mod M, is f(s) -/
theorem period_label {α : Type} (f : ℤ → Option α) (lo hi : ℤ) (M : ℤ) (hM : 0 < M)
    (hper : ∀ s, lo + M ≤ s → s ≤ hi → f s = f (s - M)) (s : ℤ) (hs : lo ≤ s ∧ s ≤ hi) (x : ℤ) (hx : x % M = s % M) :
    (repOf lo hi M (x % M)).bind f = f s := by
  have hsome := repOf_isSome lo hi M (x % M) s hM hs (by rw [Int.emod_emod, hx])
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨h1, h2, h3⟩ := repOf_spec lo hi M (x % M) s' hM hs'
  rw [hs']
  show f s' = f s
  exact period_const f lo hi M hM hper s' s ⟨h1, h2⟩ hs (by rw [h3, Int.emod_emod, hx])

/-! ## B2: the reductions of residues -/

/-- one round of reductions in whole numbers: pairs from the left, (a + b) mod M; one left over is kept -/
def pairRed (M : ℤ) : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | a :: b :: rest => ((a + b) % M) :: pairRed M rest

/-- **(B2) a round keeps the sum of the residues modulo M** -/
theorem pairRed_sum_emod (M : ℤ) : ∀ l : List ℤ, (pairRed M l).sum % M = l.sum % M
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest => by
    have ih : (pairRed M rest).sum ≡ rest.sum [ZMOD M] := pairRed_sum_emod M rest
    simp only [pairRed, List.sum_cons]
    have h2 : (a + b) % M ≡ a + b [ZMOD M] := Int.mod_modEq (a + b) M
    have h1 : (a + b) % M + (pairRed M rest).sum ≡ a + (b + rest.sum) [ZMOD M] := by
      calc (a + b) % M + (pairRed M rest).sum ≡ (a + b) + rest.sum [ZMOD M] := Int.ModEq.add h2 ih
        _ = a + (b + rest.sum) := by ring
    exact h1

/-- **(B2) a round keeps the residues in 0 .. M - 1** -/
theorem pairRed_range (M : ℤ) (hM : 0 < M) : ∀ l : List ℤ, (∀ x ∈ l, 0 ≤ x ∧ x < M) → ∀ x ∈ pairRed M l, 0 ≤ x ∧ x < M
  | [] => by simp [pairRed]
  | [a] => by intro h; simpa [pairRed] using h
  | a :: b :: rest => by
    intro h x hx
    simp only [pairRed, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨Int.emod_nonneg _ (ne_of_gt hM), Int.emod_lt_of_pos _ hM⟩
    · exact pairRed_range M hM rest (fun y hy => h y (by simp [hy])) x hx

theorem pairRed_length (M : ℤ) : ∀ l : List ℤ, (pairRed M l).length = (l.length + 1) / 2
  | [] => rfl
  | [a] => by simp [pairRed]
  | a :: b :: rest => by
    simp only [pairRed, List.length_cons, pairRed_length M rest]
    omega

/-- the rounds in whole numbers, as `reduceRounds` runs them: rounds of pairwise reductions while more than two residues remain
(fuel: the number of rounds allowed) -/
def roundsZ (M : ℤ) : List ℤ → ℕ → List ℤ
  | l, 0 => l
  | l, f + 1 => if l.length ≤ 2 then l else roundsZ M (pairRed M l) f

/-- **(B2) the rounds keep the sum of the residues modulo M** -/
theorem roundsZ_sum_emod (M : ℤ) : ∀ (f : ℕ) (l : List ℤ), (roundsZ M l f).sum % M = l.sum % M
  | 0, l => rfl
  | f + 1, l => by
    simp only [roundsZ]
    split
    · rfl
    · rw [roundsZ_sum_emod M f, pairRed_sum_emod]

/-- **(B2) the rounds keep the residues in 0 .. M - 1** -/
theorem roundsZ_range (M : ℤ) (hM : 0 < M) : ∀ (f : ℕ) (l : List ℤ), (∀ x ∈ l, 0 ≤ x ∧ x < M) →
    ∀ x ∈ roundsZ M l f, 0 ≤ x ∧ x < M
  | 0, l, h => h
  | f + 1, l, h => by
    simp only [roundsZ]
    split
    · exact h
    · exact roundsZ_range M hM f _ (pairRed_range M hM l h)

/-- **(B2) enough rounds leave at most two residues** -/
theorem roundsZ_length (M : ℤ) : ∀ (f : ℕ) (l : List ℤ), l.length ≤ f + 2 → (roundsZ M l f).length ≤ 2
  | 0, l, h => by simpa [roundsZ] using h
  | f + 1, l, h => by
    simp only [roundsZ]
    split
    · assumption
    · apply roundsZ_length M f
      rw [pairRed_length]
      omega

theorem pairRed_ne_nil (M : ℤ) : ∀ l : List ℤ, l ≠ [] → pairRed M l ≠ []
  | [], h => h
  | [a], _ => by simp [pairRed]
  | a :: b :: rest, _ => by simp [pairRed]

/-- the rounds keep at least one residue -/
theorem roundsZ_ne_nil (M : ℤ) : ∀ (f : ℕ) (l : List ℤ), l ≠ [] → roundsZ M l f ≠ []
  | 0, l, h => h
  | f + 1, l, h => by
    simp only [roundsZ]
    split
    · exact h
    · exact roundsZ_ne_nil M f _ (pairRed_ne_nil M l h)

/-- **(B2) the residues of the groups**: reducing every group's sum of residues modulo M keeps the total modulo M -/
theorem groups_sum_emod (M : ℤ) : ∀ gs : List (List ℤ),
    (gs.map fun g => (g.map (· % M)).sum % M).sum % M = gs.flatten.sum % M
  | [] => rfl
  | g :: gs => by
    have ih : (gs.map fun g => (g.map (· % M)).sum % M).sum ≡ gs.flatten.sum [ZMOD M] := groups_sum_emod M gs
    have hg : (g.map (· % M)).sum ≡ g.sum [ZMOD M] := by
      clear ih
      induction g with
      | nil => rfl
      | cons a g ihg =>
        simp only [List.map_cons, List.sum_cons]
        exact Int.ModEq.add (Int.mod_modEq a M) ihg
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.sum_append]
    exact Int.ModEq.add ((Int.mod_modEq _ M).trans hg) ih

/-- **(B2) the value the writer reads under the period rule**: one or two residues in 0 .. M - 1 add up to a value in 0 .. 2M - 2,
fewer than the writer's labels (2M - 1 for two residues, M for one) -/
theorem final_range (M : ℤ) (hM : 0 < M) (R : List ℤ) (hR : ∀ x ∈ R, 0 ≤ x ∧ x < M) (hlen : R.length ≤ 2) :
    0 ≤ R.sum ∧ R.sum < (if R.length = 2 then 2 * M - 1 else M) := by
  match R, hlen, hR with
  | [], _, _ => simp [hM]
  | [a], _, hR =>
    have := hR a (by simp)
    have e : ([a] : List ℤ).sum = a := by simp
    rw [e, if_neg (by simp)]
    exact ⟨this.1, this.2⟩
  | [a, b], _, hR =>
    have ha := hR a (by simp)
    have hb := hR b (by simp)
    have e : ([a, b] : List ℤ).sum = a + b := by simp
    rw [e, if_pos (by simp)]
    constructor
    · linarith [ha.1, hb.1]
    · linarith [ha.2, hb.2]
  | _ :: _ :: _ :: _, h, _ =>
    simp only [List.length_cons] at h
    omega

end VC.TB
