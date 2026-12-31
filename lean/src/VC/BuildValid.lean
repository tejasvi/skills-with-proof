/-
VC.BuildValid: lemma C1 of the general theorem: every file that the compiler returns is valid, in both modes, and holds only programs
of its list (`buildFile_valid'`, the statement of `VC.buildFile_valid` of VC.Lemmas).
The placement of every program (its layers, and the loads of the layers before it) meets one condition (`PlaceOK`): as many layers as
stages, strictly increasing from the first gate layer on, the writer in the last layer, and every stage fits on top of what the
programs before it put into its layer.  `assignSlots` gives every stage the slots that follow those of the programs before it in its
layer (`addLoad`), so from `PlaceOK` every stage fits into its layer and no two stages share a slot (`validB_of_placeOK`).  The
least-depth mode gets `PlaceOK` from installPlace, placeDown and lateFit; the fixed-depth mode from installFixed, for the programs it
keeps (every built program has a stage: its writer).
-/
import VC.BuildFacts
import VC.EvalSum

namespace VC

namespace BV

open BF

/-! ## Sums and lists -/

theorem foldl_filter_sum {α : Type} (p : α → Bool) (f : α → ℕ) :
    ∀ (l : List α) (c : ℕ), (l.filter p).foldl (fun a j => a + f j) c = c + (l.map fun j => if p j = true then f j else 0).sum
  | [], c => by simp
  | x :: l, c => by
    by_cases hp : p x = true
    · rw [List.filter_cons_of_pos hp, List.foldl_cons, foldl_filter_sum p f l (c + f x), List.map_cons, List.sum_cons,
        if_pos hp]
      omega
    · rw [List.filter_cons_of_neg hp, foldl_filter_sum p f l c, List.map_cons, List.sum_cons, if_neg hp]
      omega

theorem le_sum_of_mem' : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, x, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := le_sum_of_mem' l x h'
      omega

theorem sum_idx_zip (L : ℕ) : ∀ (pl sz : List ℕ), pl.length = sz.length →
    ((List.range sz.length).map fun j => if pl.getD j 0 = L then sz.getD j 0 else 0).sum =
      ((pl.zip sz).map fun e => if e.1 = L then e.2 else 0).sum
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: pl, y :: sz, h => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons, List.zip_cons_cons,
      List.map_cons, List.sum_cons, ← sum_idx_zip L pl sz (by simpa using h)]
    rfl

theorem mem_zip_fst {α β : Type} : ∀ {l : List α} {s : List β} {e : α × β}, e ∈ l.zip s → e.1 ∈ l
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | _ :: _, _ :: _, _, h => by
    rw [List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zip_fst h)

theorem zip_snoc_mem : ∀ (l : List ℕ) (x : ℕ) (s : List ℕ) (e : ℕ × ℕ), e ∈ (l ++ [x]).zip s →
    e ∈ l.zip s ∨ (e.1 = x ∧ e.2 = s.getD l.length 0)
  | [], _, [], _, h => by simp at h
  | [], x, y :: s, e, h => by
    simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at h
    subst h
    exact Or.inr ⟨rfl, rfl⟩
  | _ :: _, _, [], _, h => by simp at h
  | a :: l, x, y :: s, e, h => by
    rw [List.cons_append, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl (by simp)
    · rcases zip_snoc_mem l x s e h with h' | ⟨h1, h2⟩
      · exact Or.inl (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ h')
      · exact Or.inr ⟨h1, by simpa using h2⟩

theorem getLastD_eq_getD (d : ℕ) : ∀ (l : List ℕ), l ≠ [] → l.getLastD d = l.getD (l.length - 1) 0
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: l, _ => by
    show (b :: l).getLastD a = (a :: b :: l).getD (l.length + 1) 0
    rw [getLastD_eq_getD a (b :: l) (List.cons_ne_nil _ _)]
    rfl

theorem zip_fst_snd {α β : Type} : ∀ (K : List (α × β)), (K.map (·.1)).zip (K.map (·.2)) = K
  | [] => rfl
  | (a, b) :: K => by simp only [List.map_cons, List.zip_cons_cons, zip_fst_snd K]

theorem le_foldl_max {α : Type} (g : α → ℕ) : ∀ (K : List α) (m : ℕ), m ≤ K.foldl (fun m b => max m (g b)) m ∧
    ∀ b ∈ K, g b ≤ K.foldl (fun m b => max m (g b)) m
  | [], _ => ⟨le_rfl, fun _ hb => absurd hb List.not_mem_nil⟩
  | a :: K, m => by
    obtain ⟨h1, h2⟩ := le_foldl_max g K (max m (g a))
    simp only [List.foldl_cons]
    refine ⟨le_trans (le_max_left _ _) h1, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact le_trans (le_max_right _ _) h1
    · exact h2 b hb'

/-! ## Strictly increasing layers -/

theorem incr_snoc : ∀ (l : List ℕ) (x : ℕ), incr l = true → (∀ y ∈ l.getLast?, y < x) → incr (l ++ [x]) = true
  | [], _, _, _ => rfl
  | [a], x, _, h => by
    simp only [List.singleton_append, incr, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h a rfl, trivial⟩
  | a :: b :: l, x, hl, h => by
    simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at hl
    simp only [List.cons_append, incr, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hl.1, ?_⟩
    have := incr_snoc (b :: l) x hl.2 (fun y hy => h y (by simpa [List.getLast?_cons_cons] using hy))
    simpa using this

theorem incr_pairwise : ∀ l : List ℕ, incr l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := incr_pairwise (b :: l) h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨fun c hc => ?_, List.pairwise_cons.mpr ih⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact h.1
    · exact lt_trans h.1 (ih.1 c hc')

theorem pairwise_zip_fst {R : ℕ → ℕ → Prop} : ∀ (l s : List ℕ), l.Pairwise R →
    (l.zip s).Pairwise (fun a b => R a.1 b.1)
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: l, x :: s, h => by
    rw [List.pairwise_cons] at h
    rw [List.zip_cons_cons, List.pairwise_cons]
    exact ⟨fun b hb => h.1 b.1 (mem_zip_fst hb), pairwise_zip_fst l s h.2⟩

/-! ## The loads of the gate layers -/

/-- the load of layer L after one more program with layers pl and stage sizes sz: the update of `assignSlots` -/
def addLoad (pl sz : List ℕ) (load : ℕ → ℕ) (L : ℕ) : ℕ :=
  load L + ((pl.zip sz).filter fun e => e.1 == L).foldl (fun a e => a + e.2) 0

theorem addLoad_ge (pl sz : List ℕ) (load : ℕ → ℕ) (e : ℕ × ℕ) (he : e ∈ pl.zip sz) :
    load e.1 + e.2 ≤ addLoad pl sz load e.1 := by
  unfold addLoad
  rw [foldl_filter_sum]
  have h1 : (if (e.1 == e.1) = true then e.2 else 0) = e.2 := by simp
  have h2 : (if (e.1 == e.1) = true then e.2 else 0) ≤
      ((pl.zip sz).map fun x => if (x.1 == e.1) = true then x.2 else 0).sum :=
    le_sum_of_mem' _ _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  rw [h1] at h2
  omega

/-- the load update of installPlace and installFixed (by stage index) is `addLoad` -/
theorem load_eq_pt (load : ℕ → ℕ) (pl sz : List ℕ) (h : pl.length = sz.length) (L : ℕ) :
    load L + ((List.range sz.length).filter fun j => decide (pl.getD j 0 = L)).foldl (fun a j => a + sz.getD j 0) 0 =
      addLoad pl sz load L := by
  unfold addLoad
  rw [foldl_filter_sum, foldl_filter_sum]
  simp only [decide_eq_true_eq, beq_iff_eq]
  rw [sum_idx_zip L pl sz h]

/-! ## The placement condition -/

/-- one program's layers pl for its stage sizes sz on top of the loads `load`: as many as its stages, the writer in D, strictly
increasing, from the first gate layer on, every stage fits -/
def ProgPlaceOK (upl first D : ℕ) (load : ℕ → ℕ) (sz pl : List ℕ) : Prop :=
  pl.length = sz.length ∧ pl.getLast? = some D ∧ incr pl = true ∧ (∀ L ∈ pl, first ≤ L) ∧
    ∀ e ∈ pl.zip sz, load e.1 + e.2 ≤ upl

/-- the layers of all programs, one after another, each on top of the loads of the programs before it -/
def PlaceOK (upl first D : ℕ) : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop
  | sz :: szs, pl :: pls, load => ProgPlaceOK upl first D load sz pl ∧ PlaceOK upl first D szs pls (addLoad pl sz load)
  | [], [], _ => True
  | _, _, _ => False

theorem PlaceOK_of_eq {upl first D : ℕ} {szs pls : List (List ℕ)} {ℓ ℓ' : ℕ → ℕ} (h : ∀ L, ℓ L = ℓ' L)
    (hp : PlaceOK upl first D szs pls ℓ) : PlaceOK upl first D szs pls ℓ' := by
  have : ℓ = ℓ' := funext h
  subst this
  exact hp

theorem PlaceOK_length (upl first D : ℕ) : ∀ (szs pls : List (List ℕ)) (load : ℕ → ℕ),
    PlaceOK upl first D szs pls load → pls.length = szs.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [PlaceOK] at h
  | _ :: _, [], _, h => by simp [PlaceOK] at h
  | _ :: szs, _ :: pls, _, h => by
    simp only [PlaceOK] at h
    simp only [List.length_cons]
    rw [PlaceOK_length upl first D szs pls _ h.2]

theorem PlaceOK_incr (upl first D : ℕ) : ∀ (szs pls : List (List ℕ)) (load : ℕ → ℕ),
    PlaceOK upl first D szs pls load → ∀ pl ∈ pls, incr pl = true
  | [], [], _, _ => by simp
  | [], _ :: _, _, h => by simp [PlaceOK] at h
  | _ :: _, [], _, _ => by simp
  | _ :: szs, _ :: pls, _, h => by
    simp only [PlaceOK] at h
    intro pl hpl
    rcases List.mem_cons.mp hpl with rfl | hpl'
    · exact h.1.2.2.1
    · exact PlaceOK_incr upl first D szs pls _ h.2 pl hpl'

/-! ## From the placement condition to a valid file -/

theorem map_fst_zipmap (c : ℕ → ℕ) : ∀ (pl s : List ℕ), pl.length ≤ s.length →
    ((pl.zip s).map fun e => (e.1, c e.1)).map (·.1) = pl
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: pl, y :: s, h => by
    simp only [List.zip_cons_cons, List.map_cons]
    rw [map_fst_zipmap c pl s (by simpa using h)]

theorem fits_zip (upl : ℕ) (cnt : ℕ → ℕ) : ∀ (st : List (List SUnit)) (pl : List ℕ),
    (∀ e ∈ pl.zip (st.map List.length), cnt e.1 + e.2 ≤ upl) →
    (st.zip ((pl.zip (st.map List.length)).map fun e => (e.1, cnt e.1))).all
      (fun e => decide (e.2.2 + e.1.length ≤ upl)) = true
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: st, y :: pl, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h (y, x.length) List.mem_cons_self, fits_zip upl cnt st pl (fun e he => h e (List.mem_cons_of_mem _ he))⟩

theorem progs_ok (upl first D : ℕ) : ∀ (sts : List (List (List SUnit))) (pls : List (List ℕ)) (cnt : ℕ → ℕ),
    PlaceOK upl first D (sts.map fun st => st.map List.length) pls cnt →
    (sts.zip (assignSlots pls (sts.map fun st => st.map List.length) cnt)).all (fun sp => sp.1.length == sp.2.length &&
      (sp.2.getLast?.map (·.1)) == some D && incr (sp.2.map (·.1)) && sp.2.all (fun e => decide (first ≤ e.1)) &&
      (sp.1.zip sp.2).all (fun e => decide (e.2.2 + e.1.length ≤ upl))) = true
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by simp [PlaceOK] at h
  | st :: sts, pl :: pls, cnt, h => by
    simp only [List.map_cons, PlaceOK] at h
    obtain ⟨⟨hlen, hlast, hinc, hfst, hload⟩, hrest⟩ := h
    have hl2 : pl.length = st.length := by simpa using hlen
    have hfst' := map_fst_zipmap cnt pl (st.map List.length) (by simp [hl2])
    simp only [List.map_cons, assignSlots, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, progs_ok upl first D sts pls _ hrest⟩
    · simp [hl2]
    · rw [← List.getLast?_map, hfst', hlast]
      simp
    · rw [hfst']
      exact hinc
    · rw [List.all_eq_true]
      intro e he
      exact decide_eq_true (hfst e.1 (by rw [← hfst']; exact List.mem_map.mpr ⟨e, he, rfl⟩))
    · exact fits_zip upl cnt st pl hload

/-- the slot ranges of the programs, one after another (layer, first slot, end) -/
def Rz : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → List (ℕ × ℕ × ℕ)
  | pl :: pls, sz :: szs, cnt => (pl.zip sz).map (fun e => (e.1, cnt e.1, cnt e.1 + e.2)) ++ Rz pls szs (addLoad pl sz cnt)
  | _, _, _ => []

theorem Rz_ge : ∀ (pls szs : List (List ℕ)) (cnt : ℕ → ℕ), ∀ q ∈ Rz pls szs cnt, cnt q.1 ≤ q.2.1
  | [], _, _, q, hq => by simp [Rz] at hq
  | _ :: _, [], _, q, hq => by simp [Rz] at hq
  | pl :: pls, sz :: szs, cnt, q, hq => by
    simp only [Rz, List.mem_append] at hq
    rcases hq with hq | hq
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hq
      exact le_rfl
    · have h1 := Rz_ge pls szs (addLoad pl sz cnt) q hq
      have h2 : cnt q.1 ≤ addLoad pl sz cnt q.1 := Nat.le_add_right _ _
      omega

theorem Rz_pairwise : ∀ (pls szs : List (List ℕ)) (cnt : ℕ → ℕ), (∀ pl ∈ pls, incr pl = true) →
    (Rz pls szs cnt).Pairwise (fun r q => (q.1 != r.1 || decide (r.2.2 ≤ q.2.1) || decide (q.2.2 ≤ r.2.1)) = true)
  | [], _, _, _ => by simp [Rz]
  | _ :: _, [], _, _ => by simp [Rz]
  | pl :: pls, sz :: szs, cnt, hinc => by
    simp only [Rz]
    rw [List.pairwise_append]
    refine ⟨?_, Rz_pairwise pls szs _ (fun p hp => hinc p (List.mem_cons_of_mem _ hp)), ?_⟩
    · rw [List.pairwise_map]
      exact (pairwise_zip_fst pl sz (incr_pairwise pl (hinc pl List.mem_cons_self))).imp fun {a b} hab => by
        simp [Nat.ne_of_gt hab]
    · intro r hr q hq
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      have hq' := Rz_ge pls szs (addLoad pl sz cnt) q hq
      by_cases hL : q.1 = e.1
      · have h3 := addLoad_ge pl sz cnt e he
        rw [hL] at hq'
        have h4 : cnt e.1 + e.2 ≤ q.2.1 := le_trans h3 hq'
        simp [h4]
      · simp [hL]

theorem disjointRanges_of_pairwise : ∀ (l : List (ℕ × ℕ × ℕ)),
    l.Pairwise (fun r q => (q.1 != r.1 || decide (r.2.2 ≤ q.2.1) || decide (q.2.2 ≤ r.2.1)) = true) →
    disjointRanges l = true
  | [], _ => rfl
  | r :: rs, h => by
    rw [List.pairwise_cons] at h
    simp only [disjointRanges, Bool.and_eq_true, List.all_eq_true]
    exact ⟨h.1, disjointRanges_of_pairwise rs h.2⟩

theorem zipmap_ranges (c : ℕ → ℕ) : ∀ (st : List (List SUnit)) (pl : List ℕ), pl.length = st.length →
    (st.zip ((pl.zip (st.map List.length)).map fun e => (e.1, c e.1))).map
        (fun e => (e.2.1, e.2.2, e.2.2 + e.1.length)) =
      (pl.zip (st.map List.length)).map (fun e => (e.1, c e.1, c e.1 + e.2))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: st, y :: pl, h => by
    simp only [List.map_cons, List.zip_cons_cons]
    rw [zipmap_ranges c st pl (by simpa using h)]

theorem ranges_eq (upl first D : ℕ) : ∀ (sts : List (List (List SUnit))) (pls : List (List ℕ)) (cnt : ℕ → ℕ),
    PlaceOK upl first D (sts.map fun st => st.map List.length) pls cnt →
    (sts.zip (assignSlots pls (sts.map fun st => st.map List.length) cnt)).flatMap
      (fun sp => (sp.1.zip sp.2).map fun e => (e.2.1, e.2.2, e.2.2 + e.1.length)) =
    Rz pls (sts.map fun st => st.map List.length) cnt
  | [], pls, cnt, _ => by cases pls <;> simp [assignSlots, Rz]
  | _ :: _, [], _, h => by simp [PlaceOK] at h
  | st :: sts, pl :: pls, cnt, h => by
    simp only [List.map_cons, PlaceOK] at h
    simp only [List.map_cons, assignSlots, List.zip_cons_cons, List.flatMap_cons, Rz]
    rw [zipmap_ranges cnt st pl (by have := h.1.1; simpa using this)]
    congr 1
    exact ranges_eq upl first D sts pls _ h.2

/-- **a file built from a placement that meets `PlaceOK` is valid** -/
theorem validB_of_placeOK {M : HostC} {Rd : Reading} {lib : AnsLib} (K : List (Prog × List (List SUnit))) (D : ℕ)
    (pls : List (List ℕ)) (hfirst : 1 ≤ Rd.first) (hnd : (K.map fun b => b.1.name).Nodup)
    (hst : ∀ b ∈ K, progStages M Rd lib b.1 = .ok b.2)
    (hpl : PlaceOK M.upl Rd.first D (K.map fun b => b.2.map List.length) pls (fun _ => 0)) :
    File.validB M Rd lib ⟨K.map (·.1), Rd.first, D, K.map (·.2),
      assignSlots pls (K.map fun b => b.2.map List.length) (fun _ => 0)⟩ = true := by
  have hsz : (K.map fun b => b.2.map List.length) = (K.map (·.2)).map fun st => st.map List.length := by
    rw [List.map_map]
    rfl
  rw [hsz] at hpl ⊢
  have hlen := PlaceOK_length _ _ _ _ _ _ hpl
  simp only [File.validB, File.ranges, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp
  · exact decide_eq_true hfirst
  · simp
  · rw [BF.assignSlots_length _ _ _ hlen]
    simp [hlen]
  · rw [List.map_map]
    exact decide_eq_true hnd
  · rw [zip_fst_snd, List.all_eq_true]
    intro b hb
    rw [hst b hb]
    simp
  · exact progs_ok _ _ _ _ _ _ hpl
  · rw [ranges_eq _ _ _ _ _ _ hpl]
    exact disjointRanges_of_pairwise _ (Rz_pairwise _ _ _ (PlaceOK_incr _ _ _ _ _ _ hpl))

/-! ## The least-depth mode: installPlace, placeDown, lateFit -/

theorem lateFit_some (upl lo s : ℕ) (load : ℕ → ℕ) : ∀ (f L L' : ℕ), lateFit upl lo s load f L = some L' →
    lo ≤ L' ∧ L' ≤ L ∧ load L' + s ≤ upl
  | 0, _, _, h => by simp [lateFit] at h
  | f + 1, L, L', h => by
    simp only [lateFit] at h
    split_ifs at h with h1 h2 h3 <;>
      first
        | (cases h; done)
        | (cases h; exact ⟨by omega, le_rfl, by assumption⟩)
        | (obtain ⟨a, b, c⟩ := lateFit_some upl lo s load f (L - 1) L' h; exact ⟨a, by omega, c⟩)

theorem placeDown_some (upl first : ℕ) (load : ℕ → ℕ) (sizes : List ℕ) (hfirst : 1 ≤ first) :
    ∀ (j limit : ℕ) (pl : List ℕ), placeDown upl first load sizes j limit = some pl →
      pl.length = j ∧ incr pl = true ∧ (∀ L ∈ pl, first ≤ L) ∧ (∀ x ∈ pl.getLast?, x ≤ limit) ∧
        ∀ e ∈ pl.zip sizes, load e.1 + e.2 ≤ upl
  | 0, _, pl, h => by
    have h' : some [] = some pl := h
    cases h'
    simp [incr]
  | j + 1, limit, pl, h => by
    simp only [placeDown] at h
    obtain ⟨L, hL, h⟩ := obind_some h
    obtain ⟨below, hbel, h⟩ := obind_some h
    have h' : some (below ++ [L]) = some pl := h
    cases h'
    obtain ⟨hlo, hle, hld⟩ := lateFit_some _ _ _ _ _ _ _ hL
    obtain ⟨h1, h2, h3, h4, h5⟩ := placeDown_some upl first load sizes hfirst j (L - 1) below hbel
    refine ⟨by rw [List.length_append, h1, List.length_singleton], incr_snoc below L h2 (fun x hx => by
      have := h4 x hx
      omega), ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h3 x hx
      · rw [List.mem_singleton] at hx
        omega
    · intro x hx
      simp at hx
      omega
    · intro e he
      rcases zip_snoc_mem below L sizes e he with he' | ⟨he1, he2⟩
      · exact h5 e he'
      · rw [he1, he2, h1]
        exact hld

/-- the layers of one program that installPlace or installFixed places with its writer in D -/
theorem progPlace_of_step (upl first D : ℕ) (load : ℕ → ℕ) (a below : List ℕ) (hfirst : 1 ≤ first) (hD : first ≤ D)
    (h1 : ¬ a.length = 0) (h2 : ¬ load D + a.getLastD 0 > upl)
    (hb : placeDown upl first load a (a.length - 1) (D - 1) = some below) :
    ProgPlaceOK upl first D load a (below ++ [D]) := by
  obtain ⟨hl, hinc, hfst, hlast, hld⟩ := placeDown_some upl first load a hfirst _ _ below hb
  have hne : a ≠ [] := fun h => h1 (by rw [h]; rfl)
  refine ⟨by rw [List.length_append, hl, List.length_singleton]; omega, by simp, incr_snoc below D hinc (fun x hx => by
    have := hlast x hx
    omega), ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hfst x hx
    · rw [List.mem_singleton] at hx
      omega
  · intro e he
    rcases zip_snoc_mem below D a e he with he' | ⟨he1, he2⟩
    · exact hld e he'
    · rw [he1, he2, hl, ← getLastD_eq_getD 0 a hne]
      omega

theorem installPlace_ok (upl first D : ℕ) (hfirst : 1 ≤ first) :
    ∀ (A : List (List ℕ)) (load : ℕ → ℕ) (pls : List (List ℕ)), (A ≠ [] → first ≤ D) →
      installPlace upl first D A load = some pls → PlaceOK upl first D A pls load
  | [], _, pls, _, h => by
    have h' : some [] = some pls := h
    cases h'
    trivial
  | a :: A', load, pls, hD, h => by
    have hD' : first ≤ D := hD (List.cons_ne_nil _ _)
    simp only [installPlace] at h
    by_cases h1 : a.length = 0
    · rw [if_pos h1] at h
      cases h
    by_cases h2 : load D + a.getLastD 0 > upl
    · rw [if_neg h1, if_pos h2] at h
      cases h
    rw [if_neg h1, if_neg h2] at h
    obtain ⟨below, hb, h⟩ := obind_some h
    obtain ⟨r, hr, h⟩ := obind_some h
    have h' : some ((below ++ [D]) :: r) = some pls := h
    cases h'
    have hp := progPlace_of_step upl first D load a below hfirst hD' h1 h2 hb
    simp only [PlaceOK]
    refine ⟨hp, PlaceOK_of_eq (ℓ' := addLoad (below ++ [D]) a load) ?_
      (installPlace_ok upl first D hfirst A' _ r (fun _ => hD') hr)⟩
    intro L
    exact load_eq_pt load (below ++ [D]) a hp.1 L

theorem installPlace_head_ne (upl first D : ℕ) (a : List ℕ) (A : List (List ℕ)) (load : ℕ → ℕ)
    (pls : List (List ℕ)) (h : installPlace upl first D (a :: A) load = some pls) : a.length ≠ 0 := by
  intro h1
  simp only [installPlace] at h
  rw [if_pos h1] at h
  cases h

theorem findPlace_ge (upl first : ℕ) (sizes : List (List ℕ)) :
    ∀ (f L Lt : ℕ) (pl : List (List ℕ)), findPlace upl first sizes f L = some (Lt, pl) → L ≤ Lt
  | 0, _, _, _, h => by simp [findPlace] at h
  | f + 1, L, Lt, pl, h => by
    simp only [findPlace] at h
    split at h
    · cases h
      exact le_rfl
    · have := findPlace_ge upl first sizes f (L + 1) Lt pl h
      omega

theorem builtOf_sublist (M : HostC) (Rd : Reading) (lib : AnsLib) : ∀ (progs : List Prog),
    ((builtOf M Rd lib progs).map (·.1)).Sublist progs
  | [] => by simp [builtOf]
  | P :: ps => by
    have ih := builtOf_sublist M Rd lib ps
    unfold builtOf at ih ⊢
    rw [List.map_cons, List.filterMap_cons]
    cases h : progStages M Rd lib P with
    | ok st =>
      simp only []
      exact ih.cons₂ P
    | error e =>
      simp only []
      exact ih.cons P

theorem builtOf_names_nodup {M : HostC} {Rd : Reading} {lib : AnsLib} {progs : List Prog}
    (hnd : (progs.map (·.name)).Nodup) : ((builtOf M Rd lib progs).map fun b => b.1.name).Nodup := by
  have h := (builtOf_sublist M Rd lib progs).map (·.name)
  rw [List.map_map] at h
  exact hnd.sublist h

theorem valid_none {M : HostC} {Rd : Reading} {lib : AnsLib} {progs : List Prog} {B : Built}
    (hb : buildWith none M Rd lib progs = .ok B) (hfirst : 1 ≤ Rd.first) :
    B.file.validB M Rd lib = true ∧ ∀ P ∈ B.file.progs, P ∈ progs := by
  obtain ⟨hnd, Ltot, place, hfp, hB⟩ := buildWith_none hb
  have hi := findPlace_some _ _ _ _ _ _ _ hfp
  have hge := findPlace_ge _ _ _ _ _ _ _ hfp
  rw [hB]
  refine ⟨validB_of_placeOK _ Ltot place hfirst (builtOf_names_nodup hnd) (fun b hb => (mem_builtOf hb).2) ?_,
    fun P hP => ?_⟩
  · refine installPlace_ok _ _ _ hfirst _ _ _ ?_ hi
    intro hne
    have hne' : builtOf M Rd lib progs ≠ [] := fun h => hne (by rw [h]; rfl)
    obtain ⟨b0, K', hK⟩ := List.exists_cons_of_ne_nil hne'
    have hn0 : (b0.2.map List.length).length ≠ 0 := by
      rw [hK, List.map_cons] at hi
      exact installPlace_head_ne _ _ _ _ _ _ _ hi
    have hlong := (le_foldl_max (fun b : Prog × List (List SUnit) => b.2.length) (builtOf M Rd lib progs) 0).2 b0
      (by rw [hK]; exact List.mem_cons_self)
    try dsimp only at hlong
    simp only [List.length_map] at hn0
    omega
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hP
    exact (mem_builtOf hb).1

/-! ## The fixed-depth mode: installFixed -/

theorem buildProgramP_ne_nil {M : HostC} {Rd : Reading} {lib : AnsLib} {pool : List ℕ} {P : Prog}
    {st : List (List SUnit)} {s : BState} (h : buildProgramP M Rd lib pool P = .ok (st, s)) : st ≠ [] := by
  cases P with
  | A Pa =>
    simp only [buildProgramP, buildProgramA] at h
    split at h
    · obtain ⟨⟨⟨z, labels, layer⟩, s'⟩, _, h2⟩ := bind_ok h
      dsimp only at h2
      obtain ⟨wu, _, h3⟩ := bind_ok h2
      cases h3
      simp
    · cases h
  | B Pb =>
    simp only [buildProgramP, buildProgramB] at h
    split at h
    · obtain ⟨⟨⟨z, labels, layer⟩, s'⟩, _, h2⟩ := bind_ok h
      dsimp only at h2
      obtain ⟨wu, _, h3⟩ := bind_ok h2
      cases h3
      simp
    · cases h

theorem progStages_ne_nil {M : HostC} {Rd : Reading} {lib : AnsLib} {P : Prog} {st : List (List SUnit)}
    (h : progStages M Rd lib P = .ok st) : st ≠ [] := by
  unfold progStages at h
  obtain ⟨⟨st0, s⟩, hb, h2⟩ := bind_ok h
  dsimp only at h2
  split_ifs at h2 <;> try (cases h2; done)
  cases h2
  exact buildProgramP_ne_nil hb

theorem buildWith_some_first {W : ℕ} {M : HostC} {Rd : Reading} {lib : AnsLib} {progs : List Prog} {B : Built}
    (hb : buildWith (some W) M Rd lib progs = .ok B) : Rd.first ≤ W := by
  unfold buildWith at hb
  dsimp only at hb
  split_ifs at hb with c1 c2 c3 <;> try (cases hb; done)
  omega

theorem installFixed_cons (upl first W : ℕ) (hfirst : 1 ≤ first) (nm : String) (sizes : List ℕ)
    (A : List (String × List ℕ)) (load : ℕ → ℕ) (hne : sizes ≠ []) :
    (installFixed upl first W ((nm, sizes) :: A) load).1 = (installFixed upl first W A load).1 ∨
    ∃ below, ¬ load W + sizes.getLastD 0 > upl ∧ placeDown upl first load sizes (sizes.length - 1) (W - 1) = some below ∧
      (installFixed upl first W ((nm, sizes) :: A) load).1 =
        (nm, below ++ [W]) :: (installFixed upl first W A (addLoad (below ++ [W]) sizes load)).1 := by
  simp only [installFixed]
  split_ifs with h1 h2
  · exact Or.inl rfl
  · exact Or.inl rfl
  · cases hpd : placeDown upl first load sizes (sizes.length - 1) (W - 1) with
    | none => exact Or.inl rfl
    | some below =>
      refine Or.inr ⟨below, h2, rfl, ?_⟩
      have hl := (placeDown_some upl first load sizes hfirst _ _ below hpd).1
      have hs : sizes.length ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
      have hlen : (below ++ [W]).length = sizes.length := by
        rw [List.length_append, hl, List.length_singleton]
        omega
      exact congrArg (fun f => (nm, below ++ [W]) :: (installFixed upl first W A f).1)
        (funext fun L => load_eq_pt load (below ++ [W]) sizes hlen L)

theorem fixed_ok (upl first W : ℕ) (hfirst : 1 ≤ first) (hW : first ≤ W) :
    ∀ (A : List (String × List ℕ)) (load : ℕ → ℕ), (A.map (·.1)).Nodup → (∀ a ∈ A, a.2 ≠ []) →
      PlaceOK upl first W
        ((A.filter fun a => (installFixed upl first W A load).1.any (·.1 == a.1)).map (·.2))
        ((A.filter fun a => (installFixed upl first W A load).1.any (·.1 == a.1)).map
          fun a => (((installFixed upl first W A load).1).lookup a.1).getD [])
        load
  | [], _, _, _ => by simp [installFixed, PlaceOK]
  | (nm, sizes) :: A', load, hnd, hne => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hne' : ∀ a ∈ A', a.2 ≠ [] := fun a ha => hne a (List.mem_cons_of_mem _ ha)
    have hs : sizes ≠ [] := hne (nm, sizes) List.mem_cons_self
    have hna : ∀ a ∈ A', a.1 ≠ nm := fun a ha h => hnd.1 (h ▸ List.mem_map.mpr ⟨a, ha, rfl⟩)
    have hanyA : ∀ (ℓ : ℕ → ℕ), (installFixed upl first W A' ℓ).1.any (fun x => x.1 == nm) = false := by
      intro ℓ
      rw [List.any_eq_false]
      intro e he hb
      exact hnd.1 ((beq_iff_eq.mp hb) ▸ installFixed_names upl first W A' ℓ e he)
    rcases installFixed_cons upl first W hfirst nm sizes A' load hs with hc | ⟨below, h2, hpd, hc⟩
    · rw [hc]
      have hf : ((nm, sizes) :: A').filter (fun a => (installFixed upl first W A' load).1.any (·.1 == a.1)) =
          A'.filter (fun a => (installFixed upl first W A' load).1.any (·.1 == a.1)) := by
        rw [List.filter_cons_of_neg (by
          intro h
          have h' : (installFixed upl first W A' load).1.any (fun x => x.1 == nm) = true := h
          rw [hanyA load] at h'
          cases h')]
      rw [hf]
      exact fixed_ok upl first W hfirst hW A' load hnd.2 hne'
    · rw [hc]
      have hf : ((nm, sizes) :: A').filter
            (fun a => ((nm, below ++ [W]) :: (installFixed upl first W A' (addLoad (below ++ [W]) sizes load)).1).any
              (·.1 == a.1)) =
          (nm, sizes) :: A'.filter
            (fun a => (installFixed upl first W A' (addLoad (below ++ [W]) sizes load)).1.any (·.1 == a.1)) := by
        rw [List.filter_cons_of_pos (by simp)]
        congr 1
        apply List.filter_congr
        intro a ha
        simp [beq_eq_false_iff_ne.mpr (Ne.symm (hna a ha))]
      rw [hf]
      have hlk : (A'.filter (fun a => (installFixed upl first W A' (addLoad (below ++ [W]) sizes load)).1.any
            (·.1 == a.1))).map
          (fun a => (((nm, below ++ [W]) :: (installFixed upl first W A' (addLoad (below ++ [W]) sizes load)).1).lookup
            a.1).getD []) =
          (A'.filter (fun a => (installFixed upl first W A' (addLoad (below ++ [W]) sizes load)).1.any
            (·.1 == a.1))).map
          (fun a => (((installFixed upl first W A' (addLoad (below ++ [W]) sizes load)).1).lookup a.1).getD []) := by
        apply List.map_congr_left
        intro a ha
        have h' : (a.1 == nm) = false := beq_eq_false_iff_ne.mpr (hna a (List.mem_filter.mp ha).1)
        simp [List.lookup, h']
      simp only [List.map_cons, PlaceOK]
      rw [hlk]
      have hhead : (((nm, below ++ [W]) :: (installFixed upl first W A' (addLoad (below ++ [W]) sizes load)).1).lookup
          nm).getD [] = below ++ [W] := by
        simp [List.lookup]
      rw [hhead]
      exact ⟨progPlace_of_step upl first W load sizes below hfirst hW (fun h => hs (List.eq_nil_of_length_eq_zero h))
        h2 hpd, fixed_ok upl first W hfirst hW A' _ hnd.2 hne'⟩

theorem valid_some {W : ℕ} {M : HostC} {Rd : Reading} {lib : AnsLib} {progs : List Prog} {B : Built}
    (hb : buildWith (some W) M Rd lib progs = .ok B) (hfirst : 1 ≤ Rd.first) :
    B.file.validB M Rd lib = true ∧ ∀ P ∈ B.file.progs, P ∈ progs := by
  obtain ⟨hnd, hB⟩ := buildWith_some hb
  have hW := buildWith_some_first hb
  have hndb := builtOf_names_nodup (M := M) (Rd := Rd) (lib := lib) hnd
  have hA := fixed_ok M.upl Rd.first W hfirst hW
    ((builtOf M Rd lib progs).map fun b => (b.1.name, b.2.map List.length)) (fun _ => 0)
    (by rw [List.map_map]; exact hndb)
    (by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have := progStages_ne_nil (mem_builtOf hb).2
      simpa using this)
  rw [List.filter_map, List.map_map, List.map_map] at hA
  have hsub : (fixedKept W M Rd lib progs).Sublist (builtOf M Rd lib progs) := List.filter_sublist
  rw [hB]
  refine ⟨validB_of_placeOK (fixedKept W M Rd lib progs) W _ hfirst ?_ ?_ hA, fun P hP => ?_⟩
  · exact hndb.sublist (hsub.map _)
  · intro b hb
    exact (mem_builtOf (hsub.subset hb)).2
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hP
    exact (mem_builtOf (hsub.subset hb)).1

end BV

/-- **(C1) Every file that the compiler returns is valid**, in both modes, and holds only programs of its list: the statement of
`VC.buildFile_valid` (VC.Lemmas), word for word -/
theorem buildFile_valid' {M : HostC} {Rd : Reading} {lib : AnsLib} {W : Option ℕ} {progs : List Prog} {B : Built}
    (hb : buildWith W M Rd lib progs = .ok B) (hfirst : 1 ≤ Rd.first) :
    B.file.validB M Rd lib = true ∧ ∀ P ∈ B.file.progs, P ∈ progs := by
  cases W with
  | none => exact BV.valid_none hb hfirst
  | some W => exact BV.valid_some hb hfirst

end VC
