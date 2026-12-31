/-
VC.BuildFacts: facts about the compiler's files (VC.File: buildWith, installPlace, installFixed, assignSlots).
* `removal_last'`: in the least-depth mode, if installing P after Ps needs no further layer, zeroing P's slots gives exactly the
  file of Ps.
* `removal_last_fixed'`: in the fixed-depth mode, installing P after Ps only appends: zeroing P's slots gives exactly the file of
  Ps, and a refused P leaves the file of Ps.
Both rest on one observation: the compiler handles the programs one after another (the list of built programs, the placement
`installPlace` / `installFixed`, the slots `assignSlots`), so a program appended to the list appends its own entries and changes no
entry of the programs before it.
-/
import VC.File

namespace VC

namespace BF

/-! ## Lists -/

theorem eraseIdx_snoc {α : Type} : ∀ (l : List α) (x : α), (l ++ [x]).eraseIdx l.length = l
  | [], _ => rfl
  | a :: l, x => by
    simp only [List.cons_append, List.length_cons, List.eraseIdx_cons_succ]
    rw [eraseIdx_snoc l x]

theorem eraseIdx_snoc' {α : Type} (l : List α) (x : α) (n : ℕ) (h : l.length = n) : (l ++ [x]).eraseIdx n = l := by
  subst h
  exact eraseIdx_snoc l x

theorem not_mem_of_nodup_snoc {α : Type} : ∀ (l : List α) (x : α), (l ++ [x]).Nodup → x ∉ l
  | [], _, _ => List.not_mem_nil
  | a :: l, x, h => by
    rw [List.cons_append, List.nodup_cons] at h
    intro hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1 (by simp)
    · exact not_mem_of_nodup_snoc l x h.2 hx'

theorem obind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} (h : (x >>= f) = some b) :
    ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem obind_of_some {α β : Type} {x : Option α} {f : α → Option β} {a : α} {b : β} (hx : x = some a)
    (hf : f a = some b) : (x >>= f) = some b := by
  rw [hx]
  exact hf

theorem lookup_snoc_ne {β : Type} (k n : String) (v : β) (h : n ≠ k) :
    ∀ l : List (String × β), (l ++ [(k, v)]).lookup n = l.lookup n
  | [] => by
    have hb : (n == k) = false := beq_eq_false_iff_ne.mpr h
    simp [List.lookup, hb]
  | (a, b) :: l => by
    simp only [List.cons_append, List.lookup]
    split
    · rfl
    · exact lookup_snoc_ne k n v h l

/-! ## The placement in the least-depth mode -/

theorem findPlace_some (upl first : ℕ) (sizes : List (List ℕ)) :
    ∀ (f L Lt : ℕ) (pl : List (List ℕ)), findPlace upl first sizes f L = some (Lt, pl) →
      installPlace upl first Lt sizes (fun _ => 0) = some pl
  | 0, _, _, _, h => by simp [findPlace] at h
  | f + 1, L, Lt, pl, h => by
    simp only [findPlace] at h
    split at h
    · rename_i pl' hpl
      cases h
      exact hpl
    · exact findPlace_some upl first sizes f (L + 1) Lt pl h

theorem installPlace_length (upl first Ltot : ℕ) :
    ∀ (A : List (List ℕ)) (load : ℕ → ℕ) (pl : List (List ℕ)),
      installPlace upl first Ltot A load = some pl → pl.length = A.length
  | [], _, pl, h => by
    have h' : some [] = some pl := h
    cases h'
    rfl
  | a :: A', load, pl, h => by
    simp only [installPlace] at h
    by_cases h1 : a.length = 0
    · rw [if_pos h1] at h
      cases h
    by_cases h2 : load Ltot + a.getLastD 0 > upl
    · rw [if_neg h1, if_pos h2] at h
      cases h
    rw [if_neg h1, if_neg h2] at h
    obtain ⟨below, _, h⟩ := obind_some h
    obtain ⟨r, hr, h⟩ := obind_some h
    have h' : some ((below ++ [Ltot]) :: r) = some pl := h
    cases h'
    simp only [List.length_cons]
    rw [installPlace_length upl first Ltot A' _ r hr]

/-- `installPlace` on a list with one more program: the places of the programs before it do not change -/
theorem installPlace_snoc (upl first Ltot : ℕ) (s : List ℕ) :
    ∀ (A : List (List ℕ)) (load : ℕ → ℕ) (pl : List (List ℕ)),
      installPlace upl first Ltot (A ++ [s]) load = some pl →
        ∃ p q, installPlace upl first Ltot A load = some p ∧ pl = p ++ [q]
  | [], load, pl, h => by
    simp only [List.nil_append, installPlace] at h
    by_cases h1 : s.length = 0
    · rw [if_pos h1] at h
      cases h
    by_cases h2 : load Ltot + s.getLastD 0 > upl
    · rw [if_neg h1, if_pos h2] at h
      cases h
    rw [if_neg h1, if_neg h2] at h
    obtain ⟨below, _, h⟩ := obind_some h
    have h' : some [below ++ [Ltot]] = some pl := h
    cases h'
    exact ⟨[], below ++ [Ltot], rfl, rfl⟩
  | a :: A', load, pl, h => by
    simp only [List.cons_append, installPlace] at h
    by_cases h1 : a.length = 0
    · rw [if_pos h1] at h
      cases h
    by_cases h2 : load Ltot + a.getLastD 0 > upl
    · rw [if_neg h1, if_pos h2] at h
      cases h
    rw [if_neg h1, if_neg h2] at h
    obtain ⟨below, hb, h⟩ := obind_some h
    obtain ⟨r, hr, h⟩ := obind_some h
    obtain ⟨p, q, hp, rfl⟩ := installPlace_snoc upl first Ltot s A' _ r hr
    refine ⟨(below ++ [Ltot]) :: p, q, ?_, ?_⟩
    · simp only [installPlace]
      rw [if_neg h1, if_neg h2]
      exact obind_of_some hb (obind_of_some hp rfl)
    · have h' : some ((below ++ [Ltot]) :: (p ++ [q])) = some pl := h
      cases h'
      rfl

/-! ## The slots -/

theorem assignSlots_length : ∀ (P S : List (List ℕ)) (cnt : ℕ → ℕ), P.length = S.length →
    (assignSlots P S cnt).length = P.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | p :: P, t :: S, cnt, h => by
    simp only [assignSlots, List.length_cons]
    rw [assignSlots_length P S _ (by simpa using h)]

theorem assignSlots_snoc : ∀ (P S : List (List ℕ)) (cnt : ℕ → ℕ) (q s : List ℕ), P.length = S.length →
    ∃ x, assignSlots (P ++ [q]) (S ++ [s]) cnt = assignSlots P S cnt ++ [x]
  | [], [], cnt, q, s, _ => ⟨(q.zip s).map fun e => (e.1, cnt e.1), rfl⟩
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | p :: P, t :: S, cnt, q, s, h => by
    obtain ⟨x, hx⟩ := assignSlots_snoc P S
      (fun L => cnt L + ((p.zip t).filter fun e => e.1 == L).foldl (fun a e => a + e.2) 0) q s (by simpa using h)
    refine ⟨x, ?_⟩
    simp only [List.cons_append, assignSlots]
    rw [hx]

/-! ## The placement in the fixed-depth mode -/

/-- the loads of the gate layers after `installFixed` has handled a list of programs -/
def fixedLoad (upl first W : ℕ) : List (String × List ℕ) → (ℕ → ℕ) → (ℕ → ℕ)
  | [], load => load
  | (_, sizes) :: rest, load =>
    let n := sizes.length
    if first + n - 1 > W then fixedLoad upl first W rest load
    else if load W + sizes.getLastD 0 > upl then fixedLoad upl first W rest load
    else match placeDown upl first load sizes (n - 1) (W - 1) with
      | none => fixedLoad upl first W rest load
      | some below =>
        let pl := below ++ [W]
        let load' : ℕ → ℕ := fun L =>
          load L + ((List.range n).filter fun j => pl.getD j 0 = L).foldl (fun a j => a + sizes.getD j 0) 0
        fixedLoad upl first W rest load'

theorem installFixed_append (upl first W : ℕ) (B : List (String × List ℕ)) :
    ∀ (A : List (String × List ℕ)) (load : ℕ → ℕ),
      (installFixed upl first W (A ++ B) load).1 =
        (installFixed upl first W A load).1 ++ (installFixed upl first W B (fixedLoad upl first W A load)).1
  | [], load => by simp [installFixed, fixedLoad]
  | (nm, sizes) :: rest, load => by
    simp only [List.cons_append, installFixed, fixedLoad]
    split_ifs with h1 h2
    · exact installFixed_append upl first W B rest load
    · exact installFixed_append upl first W B rest load
    · cases hpd : placeDown upl first load sizes (sizes.length - 1) (W - 1) with
      | none => exact installFixed_append upl first W B rest load
      | some below =>
        show (nm, below ++ [W]) :: (installFixed upl first W (rest ++ B) _).1 =
          ((nm, below ++ [W]) :: (installFixed upl first W rest _).1) ++
            (installFixed upl first W B (fixedLoad upl first W rest _)).1
        rw [installFixed_append upl first W B rest]
        rfl

theorem installFixed_single (upl first W : ℕ) (nm : String) (sizes : List ℕ) (load : ℕ → ℕ) :
    (installFixed upl first W [(nm, sizes)] load).1 = [] ∨
      ∃ pl, (installFixed upl first W [(nm, sizes)] load).1 = [(nm, pl)] := by
  simp only [installFixed]
  split_ifs with h1 h2
  · exact Or.inl rfl
  · exact Or.inl rfl
  · cases placeDown upl first load sizes (sizes.length - 1) (W - 1) with
    | none => exact Or.inl rfl
    | some below => exact Or.inr ⟨below ++ [W], rfl⟩

theorem installFixed_names (upl first W : ℕ) :
    ∀ (A : List (String × List ℕ)) (load : ℕ → ℕ), ∀ e ∈ (installFixed upl first W A load).1, e.1 ∈ A.map (·.1)
  | [], _, e, he => by simp [installFixed] at he
  | (nm, sizes) :: rest, load, e, he => by
    simp only [installFixed] at he
    split_ifs at he with h1 h2
    · exact List.mem_cons_of_mem _ (installFixed_names upl first W rest load e he)
    · exact List.mem_cons_of_mem _ (installFixed_names upl first W rest load e he)
    · cases hpd : placeDown upl first load sizes (sizes.length - 1) (W - 1) with
      | none =>
        rw [hpd] at he
        exact List.mem_cons_of_mem _ (installFixed_names upl first W rest load e he)
      | some below =>
        rw [hpd] at he
        rcases List.mem_cons.mp he with rfl | he'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (installFixed_names upl first W rest _ e he')

/-! ## What the compiler builds -/

/-- the programs of a list that the templates build, with their stages, as `buildWith` lists them -/
def builtOf (M : HostC) (Rd : Reading) (lib : AnsLib) (progs : List Prog) : List (Prog × List (List SUnit)) :=
  List.filterMap (fun r => match r.2 with
    | Except.ok st => some (r.1, st)
    | Except.error _ => none) (List.map (fun P => (P, progStages M Rd lib P)) progs)

theorem mem_builtOf {M : HostC} {Rd : Reading} {lib : AnsLib} {progs : List Prog} {b : Prog × List (List SUnit)}
    (h : b ∈ builtOf M Rd lib progs) : b.1 ∈ progs ∧ progStages M Rd lib b.1 = .ok b.2 := by
  unfold builtOf at h
  rw [List.mem_filterMap] at h
  obtain ⟨r, hr, hfr⟩ := h
  rw [List.mem_map] at hr
  obtain ⟨Q, hQ, rfl⟩ := hr
  revert hfr
  cases hq : progStages M Rd lib Q with
  | ok st =>
    intro hfr
    have e : some (Q, st) = some b := hfr
    cases e
    exact ⟨hQ, hq⟩
  | error e =>
    intro hfr
    cases hfr

theorem builtOf_snoc_ok {M : HostC} {Rd : Reading} {lib : AnsLib} (Ps : List Prog) {P : Prog} {st : List (List SUnit)}
    (h : progStages M Rd lib P = .ok st) : builtOf M Rd lib (Ps ++ [P]) = builtOf M Rd lib Ps ++ [(P, st)] := by
  unfold builtOf
  rw [List.map_append, List.filterMap_append]
  congr 1
  simp [h]

theorem builtOf_snoc_err {M : HostC} {Rd : Reading} {lib : AnsLib} (Ps : List Prog) {P : Prog} {e : String}
    (h : progStages M Rd lib P = .error e) : builtOf M Rd lib (Ps ++ [P]) = builtOf M Rd lib Ps := by
  unfold builtOf
  rw [List.map_append, List.filterMap_append]
  simp [h]

theorem buildWith_none {M : HostC} {Rd : Reading} {lib : AnsLib} {progs : List Prog} {B : Built}
    (hb : buildWith none M Rd lib progs = .ok B) :
    (progs.map (·.name)).Nodup ∧ ∃ (Ltot : ℕ) (place : List (List ℕ)),
      findPlace M.upl Rd.first ((builtOf M Rd lib progs).map fun b => b.2.map List.length)
        (Rd.first + 40 - (Rd.first + (builtOf M Rd lib progs).foldl (fun m b => max m b.2.length) 0 - 1))
        (Rd.first + (builtOf M Rd lib progs).foldl (fun m b => max m b.2.length) 0 - 1) = some (Ltot, place) ∧
      B.file = ⟨(builtOf M Rd lib progs).map (·.1), Rd.first, Ltot, (builtOf M Rd lib progs).map (·.2),
        assignSlots place ((builtOf M Rd lib progs).map fun b => b.2.map List.length) (fun _ => 0)⟩ := by
  unfold buildWith at hb
  dsimp only at hb
  split_ifs at hb with c1 c2 <;> try (cases hb; done)
  split at hb
  · rename_i Ltot place hfp
    cases hb
    exact ⟨by simpa using c1, Ltot, place, hfp, rfl⟩
  · cases hb

/-- the programs that `installFixed` places, by name -/
def fixedPlaced (W : ℕ) (M : HostC) (Rd : Reading) (lib : AnsLib) (progs : List Prog) : List (String × List ℕ) :=
  (installFixed M.upl Rd.first W ((builtOf M Rd lib progs).map fun b => (b.1.name, b.2.map List.length))
    (fun _ => 0)).1

/-- the built programs that `installFixed` places -/
def fixedKept (W : ℕ) (M : HostC) (Rd : Reading) (lib : AnsLib) (progs : List Prog) : List (Prog × List (List SUnit)) :=
  (builtOf M Rd lib progs).filter fun b => (fixedPlaced W M Rd lib progs).any (·.1 == b.1.name)

theorem buildWith_some {W : ℕ} {M : HostC} {Rd : Reading} {lib : AnsLib} {progs : List Prog} {B : Built}
    (hb : buildWith (some W) M Rd lib progs = .ok B) :
    (progs.map (·.name)).Nodup ∧
      B.file = ⟨(fixedKept W M Rd lib progs).map (·.1), Rd.first, W, (fixedKept W M Rd lib progs).map (·.2),
        assignSlots ((fixedKept W M Rd lib progs).map fun b => ((fixedPlaced W M Rd lib progs).lookup b.1.name).getD [])
          ((fixedKept W M Rd lib progs).map fun b => b.2.map List.length) (fun _ => 0)⟩ := by
  unfold buildWith at hb
  dsimp only at hb
  split_ifs at hb with c1 c2 c3 <;> try (cases hb; done)
  cases hb
  exact ⟨by simpa using c1, rfl⟩

end BF

/-! ## Removal of the last program -/

/-- **(T3b) Byte-identical removal of the last program**: the statement of `VC.removal_last` (VC.Statement), word for word -/
theorem removal_last' {M : HostC} {Rd : Reading} {lib : AnsLib} {Ps : List Prog} {P : Prog} {B1 B0 : Built}
    (hb1 : buildFile M Rd lib (Ps ++ [P]) = .ok B1) (hb0 : buildFile M Rd lib Ps = .ok B0) (hP : P ∈ B1.file.progs)
    (hd : B1.file.depth = B0.file.depth) :
    B1.file.zero (B1.file.progs.length - 1) = B0.file ∧
      (B1.file.zero (B1.file.progs.length - 1)).layerSlots = B0.file.layerSlots := by
  obtain ⟨hnd, L1, pl1, hf1, hB1⟩ := BF.buildWith_none hb1
  obtain ⟨-, L0, pl0, hf0, hB0⟩ := BF.buildWith_none hb0
  have hnd' : (Ps.map (·.name) ++ [P.name]).Nodup := by simpa using hnd
  have hPname : P.name ∉ Ps.map (·.name) := BF.not_mem_of_nodup_snoc _ _ hnd'
  have hPn : P ∉ Ps := fun hm => hPname (List.mem_map.mpr ⟨P, hm, rfl⟩)
  -- P is built (it is in the file and not in Ps)
  obtain ⟨st, hst⟩ : ∃ st, progStages M Rd lib P = .ok st := by
    cases h : progStages M Rd lib P with
    | ok st => exact ⟨st, rfl⟩
    | error e =>
      exfalso
      rw [hB1, BF.builtOf_snoc_err Ps h] at hP
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hP
      exact hPn (BF.mem_builtOf hb).1
  have hbt := BF.builtOf_snoc_ok Ps hst
  rw [hbt] at hf1 hB1
  have hL : L1 = L0 := by
    rw [hB1, hB0] at hd
    exact hd
  subst hL
  -- the placement of Ps ++ [P] at depth L1 extends that of Ps
  have hi1 := BF.findPlace_some _ _ _ _ _ _ _ hf1
  have hi0 := BF.findPlace_some _ _ _ _ _ _ _ hf0
  rw [List.map_append] at hi1
  obtain ⟨p, q, hp, rfl⟩ := BF.installPlace_snoc _ _ _ _ _ _ _ hi1
  have hpp : p = pl0 := Option.some.inj (hp.symm.trans hi0)
  subst hpp
  have hlen_p : p.length = (BF.builtOf M Rd lib Ps).length := by
    rw [BF.installPlace_length _ _ _ _ _ _ hp, List.length_map]
  obtain ⟨x, hx⟩ := BF.assignSlots_snoc p ((BF.builtOf M Rd lib Ps).map fun b => b.2.map List.length) (fun _ => 0) q
    (st.map List.length) (by rw [hlen_p, List.length_map])
  have hlen_a : (assignSlots p ((BF.builtOf M Rd lib Ps).map fun b => b.2.map List.length) (fun _ => 0)).length =
      (BF.builtOf M Rd lib Ps).length := by
    rw [BF.assignSlots_length _ _ _ (by rw [hlen_p, List.length_map]), hlen_p]
  have key : B1.file.zero (B1.file.progs.length - 1) = B0.file := by
    rw [hB1, hB0]
    simp only [File.zero, List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_map,
      List.length_singleton, Nat.add_sub_cancel]
    rw [hx, BF.eraseIdx_snoc' _ _ _ (by simp), BF.eraseIdx_snoc' _ _ _ (by simp), BF.eraseIdx_snoc' _ _ _ hlen_a]
  exact ⟨key, by rw [key]⟩

/-- **(T3b, fixed depth) Byte-identical removal at every installation**: the statement of `VC.removal_last_fixed`
(VC.Statement), word for word -/
theorem removal_last_fixed' {M : HostC} {Rd : Reading} {lib : AnsLib} {W : ℕ} {Ps : List Prog} {P : Prog} {B1 B0 : Built}
    (hb1 : buildFileAt W M Rd lib (Ps ++ [P]) = .ok B1) (hb0 : buildFileAt W M Rd lib Ps = .ok B0) :
    (P ∈ B1.file.progs → B1.file.zero (B1.file.progs.length - 1) = B0.file) ∧ (P ∉ B1.file.progs → B1.file = B0.file) := by
  obtain ⟨hnd, hB1⟩ := BF.buildWith_some hb1
  obtain ⟨-, hB0⟩ := BF.buildWith_some hb0
  have hnd' : (Ps.map (·.name) ++ [P.name]).Nodup := by simpa using hnd
  have hPname : P.name ∉ Ps.map (·.name) := BF.not_mem_of_nodup_snoc _ _ hnd'
  have hPn : P ∉ Ps := fun hm => hPname (List.mem_map.mpr ⟨P, hm, rfl⟩)
  -- the names of the built programs of Ps, and the names placed for Ps, differ from P's
  have hbtn : ∀ b ∈ BF.builtOf M Rd lib Ps, b.1.name ≠ P.name := fun b hb he =>
    hPname (List.mem_map.mpr ⟨b.1, (BF.mem_builtOf hb).1, he⟩)
  have hpln : ∀ e ∈ BF.fixedPlaced W M Rd lib Ps, e.1 ≠ P.name := by
    intro e he heq
    have h1 := BF.installFixed_names _ _ _ _ _ e he
    rw [List.map_map, List.mem_map] at h1
    obtain ⟨b, hb, hbe⟩ := h1
    exact hbtn b hb (hbe.trans heq)
  have hany : (BF.fixedPlaced W M Rd lib Ps).any (fun x => x.1 == P.name) = false := by
    rw [List.any_eq_false]
    intro e he hb
    exact hpln e he (beq_iff_eq.mp hb)
  -- a program of the file of Ps is a program of Ps
  have hkept : ∀ b ∈ BF.fixedKept W M Rd lib Ps, b ∈ BF.builtOf M Rd lib Ps := fun b hb => (List.mem_filter.mp hb).1
  cases hs : progStages M Rd lib P with
  | error e =>
    -- P is not built: the two files are the same
    have hbt := BF.builtOf_snoc_err Ps hs
    have hfp : BF.fixedPlaced W M Rd lib (Ps ++ [P]) = BF.fixedPlaced W M Rd lib Ps := by
      unfold BF.fixedPlaced
      rw [hbt]
    have hfk : BF.fixedKept W M Rd lib (Ps ++ [P]) = BF.fixedKept W M Rd lib Ps := by
      unfold BF.fixedKept
      rw [hfp, hbt]
    have heq : B1.file = B0.file := by rw [hB1, hB0, hfk, hfp]
    refine ⟨fun hP => ?_, fun _ => heq⟩
    exfalso
    rw [heq, hB0] at hP
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hP
    exact hPn (BF.mem_builtOf (hkept b hb)).1
  | ok st =>
    have hbt := BF.builtOf_snoc_ok Ps hs
    have hfp : BF.fixedPlaced W M Rd lib (Ps ++ [P]) = BF.fixedPlaced W M Rd lib Ps ++
        (installFixed M.upl Rd.first W [(P.name, st.map List.length)]
          (BF.fixedLoad M.upl Rd.first W ((BF.builtOf M Rd lib Ps).map fun b => (b.1.name, b.2.map List.length))
            (fun _ => 0))).1 := by
      unfold BF.fixedPlaced
      rw [hbt, List.map_append]
      exact BF.installFixed_append _ _ _ _ _ _
    rcases BF.installFixed_single M.upl Rd.first W P.name (st.map List.length)
        (BF.fixedLoad M.upl Rd.first W ((BF.builtOf M Rd lib Ps).map fun b => (b.1.name, b.2.map List.length))
          (fun _ => 0)) with hX | ⟨pl, hX⟩
    · -- P does not fit: refused, the two files are the same
      rw [hX, List.append_nil] at hfp
      have hfk : BF.fixedKept W M Rd lib (Ps ++ [P]) = BF.fixedKept W M Rd lib Ps := by
        unfold BF.fixedKept
        rw [hfp, hbt, List.filter_append]
        simp [hany]
      have heq : B1.file = B0.file := by rw [hB1, hB0, hfk, hfp]
      refine ⟨fun hP => ?_, fun _ => heq⟩
      exfalso
      rw [heq, hB0] at hP
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hP
      exact hPn (BF.mem_builtOf (hkept b hb)).1
    · -- P is placed: its entries come last
      rw [hX] at hfp
      have hfk : BF.fixedKept W M Rd lib (Ps ++ [P]) = BF.fixedKept W M Rd lib Ps ++ [(P, st)] := by
        unfold BF.fixedKept
        rw [hfp, hbt, List.filter_append]
        congr 1
        · apply List.filter_congr
          intro b hb
          rw [List.any_append]
          simp [beq_eq_false_iff_ne.mpr (Ne.symm (hbtn b hb))]
        · simp
      have hpl : (BF.fixedKept W M Rd lib Ps).map
            (fun b => ((BF.fixedPlaced W M Rd lib Ps ++ [(P.name, pl)]).lookup b.1.name).getD []) =
          (BF.fixedKept W M Rd lib Ps).map (fun b => ((BF.fixedPlaced W M Rd lib Ps).lookup b.1.name).getD []) := by
        apply List.map_congr_left
        intro b hb
        rw [BF.lookup_snoc_ne _ _ _ (hbtn b (hkept b hb))]
      obtain ⟨x, hx⟩ := BF.assignSlots_snoc
        ((BF.fixedKept W M Rd lib Ps).map fun b => ((BF.fixedPlaced W M Rd lib Ps).lookup b.1.name).getD [])
        ((BF.fixedKept W M Rd lib Ps).map fun b => b.2.map List.length) (fun _ => 0)
        (((BF.fixedPlaced W M Rd lib Ps ++ [(P.name, pl)]).lookup P.name).getD []) (st.map List.length) (by simp)
      have hlen_a : (assignSlots
          ((BF.fixedKept W M Rd lib Ps).map fun b => ((BF.fixedPlaced W M Rd lib Ps).lookup b.1.name).getD [])
          ((BF.fixedKept W M Rd lib Ps).map fun b => b.2.map List.length) (fun _ => 0)).length =
          (BF.fixedKept W M Rd lib Ps).length := by
        rw [BF.assignSlots_length _ _ _ (by simp)]
        simp
      have key : B1.file.zero (B1.file.progs.length - 1) = B0.file := by
        rw [hB1, hB0, hfk, hfp]
        simp only [File.zero, List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_map,
          List.length_singleton, Nat.add_sub_cancel]
        rw [hpl, hx, BF.eraseIdx_snoc' _ _ _ (by simp), BF.eraseIdx_snoc' _ _ _ (by simp),
          BF.eraseIdx_snoc' _ _ _ hlen_a]
      refine ⟨fun _ => key, fun hP => absurd ?_ hP⟩
      rw [hB1, hfk]
      simp

end VC
