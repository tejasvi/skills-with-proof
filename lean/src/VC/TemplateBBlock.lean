/-
VC.TemplateBBlock: pieces of lemma S1 (gate_block_ok: every gate layer of a valid file passes the earlier paper's block check).
* the bits of an exact bf16 value (`qBits`) stand for that value and are finite (`qBits_val`, `finB_qBits`), with the size |x| 2^300
  in the check's units (`magU_qBits`);
* `rowOf` keeps the nonzero entries of a row (`rowOf_perm`), so its size is the sum of their sizes (`restSum_rowOf`) and its entries
  are finite (`rowOf_finB`);
* a unit that `mkUnit` makes satisfies its veto inequality with its own exponent (`mkUnit_veto`), so its gate row meets the block
  check's gate condition (`gateOK_unit`).
-/
import VC.File
import VC.TemplateB
import VC.TemplateBWriterB16
import Cert.BlockOKThm

open NetSem NetSem2 B16

namespace VC.TB

open VC

/-! ## The bits of an exact value -/

theorem qBits_val (x : ℚ) (h : qOk x = true) : (Cert.bv (qBits x)).fin ∧ (Cert.bv (qBits x)).val = (x : ℝ) := by
  by_cases hx : x = 0
  · subst hx
    have h0 : qBits 0 = 0 := by unfold qBits; simp
    rw [h0, Cert.bv_zero]
    exact ⟨by decide, by rw [NetSem2.val_zero16]; simp⟩
  · unfold qOk at h
    simp only [Bool.or_eq_true, beq_iff_eq, hx, false_or, Bool.and_eq_true] at h
    obtain ⟨hden, henc⟩ := h
    have hq : qBits x = Cert.encode x.num (-(Nat.log2 x.den : ℤ)) := by unfold qBits; rw [if_neg hx]
    have hb : Cert.bv (qBits x) = Cert.encB x.num (-(Nat.log2 x.den : ℤ)) := by rw [hq]; rfl
    obtain ⟨h1, h2⟩ := Cert.encode_val _ _ henc
    rw [hb]
    refine ⟨h1, ?_⟩
    rw [h2]
    have hcast : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := Rat.cast_def x
    have hden' : (x.den : ℝ) = (2:ℝ) ^ (Nat.log2 x.den) := by exact_mod_cast hden
    rw [hcast, hden', zpow_neg, zpow_natCast, div_eq_mul_inv]

theorem finB_of_fin (b : ℕ) (h : (Cert.bv b).fin) : Cert.finB b = true := by
  unfold Cert.finB
  unfold B16.fin B16.ex Cert.bv at h
  rw [BitVec.toNat_ofNat] at h
  simpa using h

theorem finB_qBits (x : ℚ) (h : qOk x = true) : Cert.finB (qBits x) = true := finB_of_fin _ (qBits_val x h).1

theorem magU_qBits (x : ℚ) (h : qOk x = true) : (Cert.magU (qBits x) : ℝ) = |(x : ℝ)| * (2:ℝ) ^ (300:ℤ) := by
  have h1 := Cert.abs_val_bv (qBits x)
  rw [(qBits_val x h).2] at h1
  rw [h1, mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  norm_num

/-! ## Rows as written -/

theorem insCol_perm (e : ℕ × ℚ) : ∀ acc : List (ℕ × ℚ), (insCol e acc).Perm (e :: acc)
  | [] => List.Perm.refl _
  | f :: fs => by
    unfold insCol
    split
    · exact List.Perm.refl _
    · exact ((insCol_perm e fs).cons f).trans (List.Perm.swap e f fs)

theorem foldl_insCol_perm : ∀ (l acc : List (ℕ × ℚ)), (l.foldl (fun acc e => insCol e acc) acc).Perm (l.reverse ++ acc)
  | [], acc => by simp
  | e :: l, acc => by
    rw [List.foldl_cons]
    refine (foldl_insCol_perm l (insCol e acc)).trans ?_
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact (insCol_perm e acc).append_left _

/-- **`rowOf` keeps the nonzero entries** (in another order) -/
theorem rowOf_perm (l : List (ℕ × ℚ)) :
    (rowOf l).Perm ((l.filter fun e => e.2 ≠ 0).map fun e => (e.1, qBits e.2)) := by
  unfold rowOf
  have h := foldl_insCol_perm (l.filter fun e => e.2 ≠ 0) []
  rw [List.append_nil] at h
  exact (h.map _).trans (List.reverse_perm _ |>.map _)

theorem restSum_rowOf (l : List (ℕ × ℚ)) :
    Cert.restSum (rowOf l) = ((l.filter fun e => e.2 ≠ 0).map fun e => Cert.magU (qBits e.2)).sum := by
  unfold Cert.restSum
  rw [((rowOf_perm l).map _).sum_eq, List.map_map]
  rfl

theorem rowOf_finB (l : List (ℕ × ℚ)) (h : l.all (qOk ·.2) = true) : ((rowOf l).all fun e => Cert.finB e.2) = true := by
  rw [List.all_eq_true]
  intro e he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ((rowOf_perm l).subset he)
  exact finB_qBits f.2 ((List.all_eq_true.mp h) f (List.mem_of_mem_filter hf))

theorem restSum_aux : ∀ (l : List (ℕ × ℚ)), l.all (qOk ·.2) = true →
    ((((l.filter fun e => e.2 ≠ 0).map fun e => Cert.magU (qBits e.2)).sum : ℕ) : ℝ) =
      (((l.map fun e => |e.2|).sum : ℚ) : ℝ) * (2:ℝ) ^ (300:ℤ)
  | [], _ => by simp
  | e :: rest, h => by
    have he : qOk e.2 = true := (List.all_eq_true.mp h) e (List.mem_cons.mpr (Or.inl rfl))
    have hr : rest.all (qOk ·.2) = true :=
      List.all_eq_true.mpr fun f hf => (List.all_eq_true.mp h) f (List.mem_cons.mpr (Or.inr hf))
    have ih := restSum_aux rest hr
    by_cases h0 : e.2 = 0
    · rw [List.filter_cons_of_neg (by simpa using h0), ih, List.map_cons, List.sum_cons, h0]
      simp
    · rw [List.filter_cons_of_pos (by simpa using h0), List.map_cons, List.sum_cons, Nat.cast_add, ih, magU_qBits e.2 he,
        List.map_cons, List.sum_cons]
      push_cast
      ring

/-- the size of a row as written, in units of 2^-300: the sum of the sizes of its entries times 2^300 -/
theorem restSum_rowOf_val (l : List (ℕ × ℚ)) (h : l.all (qOk ·.2) = true) :
    (Cert.restSum (rowOf l) : ℝ) = (((l.map fun e => |e.2|).sum : ℚ) : ℝ) * (2:ℝ) ^ (300:ℤ) := by
  rw [restSum_rowOf]
  exact restSum_aux l h

/-! ## The veto exponent of a unit -/

/-- **a unit that `mkUnit` makes**: its gate row is the rest with the name veto, and its veto exponent k satisfies
200 + 2 d B <= 2^k Kv for the sum B of the sizes of the gate row -/
theorem mkUnit_veto (C : Ctx) (gL uL : Lin) (down : List (ℕ × ℚ)) (u : SUnit) (hu : mkUnit C gL uL down = .ok u) :
    200 + 2 * (C.d : ℚ) * (u.gate.map fun e => |e.2|).sum ≤ ((2 ^ u.vexp : ℕ) : ℚ) * C.Kv := by
  unfold mkUnit at hu
  simp only at hu
  split_ifs at hu <;> try (cases hu; done)
  split at hu <;> try (cases hu; done)
  try simp only at hu
  rename_i j hj
  split at hu <;> try (cases hu; done)
  rename_i k hk
  cases hu
  have := (leastFrom_spec _ _ _ _ hk).1
  simpa using this

/-- **the block check's gate condition** for the gate row of a unit, written with its veto exponent, when its entries are exact
bf16 values, d = C.d and Kv = Kn / 2^Ks -/
theorem gateOK_of_veto (B : Cert.BlockData) (vq d Kn Ks K : ℕ) (u : SUnit) (hok : u.gate.all (qOk ·.2) = true)
    (hv : 200 + 2 * (d : ℚ) * (u.gate.map fun e => |e.2|).sum ≤ ((2 ^ u.vexp : ℕ) : ℚ) * ((Kn : ℚ) / 2 ^ Ks))
    (slot : ℕ) : Cert.gateOK B vq d Kn Ks K ⟨slot, some (u.vexp : ℤ), rowOf u.gate⟩ = true := by
  set Bq : ℚ := (u.gate.map fun e => |e.2|).sum with hBq
  have hR := restSum_rowOf_val u.gate hok
  -- the inequality in whole numbers
  have hineq : (200 * 2 ^ 300 + 2 * d * Cert.restSum (rowOf u.gate)) * 2 ^ Ks ≤ 2 ^ ((u.vexp : ℤ) + 300).toNat * Kn := by
    have hpow : ((u.vexp : ℤ) + 300).toNat = u.vexp + 300 := by omega
    rw [hpow]
    have hreal : (((200 * 2 ^ 300 + 2 * d * Cert.restSum (rowOf u.gate)) * 2 ^ Ks : ℕ) : ℝ) ≤
        ((2 ^ (u.vexp + 300) * Kn : ℕ) : ℝ) := by
      push_cast
      rw [hR]
      have h300 : (2:ℝ) ^ (300:ℤ) = (2:ℝ) ^ (300:ℕ) := by norm_num
      rw [h300]
      have hKs : (0:ℝ) < (2:ℝ) ^ Ks := by positivity
      have hvR : (200 : ℝ) + 2 * (d : ℝ) * ((Bq : ℚ) : ℝ) ≤ ((2 : ℝ) ^ u.vexp) * ((Kn : ℝ) / (2:ℝ) ^ Ks) := by
        have := (Rat.cast_le (K := ℝ)).mpr hv
        push_cast at this
        exact this
      have e1 : ((2:ℝ) ^ u.vexp) * ((Kn : ℝ) / (2:ℝ) ^ Ks) * (2:ℝ) ^ Ks = (2:ℝ) ^ u.vexp * Kn := by
        field_simp
      calc (200 * (2:ℝ) ^ 300 + 2 * (d : ℝ) * (((Bq : ℚ) : ℝ) * (2:ℝ) ^ 300)) * (2:ℝ) ^ Ks
          = (200 + 2 * (d : ℝ) * ((Bq : ℚ) : ℝ)) * (2:ℝ) ^ 300 * (2:ℝ) ^ Ks := by ring
        _ ≤ ((2 : ℝ) ^ u.vexp) * ((Kn : ℝ) / (2:ℝ) ^ Ks) * (2:ℝ) ^ 300 * (2:ℝ) ^ Ks := by
            apply mul_le_mul_of_nonneg_right _ hKs.le
            exact mul_le_mul_of_nonneg_right hvR (by positivity)
        _ = (2:ℝ) ^ (u.vexp + 300) * Kn := by
            rw [pow_add]
            field_simp
    exact_mod_cast hreal
  unfold Cert.gateOK
  simp only [Bool.or_eq_true]
  right
  simp only [Nat.ble_eq]
  exact hineq

theorem gateOK_unit (B : Cert.BlockData) (vq d Kn Ks K : ℕ) (C : Ctx) (gL uL : Lin) (down : List (ℕ × ℚ)) (u : SUnit)
    (hu : mkUnit C gL uL down = .ok u) (hd : C.d = d) (hKv : C.Kv = (Kn : ℚ) / 2 ^ Ks) (hok : u.gate.all (qOk ·.2) = true)
    (slot : ℕ) : Cert.gateOK B vq d Kn Ks K ⟨slot, some (u.vexp : ℤ), rowOf u.gate⟩ = true := by
  have hv := mkUnit_veto C gL uL down u hu
  rw [hd, hKv] at hv
  exact gateOK_of_veto B vq d Kn Ks K u hok hv slot

/-! ## The veto loop and the sizes -/

theorem allBelow_of_forall (p : ℕ → Bool) : ∀ (K a : ℕ), (∀ c < 2 ^ K, p (a + c) = true) → Cert.allBelow p K a = true
  | 0, a, h => by
    have := h 0 (by norm_num)
    simpa [Cert.allBelow] using this
  | K + 1, a, h => by
    simp only [Cert.allBelow, Bool.and_eq_true]
    refine ⟨allBelow_of_forall p K a (fun c hc => h c (by rw [pow_succ]; omega)), ?_⟩
    apply allBelow_of_forall p K (a + 2 ^ K)
    intro c hc
    have := h (2 ^ K + c) (by rw [pow_succ]; omega)
    rwa [show a + (2 ^ K + c) = a + 2 ^ K + c by omega] at this

/-- **a veto entry of at most 8 significant bits times 2^k (k <= 40) is a normal bf16 number** -/
theorem encOk_of_sigbits (z : ℤ) (k : ℕ) (hs : sigbits z ≤ 8) (hz : z.natAbs < 2 ^ 15) (hk : k ≤ 40) :
    Cert.encOk z k = true := by
  unfold Cert.encOk
  by_cases hz0 : z = 0
  · simp [hz0]
  have ha : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz0
  have hl15 : Nat.log2 z.natAbs < 15 := (Nat.log2_lt ha).mpr hz
  obtain ⟨o, j, ho, hoj⟩ := sigbits_rep z hs
  have h8 : Nat.log2 z.natAbs < 8 + j := by
    apply (Nat.log2_lt ha).mpr
    rw [hoj, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have hdiv : z.natAbs % 2 ^ (Nat.log2 z.natAbs - 7) = 0 := by
    have h1 : 2 ^ (Nat.log2 z.natAbs - 7) ∣ 2 ^ j := pow_dvd_pow 2 (by omega)
    have h2 : 2 ^ j ∣ z.natAbs := ⟨o, by rw [hoj]; ring⟩
    exact Nat.mod_eq_zero_of_dvd (h1.trans h2)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  right
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  right
  exact hdiv

theorem restSum_rowOf_le (l : List (ℕ × ℚ)) (hok : l.all (qOk ·.2) = true) (hsum : (l.map fun e => |e.2|).sum ≤ 2 ^ 40) :
    Cert.restSum (rowOf l) ≤ 2 ^ 340 := by
  have h1 := restSum_rowOf_val l hok
  have h2 : (((l.map fun e => |e.2|).sum : ℚ) : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hsum
  have h3 : (Cert.restSum (rowOf l) : ℝ) ≤ 2 ^ 340 := by
    rw [h1]
    have h300 : (2:ℝ) ^ (300:ℤ) = (2:ℝ) ^ (300:ℕ) := by norm_num
    rw [h300]
    calc (((l.map fun e => |e.2|).sum : ℚ) : ℝ) * (2:ℝ) ^ (300:ℕ) ≤ 2 ^ 40 * (2:ℝ) ^ (300:ℕ) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 ^ 340 := by rw [← pow_add]
  exact_mod_cast h3

theorem sum_abs_le_of_entries (l : List (ℕ × ℚ)) (B : ℚ) (hent : ∀ e ∈ l, |e.2| ≤ B) :
    (l.map fun e => |e.2|).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hent e (by simp)
    have h2 := ih (fun e' he' => hent e' (by simp [he']))
    push_cast
    linarith

/-- the size of a row whose entries are at most 2^40 and which has at most 2^16 entries -/
theorem restSum_rowOf_le' (l : List (ℕ × ℚ)) (hok : l.all (qOk ·.2) = true) (hent : ∀ e ∈ l, |e.2| ≤ 2 ^ 40)
    (hlen : l.length ≤ 2 ^ 16) : Cert.restSum (rowOf l) ≤ 2 ^ 356 := by
  have h1 := restSum_rowOf_val l hok
  have hs := sum_abs_le_of_entries l (2 ^ 40) hent
  have hL : (l.length : ℚ) ≤ 2 ^ 16 := by exact_mod_cast hlen
  have h2 : (l.map fun e => |e.2|).sum ≤ 2 ^ 56 := by
    calc (l.map fun e => |e.2|).sum ≤ l.length * 2 ^ 40 := hs
      _ ≤ 2 ^ 16 * 2 ^ 40 := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = 2 ^ 56 := by norm_num
  have h2' : (((l.map fun e => |e.2|).sum : ℚ) : ℝ) ≤ 2 ^ 56 := by exact_mod_cast h2
  have h3 : (Cert.restSum (rowOf l) : ℝ) ≤ 2 ^ 356 := by
    rw [h1]
    have h300 : (2:ℝ) ^ (300:ℤ) = (2:ℝ) ^ (300:ℕ) := by norm_num
    rw [h300]
    calc (((l.map fun e => |e.2|).sum : ℚ) : ℝ) * (2:ℝ) ^ (300:ℕ) ≤ 2 ^ 56 * (2:ℝ) ^ (300:ℕ) :=
          mul_le_mul_of_nonneg_right h2' (by positivity)
      _ = 2 ^ 356 := by rw [← pow_add]
  exact_mod_cast h3

theorem big_bound' (a b : ℕ) (ha : a ≤ 2 ^ 356) (hb : b ≤ 2 ^ 380) : a + b ≤ 2 ^ 383 := by
  have h1 : (2:ℕ) ^ 356 ≤ 2 ^ 380 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h2 : (2:ℕ) ^ 380 * 8 = 2 ^ 383 := by
    rw [show (383:ℕ) = 380 + 3 by rfl, pow_add]
    norm_num
  generalize (2:ℕ) ^ 356 = P at *
  generalize (2:ℕ) ^ 380 = Q at *
  generalize (2:ℕ) ^ 383 = R at *
  omega

theorem big_bound (a b : ℕ) (ha : a ≤ 2 ^ 340) (hb : b ≤ 2 ^ 380) : a + b ≤ 2 ^ 383 := by
  have h1 : (2:ℕ) ^ 340 ≤ 2 ^ 380 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h2 : (2:ℕ) ^ 380 * 8 = 2 ^ 383 := by
    rw [show (383:ℕ) = 380 + 3 by rfl, pow_add]
    norm_num
  generalize (2:ℕ) ^ 340 = P at *
  generalize (2:ℕ) ^ 380 = Q at *
  generalize (2:ℕ) ^ 383 = R at *
  omega

theorem veto_part_le (vq Kc k : ℕ) (hvsum : Cert.vSum vq Kc ≤ 2 ^ 40) (hk : k ≤ 40) :
    Cert.vSum vq Kc * 2 ^ ((k : ℤ) + 300).toNat ≤ 2 ^ 380 := by
  have hpow : ((k : ℤ) + 300).toNat = k + 300 := by omega
  rw [hpow]
  have h1 : 2 ^ (k + 300) ≤ 2 ^ 340 := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc Cert.vSum vq Kc * 2 ^ (k + 300) ≤ 2 ^ 40 * 2 ^ 340 := Nat.mul_le_mul hvsum h1
    _ = 2 ^ 380 := by rw [← pow_add]

/-! ## The block check of a gate layer -/

/-- what the block check needs of every unit of a gate layer: its entries exact bf16 values, its veto inequality, its veto exponent
at most 40, every listed entry of its gate row and of its up row at most 2^40, and at most d entries in each row -/
def UnitBlockOK (d Kn Ks : ℕ) (u : SUnit) : Prop :=
  SUnit.ok u = true ∧ 200 + 2 * (d : ℚ) * (u.gate.map fun g => |g.2|).sum ≤ ((2 ^ u.vexp : ℕ) : ℚ) * ((Kn : ℚ) / 2 ^ Ks) ∧
    u.vexp ≤ 40 ∧ (∀ g ∈ u.gate, |g.2| ≤ 2 ^ 40) ∧ (∀ g ∈ u.up, |g.2| ≤ 2 ^ 40) ∧ u.gate.length ≤ d ∧ u.up.length ≤ d

theorem unit_ok_parts {u : SUnit} (h : SUnit.ok u = true) :
    u.gate.all (qOk ·.2) = true ∧ u.up.all (qOk ·.2) = true ∧ u.down.all (qOk ·.2) = true := by
  unfold SUnit.ok at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **(S1, core) the block check of a gate layer** whose units meet `UnitBlockOK`, for a veto whose nonzero entries have at most 8
significant bits and whose sizes over the 2^Kc channels add up to at most 2^40, and a width d <= 2^16 -/
theorem blockChk_of_units (vq tq d Kn Ks Kc : ℕ) (us : List (ℕ × SUnit))
    (hveto8 : ∀ c < 2 ^ Kc, Cert.fld vq c % 32768 = 0 ∨ sigbits (Cert.vInt vq c) ≤ 8)
    (hvsum : Cert.vSum vq Kc ≤ 2 ^ 40) (hd16 : d ≤ 2 ^ 16)
    (hunit : ∀ e ∈ us, UnitBlockOK d Kn Ks e.2) :
    Cert.blockChkB (toBlock us) vq tq d Kn Ks Kc = true := by
  -- the gate rows
  have hg : Cert.matOK vq Kc (toBlock us).g = true := by
    show Cert.matOK vq Kc (us.map fun ju => (⟨ju.1, some (ju.2.vexp : ℤ), rowOf ju.2.gate⟩ : Cert.RowSpec)) = true
    unfold Cert.matOK
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    constructor
    · intro r hr
      obtain ⟨ju, hju, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hok, _, hk, _⟩ := hunit ju hju
      unfold Cert.rowChkB
      simp only [Bool.and_eq_true]
      refine ⟨rowOf_finB _ (unit_ok_parts hok).1, ?_⟩
      apply allBelow_of_forall _ Kc 0
      intro c hc
      rw [zero_add]
      rcases hveto8 c hc with h0 | h8
      · simp [h0]
      · have hlt : (Cert.vInt vq c).natAbs < 2 ^ 15 := by
          unfold Cert.vInt
          split_ifs <;> simp <;> omega
        have := encOk_of_sigbits (Cert.vInt vq c) ju.2.vexp h8 hlt hk
        simp [this]
    · intro r hr
      obtain ⟨ju, hju, rfl⟩ := List.mem_map.mp hr
      simp [Cert.vexpOK]
  -- the up rows
  have hu : Cert.matOK vq Kc (toBlock us).u = true := by
    show Cert.matOK vq Kc (us.map fun ju => (⟨ju.1, none, rowOf ju.2.up⟩ : Cert.RowSpec)) = true
    unfold Cert.matOK
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    constructor
    · intro r hr
      obtain ⟨ju, hju, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hok, _⟩ := hunit ju hju
      unfold Cert.rowChkB
      simp only [Bool.and_eq_true]
      exact ⟨rowOf_finB _ (unit_ok_parts hok).2.1, by simp⟩
    · intro r hr
      obtain ⟨ju, hju, rfl⟩ := List.mem_map.mp hr
      rfl
  -- the down rows
  have hdn : Cert.matOK vq Kc (toBlock us).dn = true := by
    unfold Cert.matOK
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    constructor
    · intro r hr
      simp only [toBlock] at hr
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hr
      unfold Cert.rowChkB
      simp only [Bool.and_eq_true]
      refine ⟨?_, by simp⟩
      rw [List.all_eq_true]
      intro e he
      obtain ⟨ju, hju, hf⟩ := List.mem_filterMap.mp he
      obtain ⟨hok, _⟩ := hunit ju hju
      have hdown := (unit_ok_parts hok).2.2
      cases hl : ju.2.down.lookup c with
      | none => rw [hl] at hf; cases hf
      | some x =>
        rw [hl] at hf
        by_cases hx : x = 0
        · simp [hx] at hf
        · simp only [if_pos hx, Option.some.injEq] at hf
          subst hf
          obtain ⟨l1, l2, hl12, _⟩ := List.lookup_eq_some_iff.mp hl
          have hmem : (c, x) ∈ ju.2.down := by rw [hl12]; simp
          exact finB_qBits x ((List.all_eq_true.mp hdown) (c, x) hmem)
    · intro r hr
      simp only [toBlock] at hr
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hr
      rfl
  have hunv : (toBlock us).u.all Cert.noVeto = true := by
    simp [toBlock, Cert.noVeto]
  have hdnv : (toBlock us).dn.all Cert.noVeto = true := by
    simp [toBlock, Cert.noVeto]
  -- the gate rows: their sizes and the gate condition
  have hgrow : ∀ r ∈ (toBlock us).g, ∃ ju ∈ us, r = ⟨ju.1, some (ju.2.vexp : ℤ), rowOf ju.2.gate⟩ := by
    intro r hr
    simp only [toBlock] at hr
    obtain ⟨ju, hju, rfl⟩ := List.mem_map.mp hr
    exact ⟨ju, hju, rfl⟩
  have hgb : (toBlock us).g.all (fun r => Nat.ble (Cert.rowBound (toBlock us).g vq Kc r.i) (2 ^ 383) &&
      Cert.gateOK (toBlock us) vq d Kn Ks Kc r) = true := by
    rw [List.all_eq_true]
    intro r hr
    obtain ⟨ju, hju, rfl⟩ := hgrow r hr
    obtain ⟨hok, hv, _⟩ := hunit ju hju
    simp only [Bool.and_eq_true]
    refine ⟨?_, gateOK_of_veto _ vq d Kn Ks Kc ju.2 (unit_ok_parts hok).1 hv ju.1⟩
    simp only [Nat.ble_eq]
    unfold Cert.rowBound
    cases hf : (toBlock us).g.find? (fun r => r.i == ju.1) with
    | none => simp
    | some r' =>
      simp only
      obtain ⟨ju', hju', rfl⟩ := hgrow r' (Cert.find_mem hf)
      obtain ⟨hok', _, hk', hge', _, hgl', _⟩ := hunit ju' hju'
      exact big_bound' _ _ (restSum_rowOf_le' _ (unit_ok_parts hok').1 hge' (hgl'.trans hd16)) (veto_part_le vq Kc _ hvsum hk')
  -- the up rows: their sizes
  have hurow : ∀ r ∈ (toBlock us).u, ∃ ju ∈ us, r = ⟨ju.1, none, rowOf ju.2.up⟩ := by
    intro r hr
    simp only [toBlock] at hr
    obtain ⟨ju, hju, rfl⟩ := List.mem_map.mp hr
    exact ⟨ju, hju, rfl⟩
  have hub : (toBlock us).u.all (fun r => Nat.ble (Cert.rowBound (toBlock us).u vq Kc r.i) (2 ^ 383)) = true := by
    rw [List.all_eq_true]
    intro r _
    simp only [Nat.ble_eq]
    unfold Cert.rowBound
    cases hf : (toBlock us).u.find? (fun r' => r'.i == r.i) with
    | none => simp
    | some r' =>
      simp only
      obtain ⟨ju', hju', rfl⟩ := hurow r' (Cert.find_mem hf)
      obtain ⟨hok', _, _, _, hue', _, hul'⟩ := hunit ju' hju'
      have h1 := restSum_rowOf_le' _ (unit_ok_parts hok').2.1 hue' (hul'.trans hd16)
      have h2 : (2:ℕ) ^ 356 ≤ 2 ^ 383 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      simp only [add_zero]
      exact h1.trans h2
  unfold Cert.blockChkB
  rw [hg, hu, hdn, hunv, hdnv, hgb, hub]
  simp [toBlock, Cert.matOK]

/-! ## Every gate layer of a file -/

theorem mem_withIdx_snd {α : Type} (l : List α) (ju : ℕ × α) (h : ju ∈ withIdx l) : ju.2 ∈ l := by
  unfold withIdx at h
  exact (List.of_mem_zip h).2

/-- every unit in a slot of a gate layer is a unit of a stage of the file -/
theorem mem_slotsAt (Fl : File) (L : ℕ) (e : ℕ × SUnit) (he : e ∈ Fl.slotsAt L) :
    ∃ st ∈ Fl.stages, ∃ s ∈ st, e.2 ∈ s := by
  unfold File.slotsAt at he
  obtain ⟨sp, hsp, he1⟩ := List.mem_flatMap.mp he
  obtain ⟨e', he', he2⟩ := List.mem_flatMap.mp he1
  have hst : sp.1 ∈ Fl.stages := (List.of_mem_zip hsp).1
  have hs : e'.1 ∈ sp.1 := (List.of_mem_zip he').1
  split at he2
  · obtain ⟨ju, hju, rfl⟩ := List.mem_map.mp he2
    exact ⟨sp.1, hst, e'.1, hs, mem_withIdx_snd e'.1 ju hju⟩
  · cases he2

/-- **(S1) every gate layer of a file passes the earlier paper's block check**, when every unit of the file meets `UnitBlockOK`
(the compiler's checks: SUnit.ok, the veto inequality of mkUnit, and the added bounds) and the host's veto meets its check -/
theorem gate_block_ok' {vq tq Kn Ks Kc d : ℕ} {Fl : File}
    (hveto8 : ∀ c < 2 ^ Kc, Cert.fld vq c % 32768 = 0 ∨ sigbits (Cert.vInt vq c) ≤ 8)
    (hvsum : Cert.vSum vq Kc ≤ 2 ^ 40) (hd16 : d ≤ 2 ^ 16)
    (hunits : ∀ st ∈ Fl.stages, ∀ s ∈ st, ∀ u ∈ s, UnitBlockOK d Kn Ks u) :
    ∀ us ∈ Fl.layerSlots, Cert.blockChkB (toBlock us) vq tq d Kn Ks Kc = true := by
  intro us hus
  unfold File.layerSlots at hus
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hus
  apply blockChk_of_units vq tq d Kn Ks Kc _ hveto8 hvsum hd16
  intro e he
  obtain ⟨st, hst, s, hs, hu⟩ := mem_slotsAt Fl _ e he
  exact hunits st hst s hs e.2 hu

end VC.TB
