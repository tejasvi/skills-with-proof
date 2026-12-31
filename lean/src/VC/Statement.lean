/-
VC.Statement: the general theorem of the compiler, with the programs as a variable: its objects and hypotheses.  The theorems
themselves are stated and proved in VC.Final (see the note at "The general theorem" below).

Semantics.  Everything is the earlier paper's network semantics on bfloat16 bit patterns, unchanged: `NetSem.Kernel` (any machine,
with its own rounding, order of additions, tiling and tie-breaking; every operation sees whole tables), the network `NetSem.Net` with
its logits `Kernel.logits`, the kernel contract v3 `NetSem.Kernel.Ok3`, the table certificate `NetSem2.TableOK`, the block condition
`NetSem2.BlockOK`, the block format `Cert.BlockData` with its layer `Cert.layerOf`, and the certified form of an answer
`NetSem.Held`.  Nothing is idealised.

Generation.  A model that runs token by token with a key-value cache is covered: the Kernel is any family of functions of whole
tables, so the machine whose operation at position p is the one that step p performs (on the cached keys and values of the
earlier positions) is one Kernel, and the theorems apply to it as soon as every step meets the contract's clauses.  The tests of
the contract must therefore also be run in that mode.  Texts have at most 4,096 tokens (longer texts are counted outside).

Shape.  The host is any network `Net V d H G m F` (vocabulary V, width d, H query heads in G key-value groups of head size 2m, F
hidden units, any number of layers, any weights): Qwen3-0.6B (151,936, 1024, 16, 8, 64, 3,072) and Qwen3-4B (151,936, 2,560, 32, 8,
64, 9,728) among them.  The marker row holds 1.0 at A anchor columns; with d = A 4^sig every anchor normalises at a mark to exactly
2^sig and a code z 2^-14 to exactly z 2^(sig-14) (0.6B: A = 1, sig = 5: 32 and z 2^-9; 4B: A = 10, sig = 4: 16 and z 2^-10).
The compiler's constants follow sig (VC.Compile).

Objects.
* The host with the earlier paper's certificates: the table certificate and, for every answer of the library, the certificate that
  an answer written at a mark gives its token the largest logit there (`AnsCert`).
* The reading layers Rs: fixed once per host before any program is installed, each with its block condition, and the certificate
  `ReadOK` of what they leave at a mark, on a domain of texts `dom` (proved once per host by the lemmas L1, L2 of the plan, from
  Ok3's attention clauses and EqRowsW).  For the frozen offset reading L1o the domain is `ClearMarks W`; the readings with marks
  keyed like ordinary tokens (design (A): L1o v2 at 0.6B, W = 16; the Qwen3-4B reading, W = 17) read a mark at a reading place as
  "no class", and their domain is `StartsLate W` (a prompt of at least W tokens before the first mark).
* The programs: programs of Template A (automata, `ProgA`) and of Template B (sums with a lookup, `ProgB`), `Prog` either, well
  formed: `Prog.wfB`, decidable.  Their names are classes of the reading at place 1; the set of names is a parameter of the reading.
* A file: programs with their compiled stages in slots of the gate layers (`File`); valid when `File.validB` holds (decidable): the
  stages are exactly what the compiler (VC.Compile, a port of gates.py and gates_link.py) makes of each program, every writer stands
  in the last gate layer, no two stages share a slot.  Every file the compiler returns is valid (lemma C1); zeroing the slots of any
  program keeps a file valid; installing one more program needs only the check `File.addOK` of that program and its slots
  (`install_step`).  Its network `File.net`: the reading layers, then the gate layers, in front of the host's own layers; the marker
  row as the input row of the mark.

Calls.  A text calls the program Q at the mark p when Q's name is the token just before p, whatever stands before it (malformed
operands included).  A text may hold any number of marks.

The main theorem (`main`).  For any two valid files with the same host and reading layers, the logits on a text, at every position,
depend only on the set of programs the text calls (and on the text itself, so on their operands): two files in which the text calls
the same set of programs give the same logits, bit for bit, whatever their placements, depths and other programs.  Corollaries: the
empty set (`no_call`, and `silence` for texts without marks of up to Tmax tokens), later installations (`later_installations`),
behavioural removal of any program (`removal_any`).  Correctness at every mark (`correct`, `uncalled`) is proved alongside.
Byte-identical removal of the last program is a separate statement about the compiler (`removal_last`, and `removal_last_fixed` for
the fixed-depth mode, where it holds at every installation).

Signed zeros.  The bit-for-bit claims need every zero entry of every residual stream to be +0: adding a zero value to +0 gives +0
(the contract's clause add_pz), adding it to a nonzero entry gives the entry back (add_ok), but a -0 could turn into +0.  The
hypotheses that provide this: the table certificate (every entry of an ordinary row is nonzero or +0, `TableOK.emb`), the marker row
(+0 outside the anchors, `Assumptions.marker_row`), and the reading certificate (+0 wherever its row is 0, and every separator entry
whose value is 0 is +0, `ReadOK`).

What is not claimed.  After "no answer" (the called program gives none, or no program is called) the next token is the model's own:
the theorems say that nothing is written at the mark, and no theorem says which token follows.

Trust.  Per installation only decidable facts remain: `File.addOK` for the new program and its slots (or `buildFile ... = .ok B`, or
`B.file.validB`), `Prog.wfB` for the program, and the equality of every written block file with `toBlock` of the file's units.  They
are propositions about the computable functions of VC.Compile, to be checked by the kernel (`decide`, `rfl`); a check run instead by
compiled code (`native_decide`, or the Python compiler) puts that code into the trusted base, and so does the reader that turns a
written block file into a Lean term.
-/
import VC.File
import NetSem.Orig
import NetSem2.Contract3

open NetSem NetSem2

namespace VC

variable {V d H G m F : ℕ}

/-! ## The file as a network -/

/-- the added layers of a file: the reading layers, then the gate layers (the earlier paper's layer of the block data of their units) -/
def File.added (Rs : List (Layer d H G m F)) (vq : ℕ) (Fl : File) : List (Layer d H G m F) :=
  Rs ++ Fl.layerSlots.map fun us => Cert.layerOf (toBlock us) vq d H G m F

/-- the network of a file: the added layers in front of the host's layers, and the marker row as the input row of the mark;
nothing else of the host changes -/
def File.net (N : Net V d H G m F) (Rs : List (Layer d H G m F)) (mk : Fin V) (mrow : Fin d → B16) (vq : ℕ) (Fl : File) :
    Net V d H G m F :=
  { N with layers := Fl.added Rs vq ++ N.layers, emb := fun t => if t = mk then mrow else N.emb t }

/-- the input rows of a text: the marker row at every mark, the host's rows elsewhere -/
def inRows (N : Net V d H G m F) (mk : Fin V) (mrow : Fin d → B16) {T : ℕ} (ts : Fin T → Fin V) : Fin T → Fin d → B16 :=
  fun j => if ts j = mk then mrow else N.emb (ts j)

/-- the residual stream after the reading layers -/
def readOut (K : Kernel) (N : Net V d H G m F) (Rs : List (Layer d H G m F)) (mk : Fin V) (mrow : Fin d → B16) {T : ℕ}
    (ts : Fin T → Fin V) : Fin T → Fin d → B16 :=
  Rs.foldl (fun y L => K.layer N.grp L y) (inRows N mk mrow ts)

/-- the residual stream after the added layers: the input of the host's layers -/
def File.afterAdded (K : Kernel) (N : Net V d H G m F) (Rs : List (Layer d H G m F)) (mk : Fin V) (mrow : Fin d → B16) (vq : ℕ)
    (Fl : File) {T : ℕ} (ts : Fin T → Fin V) : Fin T → Fin d → B16 :=
  (Fl.added Rs vq).foldl (fun y L => K.layer N.grp L y) (inRows N mk mrow ts)

/-! ## Texts, calls and what a program answers -/

/-- the token at reading place i before position p (place 1 is the token just before p), if the text reaches back that far -/
def tokAt {T : ℕ} (ts : Fin T → Fin V) (p : Fin T) (i : ℕ) : Option (Fin V) :=
  if h : 0 < i ∧ i ≤ p.val then some (ts ⟨p.val - i, by omega⟩) else none

/-- the reading's class of a token at reading place i: the class whose token it is, if any -/
def readName (Rd : Reading) (i : ℕ) (t : Option (Fin V)) : Option String :=
  t.bind fun t => ((Rd.toks.getD (i - 1) []).find? (·.2 == t.val)).map (·.1)

/-- the class of program place q (reading place q + 1) as a program with the class names cls there sees it: the reading's class if it
is one of cls, otherwise the implicit class (the one of cls without a code column, "other"); one definition for both templates -/
def classAtL (Rd : Reading) (cls : List String) (q : ℕ) (t : Option (Fin V)) : String :=
  let implicit := (cls.find? fun nm => ((Rd.code (q + 1)).cols.lookup nm).isNone).getD "other"
  match readName Rd (q + 1) t with
  | some nm => if cls.contains nm then nm else implicit
  | none => implicit

/-- the end state of the automaton on the classes cls q of the places q = W, W - 1, ..., 1 (in this order) -/
def ProgA.run (P : ProgA) (cls : ℕ → String) : ℕ :=
  (List.range P.W).foldl (fun s i => P.step (P.W - i) s (cls (P.W - i))) P.start

/-- what a Template A program answers at the mark p of the text ts: the label of its end state, or none -/
def ProgA.answerAt (Rd : Reading) (P : ProgA) {T : ℕ} (ts : Fin T → Fin V) (p : Fin T) : Option String :=
  P.outOf (P.run fun q => classAtL Rd (P.cls q) q (tokAt ts p (q + 1)))

/-- what a Template B program answers at the mark p of the text ts: the lookup of the tuple of its sums, or none -/
def ProgB.answerAt (Rd : Reading) (P : ProgB) {T : ℕ} (ts : Fin T → Fin V) (p : Fin T) : Option String :=
  P.lookup (P.sums fun q => classAtL Rd (P.cls q) q (tokAt ts p (q + 1)))

/-- what a program answers at the mark p of the text ts -/
def Prog.answerAt (Rd : Reading) {T : ℕ} (ts : Fin T → Fin V) (p : Fin T) : Prog → Option String
  | .A P => P.answerAt Rd ts p
  | .B P => P.answerAt Rd ts p

/-- the token of the name of a program (its class at reading place 1) -/
def Prog.nameTok (Rd : Reading) (P : Prog) : Option ℕ := (Rd.toks.getD 0 []).lookup P.name

/-- the program of the file that the text calls at the mark p: the one whose name is the token just before p -/
def File.callee (Rd : Reading) (Fl : File) {T : ℕ} (ts : Fin T → Fin V) (p : Fin T) : Option Prog :=
  Fl.progs.find? fun P => match P.nameTok Rd, tokAt ts p 1 with
    | some n, some t => n == t.val
    | _, _ => false

/-- the text calls program P: P's name stands just before some mark -/
def Calls (Rd : Reading) (mk : Fin V) (P : Prog) {T : ℕ} (ts : Fin T → Fin V) : Prop :=
  ∃ p, ts p = mk ∧ ∃ t, tokAt ts p 1 = some t ∧ P.nameTok Rd = some t.val

/-- the texts the theorems speak about with marks: at most 4,096 tokens, every token that is not the mark ordinary -/
def MarkText (ord : Fin V → Prop) (mk : Fin V) {T : ℕ} (ts : Fin T → Fin V) : Prop :=
  T ≤ 4096 ∧ ∀ j, ts j ≠ mk → ord (ts j)

/-- `ClearMarks W`: no mark of the text has another mark among the W places before it, W the reading width of the file (the number
of reading places, 16 for L1o).  The exact domain of the offset reading's certificate: inside it every head's target exists (or the
text is too short, and the marker fallback applies) and leads every other position by 200 (an earlier mark farther back scores 0),
so the contract's attn_pick applies.  It cannot be dropped for that reading within contract v3: a head whose target is an earlier
mark ties with the current mark (both score 0, both values 0, attn_zero's clause), and then every ordinary position must lie 200
below, which the best profile reaches only to 143.8 at 4,096 tokens (linking/fallback_lp_allmarks.py).  The readings of design (A)
read a mark at a reading place as "no class" and need no such condition; their domain is `StartsLate W`. -/
def ClearMarks (mk : Fin V) (W : ℕ) {T : ℕ} (ts : Fin T → Fin V) : Prop :=
  ∀ p, ts p = mk → ∀ i, 0 < i → i ≤ W → tokAt ts p i ≠ some mk

/-- `StartsLate W`: every mark of the text has at least W places before it (the first mark stands at position W or later); the domain
of the readings with marks keyed like ordinary tokens (design (A): L1o v2, W = 16; Qwen3-4B, W = 17): a mark at a reading place then reads as "no
class", earlier marks anywhere are covered, and only the first mark of a text can fail the condition (a prompt of at least W tokens
before the first call) -/
def StartsLate (mk : Fin V) (W : ℕ) {T : ℕ} (ts : Fin T → Fin V) : Prop :=
  ∀ p, ts p = mk → W ≤ p.val

/-! ## The certificates of the host and of the reading layers -/

/-- the bits of 2^-14 (exponent field 113, fraction 0) -/
def b14 : B16 := Cert.bv 14464

/-- the row the reading layers leave at the mark p of the text ts, on every column outside the separator columns: the marker row's
entry at every anchor (1), 2^-14 in the constant column and in the code column of the class of the token at every reading place (a
token of no class there, a mark, or a place before the start of the text sets no code column), +0 everywhere else -/
def readRow (Rd : Reading) (mrow : Fin d → B16) {T : ℕ} (ts : Fin T → Fin V) (p : Fin T) (c : Fin d) : B16 :=
  if c.val ∈ Rd.anchors then mrow c
  else if c.val = Rd.constCol then b14
  else if (List.range Rd.codes.length).any (fun i => (Rd.code (i + 1)).cols.any fun e =>
      e.2 == c.val && readName Rd (i + 1) (tokAt ts p (i + 1)) == some e.1) then b14
  else 0#16

/-- **the certificate of the reading layers** (proved once per host: lemmas L1 and L2), on the domain `dom` of texts.  On every text
of the domain with at most 4,096 tokens, ordinary tokens besides its marks, at every mark p: the row after the reading layers at p is
exactly `readRow` on every column outside the separator columns, and finite, of size at most sepBd c, and +0 when it is 0, on every
separator column c; and inside the reading layers every entry at a mark stays finite and at most 2^56 in size (so that every layer
hands on the rows of the ordinary positions, S2). -/
structure ReadOK (K : Kernel) (N : Net V d H G m F) (Rs : List (Layer d H G m F)) (Rd : Reading) (mk : Fin V)
    (mrow : Fin d → B16) (ord : Fin V → Prop) (sepBd : ℕ → ℝ) (dom : ∀ {T : ℕ}, (Fin T → Fin V) → Prop) : Prop where
  exact : ∀ (T : ℕ) (ts : Fin T → Fin V), MarkText ord mk ts → dom ts → ∀ p, ts p = mk →
    ∀ c : Fin d, c.val ∉ Rd.sepCols → readOut K N Rs mk mrow ts p c = readRow Rd mrow ts p c
  sep : ∀ (T : ℕ) (ts : Fin T → Fin V), MarkText ord mk ts → dom ts → ∀ p, ts p = mk →
    ∀ c : Fin d, c.val ∈ Rd.sepCols →
      (readOut K N Rs mk mrow ts p c).fin ∧ |(readOut K N Rs mk mrow ts p c).val| ≤ sepBd c.val ∧
      ((readOut K N Rs mk mrow ts p c).val ≠ 0 ∨ readOut K N Rs mk mrow ts p c = 0#16)
  inner : ∀ (T : ℕ) (ts : Fin T → Fin V), MarkText ord mk ts → dom ts → ∀ i < Rs.length, ∀ p, ts p = mk →
    ∀ c : Fin d, ((Rs.take i).foldl (fun y L => K.layer N.grp L y) (inRows N mk mrow ts) p c).fin ∧
      |((Rs.take i).foldl (fun y L => K.layer N.grp L y) (inRows N mk mrow ts) p c).val| ≤ (2:ℝ) ^ (56:ℤ)

/-- **the certificate of one answer** (the earlier paper's survival chain and final step for the answer token r with answer vector
u, at the library's scale 2^eZ, eZ = 40 for the earlier paper's library): every residual stream at the input of the host's layers that
holds u 2^eZ at position p, with every entry at every position at
most X in size and every entry at p off the support of u at most Y (`Held`), gives r the strictly largest logit at p, all logits
finite -/
def AnsCert (K : Kernel) (N : Net V d H G m F) (u : Fin d → ℤ) (r : Fin V) (eZ : ℤ) (X Y : ℝ) : Prop :=
  ∀ (T : ℕ) (x : Fin T → Fin d → B16) (p : Fin T), T ≤ 4096 → Held x p u eZ X Y →
    ∀ t, t ≠ r → (K.tail N x p t).fin ∧ (K.tail N x p r).fin ∧ (K.tail N x p t).val < (K.tail N x p r).val

/-- the host's veto (packed in vq as in the earlier paper: field c holds |v_c| + 32768 (v_c < 0)) as the block check of the gate
layers needs it: for some Kc with d <= 2^Kc, every nonzero entry below 2^Kc has at most 8 significant bits (so 2^k v_c is a bf16
number), and the sizes of the entries below 2^Kc add up to at most 2^40.  Decidable; Qwen3-0.6B's veto: 242 nonzero entries, sum
137,200; Qwen3-4B's: 338, sum 224,448; both at most 8 bits. -/
def VetoBits (vq d : ℕ) : Prop :=
  ∃ Kc, d ≤ 2 ^ Kc ∧ (∀ c < 2 ^ Kc, Cert.fld vq c % 32768 = 0 ∨ sigbits (Cert.vInt vq c) ≤ 8) ∧ Cert.vSum vq Kc ≤ 2 ^ 40

/-- **Every hypothesis of the general theorem.**  Three kinds: TESTED ON MACHINES (`contract`, at the network's shapes; and inside
the proof of `reading`, EqRowsW for the ordinary rows and the mark), PROVEN ONCE PER MODEL (`table`, `answers`, `reading_block`,
`reading`, kernel-checked certificates), and plain facts of the model and its interface (sizes, `scale`, `reading_wf`, `sep_small`,
`marker_row`, `mark_not_ord`, `veto_bits`, the library's form), each decidable or arithmetic; what is CHECKED PER FILE (validity and
well-formedness of the file and its programs) stands in the theorems themselves.  The machine: contract v3 of the earlier paper (norm constant 10^-6, rotary base
`base`, head size 2m, texts up to Tmax >= 4096 tokens) and the shapes of the network's matrices.  The host: the mark is not an
ordinary token, the table certificate with the form of its veto, the certified answer library (entries at most umax in size).  The reading layers: their block
conditions, their certificate on the domain `dom`, their interface, the bound on the separator columns, the marker row with its
anchors, and the scale d = A 4^sig. -/
structure Assumptions (K : Kernel) (eps base : ℝ) (Tmax Pmax : ℕ) (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ) (N : Net V d H G m F)
    (ord : Fin V → Prop) (mk : Fin V) (vq tq Kn Ks : ℕ) (Rs : List (Layer d H G m F)) (Rd : Reading) (mrow : Fin d → B16)
    (sepBd : ℕ → ℝ) (lib : AnsLib) (umax : ℕ) (dom : ∀ {T : ℕ}, (Fin T → Fin V) → Prop) : Prop where
  /-- the kernel contract v3 (NetSem2.Contract3) -/
  contract : K.Ok3 eps base m Tmax Pmax Ws Ns
  eps_eq : eps = 1 / 1000000
  Tmax_ge : 4096 ≤ Tmax
  sz_d : Sz2 Ns d
  sz_m : Sz2 Ns (2 * m)
  head_le : 2 * m ≤ 1024
  sh_q : Sh2 Ws (Fin H × HD m) (Fin d)
  sh_k : Sh2 Ws (Fin G × HD m) (Fin d)
  sh_o : Sh2 Ws (Fin d) (Fin H × HD m)
  sh_g : Sh2 Ws (Fin F) (Fin d)
  sh_dn : Sh2 Ws (Fin d) (Fin F)
  /-- the shape of the output head (the answer certificates' last step, the logits, is a product with the head's matrix) -/
  sh_head : Sh2 Ws (Fin V) (Fin d)
  /-- the scale: d = A 4^sig with A anchors, so that every anchor normalises at a mark to exactly 2^sig -/
  scale : d = Rd.anchors.length * 4 ^ Rd.sig
  /-- sig <= 5: with the norm constant 10^-6 the scale of a mark row is exact only up to sig = 5 (0.6B: 5, 4B: 4) -/
  sig_le : Rd.sig ≤ 5
  /-- the mark is not an ordinary token -/
  mark_not_ord : ¬ ord mk
  /-- the table certificate of the host (the earlier paper), for the veto vq with margin Kn / 2^Ks and the thresholds tq -/
  table : TableOK N.emb ord eps (Cert.vecV vq d) ((Kn : ℝ) / 2 ^ Ks) (Cert.rowE tq d)
  Kn_pos : 0 < Kn
  /-- the veto's entries have at most 8 significant bits and a bounded sum (the block check of the gate layers) -/
  veto_bits : VetoBits vq d
  /-- the answer library: written at scale 2^eZ with 10 <= eZ <= 90 (40 for the earlier paper's library, 49 for Qwen3-4B's), one
  entry per label, entries at most umax in size (eZ <= 90: the writer's down sum, at most 2^24 2^eZ, stays inside the contract's
  exact range of lin_exact24) -/
  lib_eZ : 10 ≤ lib.eZ ∧ lib.eZ ≤ 90
  lib_labels : (lib.ans.map (·.1)).Nodup
  lib_umax : ∀ e ∈ lib.ans, ∀ x ∈ e.2.2, |x| ≤ (umax : ℤ)
  /-- every answer of the library is certified for the host (the earlier paper's chain theorems) -/
  answers : ∀ L tok u, (L, tok, u) ∈ lib.ans → u.length = d ∧
    ∃ h : tok < V, AnsCert K N (fun c => u.getD c.val 0) ⟨tok, h⟩ lib.eZ ((umax : ℝ) * (2:ℝ) ^ lib.eZ + 2 ^ 20) 1
  /-- the reading layers: the programs' gate layers start after them; each meets the block condition (the earlier paper's check) -/
  reading_first : Rd.first = Rs.length
  reading_block : ∀ R ∈ Rs, ∃ β : ℝ, BlockOK Ws Ns R β (Cert.vecV vq d) ((Kn : ℝ) / 2 ^ Ks) (Cert.rowE tq d)
  /-- the certificate of the reading layers at a mark, on the domain dom (lemmas L1, L2) -/
  reading : ReadOK K N Rs Rd mk mrow ord sepBd dom
  reading_wf : Rd.wfB vq d = true
  /-- the separator columns are small: the sum of the squares of their bounds is at most 2^-20 -/
  sep_small : (Rd.sepCols.map fun c => sepBd c ^ 2).sum ≤ (2:ℝ) ^ (-20:ℤ)
  /-- the marker row: 1 at every anchor, +0 everywhere else -/
  marker_row : ∀ c : Fin d, mrow c = if c.val ∈ Rd.anchors then Cert.bv 16256 else 0#16

/-! ## The general theorem -/

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {N : Net V d H G m F}
  {ord : Fin V → Prop} {mk : Fin V} {vq tq Kn Ks : ℕ} {Rs : List (Layer d H G m F)} {Rd : Reading} {mrow : Fin d → B16}
  {sepBd : ℕ → ℝ} {lib : AnsLib} {umax : ℕ} {dom : ∀ {T : ℕ}, (Fin T → Fin V) → Prop}

/- The theorems are stated and proved in VC.Final, word for word as they stood here: `main` (the outputs depend only on the set
of programs called), `correct` (T1), `uncalled` (T1'), `silence` (T0), `no_call` (the empty set), `later_installations`,
`removal_any` (T3a), `install_step`, `removal_last` and `removal_last_fixed` (T3b), and `silence_public`. -/

/-- the file without programs: the host with the reading layers and the marker row -/
def File.empty (first : ℕ) : File := ⟨[], first, first - 1, [], []⟩

/-! ## The public file: new input rows and new head rows -/

/-- row locality of the matrix product (NOT a clause of contract v3; it holds for every kernel that sums each output over its own
weight row, and is to be tested like EqRowsW): an output depends only on its own weight row and the input, for the shapes Ws and
texts of at most Tmax tokens -/
def RowLocalW (K : Kernel) (Ws : Finset (ℕ × ℕ)) (Tmax : ℕ) : Prop :=
  ∀ {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w w' : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι),
    Sh2 Ws ι κ → T ≤ Tmax → w i = w' i → K.lin w x p i = K.lin w' x p i

/-- the public file: the host with new input rows and new head rows for the new tokens (the mark among them) and the added layers
of a file -/
def File.pub (N : Net V d H G m F) (Rs : List (Layer d H G m F)) (isNew : Fin V → Prop) [DecidablePred isNew]
    (rowsE rowsH : Fin V → Fin d → B16) (vq : ℕ) (Fl : File) : Net V d H G m F :=
  { N with layers := Fl.added Rs vq ++ N.layers,
           emb := fun t => if isNew t then rowsE t else N.emb t,
           head := fun t => if isNew t then rowsH t else N.head t }

end VC
