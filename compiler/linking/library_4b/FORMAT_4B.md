# The Qwen3-4B reading layer (universal reading for the joint experiment)

Host: Qwen/Qwen3-4B, commit 1cfa9a7208912126459214e8b04321603b3df60c, embedding tensor sha256 eabe5625fc0575bf... (151,936 x 2,560,
bf16; tied to the head). Shapes: d 2,560, 32 query heads in 8 key-value groups (4 query heads per group), head dim 128, RoPE base
10^6, RMSNorm eps 10^-6, QK-norm. One reading layer (layer 0); the programs start at layer 1.

Files (this folder): read_layer.json (model data), classes.json (class library), NAMES_4B.txt and names_4b_table.json (the name
set), mark_row.json, certs/ (every certificate and test output below). Scripts: linking/build_read_layer_4b.py,
read_heads_selfmark.py, heads_margins_any.py, feature_cols_test.py, certify_feature_gates.py, write_names_4b.py, sep_small_4b.py,
build_classes_any.py, mark_row_any.py.

## Mark row and anchors
- The mark (token 151669) has 1.0 at the ten anchor columns 1, 3, 6, 8, 9, 10, 11, 13, 15, 17 (the first ten zero columns of the
  certified veto) and 0 elsewhere. Each anchor normalises to exactly 16: 1/rho = 16 (1 - t), t in [1.28e-4, 2.26e-4] for every
  residual the reading leaves (codes with sum z^2 <= 2^19 at 2^-14, feature columns), against t + 2^-16 < 2^-9 needed
  (mark_row.json). A code z 2^-14 normalises to exactly z 2^-10.
- Veto: certs from the earlier paper's 4B run, v_dense_bf16q (338 nonzero entries, |v_c| <= 16,000, sum |v| = 224,448), margin
  Kn / 2^Ks = 921844522920818802908400 / 2^64 = 49,973.3 (gen_cert, all 151,935 ordinary rows).
- thr (smallest |entry| per column over the ordinary rows) and the 2,212 veto-zero columns other than the anchors, ranked by thr
  (best 1.94e-6): read_layer.json.

## Heads: marks keyed like ordinary tokens (design A)
- Every key row is lamK v + w e_1 (lamK = 2^-4, w = -1/2 on anchor column 1), the same in every key dim of every group, kn = 1.
  An ordinary key is (k, ..., k) with k = lamK v.h + w h[1] < 0 (veto certificate; |w h[1]| <= |w| sqrt(d)); slack
  lamK Kv - |w| (sqrt(d) + 1) = 3,097.8; the gate-row form of the clause, 200 + 2 d |w| = 2,760 <= 2^kexp Kv = 3,123.3, also holds.
  The mark's key is 16 w = -8 in every dim. QK-norm of an equal negative vector is exactly -1 in every dim (EqRowsW, for the
  ordinary rows AND the mark).
- 32 heads for the distances 1..32 (one profile shifted in phase per head; q bits in read_layer.json) with qn = 1024, a power of
  two, so the query after qn is exact (as in the earlier paper). Every head's target leads every other position (tokens, earlier
  marks, the current mark at distance 0) for texts up to 4,096 tokens: from the exact integer profile over the kernel-checked
  rotation table RotQwen3.WL, Ptgt - Poth - 2 SK >= 4,670.3 against 2,262.76 needed (200 sqrt(128)), i.e. at least 412.8 in score
  units under the kit bound (498.7 under the rotation lemma); largest size 29,292 < 46,340 (certs/heads_4b.json,
  certs/heads_margins_32_qn1024.json).
- Places (decided): 17 = the name (place 1), 15 operand places (2..16) and the delimiter place (17), which reads the same 69-class
  alphabet, so an operand longer than 15 is seen as such (an operand class at place 17) and a delimiter reads as "other".
- Domain: T <= 4096 and every mark at position 17 or later (0-indexed): StartsLate mk 17, so every head's target exists. Only the
  heads of the 17 places (query heads 0..16) are built into the reading layer; the other query heads of read_layer.json are a
  library resource, with query rows 0 and no output row in the layer, so they write nothing and do not enter the domain. A mark at a
  reading place is copied with value vector 0 and reads as no class.
- Per-head data for the Lean certificate (the earlier paper's generated S..Q / S..N form, linking/gen_heads_4b.py):
  certs/heads_4b.json, 32 heads: delta, qw, qraw, Rq, qhat, qn, qy, kh, pr, pLo, pHi (every n in 0..4095 but delta, n = 0
  included, since every key, the current mark's too, is exactly -1), NX, SK, Ptgt, Poth, size, all exact.

## Values: shared single-column features
- Every value dim reads ONE column c of the normalised row with weight 1: the copied value h_t[c] is an exact bf16 number, normal
  or 0, for ANY token (attn_pick copies it; no offsets and no clause about subnormal values). The four places of a key-value
  group share the value dims (the features depend on the token only).
- Operand and delimiter places (2..17): the same 32 columns (certs/feature_cols_alpha2.json, F = 32; all 69 class tokens' entries
  exactly known there). Name place 1: 64 columns (certs/feature_cols_names_64.json, F = 64; per class only the columns where its
  own token's entry is exactly known). Place p is read by query head p - 1 of group (p - 1) // 4: value dims 96 in group 0 (the
  name place and places 2..4), 32 in groups 1..4 (224 value rows).
- The o row writes each copied feature into its own residual feature column (one per place and feature, from the veto-zero
  columns with the largest thr) with one entry 2^o, o in -48 .. -45, the largest allowed by the block check's output clause
  10 beta 2^o + 2^-50 <= thr/1024 (beta = 2d). Bounds at every mark: sepBd = 2^o max_t |h_t[c]| (1 + 2^-7); the sum of sepBd^2
  over all 576 feature columns (17 places) is 5.36e-25 against 2^-20 (sep_small); the smallest nonzero copied value is 8.93e-22,
  normal also after the next norm (certs/sep_small_P17.json; the exact layout, rows and bounds in certs/values_4b.json).

## Class gates
- For class k at a place: g = sum_i a_i (anchor i) + sum_c lam_kc z_c, z_c the feature column after the next norm (16 2^o h[c]
  at the mark). The effective weight on the normalised entry is Lam_kc = lam_kc 16 2^o = j_kc 2^u / u_kc with whole numbers
  |j_kc| <= 255 and u_kc the unit in the last place of h_k[c], so every product for the own token is a whole multiple of 2^u and the
  own value S_k = sum_c j_kc m_kc 2^u is exact (lin_exact24; at most 844,258 units for the alphabet). At most three anchor parts a_i
  (bf16) make the own token's gate exactly 128; S_k lies in [2^13, 2^14).
- Error model for every other ordinary row t: one unit in the last place per stored entry (2^-7), the norm factor and the rounding
  of the next norm (2^-8 + 2^-11), LinVal8 of the gate row (2^-8 of its sum of sizes); the gate bound must be <= -128.
- Operand alphabet (69 classes: digits, A-Z, a-z, ( ) : - # / .), F = 32: 69 of 69 certified, largest gate bound -2,582.8,
  smallest relative margin 22.1% (Q; then v 27.6%, 1 and 4 29.1%) (certs/feature_gates_alpha_F32_X13.json). With F = 64: 48.3%.
- Names (552 two-capital single tokens), F = 64: 552 of 552 certified, largest gate bound -4,014.2, smallest relative margin
  33.6% (YY; CY 36.7%, FD 38.7%) (certs/feature_gates_names_F64_X13.json). Every name passes the stated rule (>= 15%):
  NAMES_4B.txt, 552 names, sha256 9a70cd13de56ee6b558c636a857d45b6a1f5f365924ee1d793256179d0dca918. A capital letter is a name only
  as part of a two-capital token at place 1, and an operand class at places 2 and later; the units of different places are separate.
- The gate rows carry the veto part 2^kv v; with the gate entries above, kv about 52 satisfies 200 + 2 d B <= 2^kv Kv, and the row
  L1 norm stays below 2^83.
- Sparse gates (the form for the Lean proof): every class keeps only the 16 shared columns with the largest weights of its dense
  gate, re-solved and re-certified the same way (linking/sparse_gates_test.py, certify_feature_gates.py): alphabet 69 of 69, largest
  gate bound -2,272.6, smallest margin 19.6%; names 552 of 552, largest gate bound -3,407.7, smallest margin 28.8% (all names still
  pass the 15% rule; NAMES_4B.txt is unchanged). The whole-table check then needs 16 products per (class, row): 1.51e9 for all 621
  classes, about 0.65e9 with the about 200 names project C uses. Data: certs/gates_4b.json (per class: columns, j, u, the own
  token's units and mantissas, S_k, anchor parts, the claimed bound rounded up to a multiple of 2^-20, the argmax row), from
  certs/feature_gates_alpha_K16_X13.json and feature_gates_names_K16_X13.json. Two coarser forms were measured and do not pay: a
  box / ball tree over the rows (alphabet: 1.85e6 node or row evaluations of 32 terms against 10.5e6 rows, only 5.7 times fewer)
  and a per-row norm bound (settles 55% of the alphabet's (class, row) pairs, 9% of the names').

## The layer and its checks
- Reading template for the 4B compiler: linking/reading_4b.py (COMPILER_READING=reading_4b; folder READING_4B_LIB = this folder; the
  names every 4B file uses in NAMES_4B_FILE.txt: project C's 200 names, a subset of NAMES_4B.txt, the same from F(0) on). It returns the marker row (ten anchors), the q, k,
  v and o rows (17 heads; keys lamK v + w e_1; one-hot value rows; feature o rows), one unit per (place, class) with its sparse
  certified gate (anchor parts on anchors 1, 3, 6; integer weights on the place's feature columns; veto exponent from the block
  check's clause, up to 55), the constant unit, and codes at exp -14 keyed by class name (name_<text> at place 1, the program
  vocabulary's names at places 2..17), "other" implicit; first_layer 1.
- Block file and the unchanged block checker: linking/build_reading_4b_block.py (assembled with the 4B compiler's kit and the table
  certificate in cert/), with project C's 200 names: read_block_4b.json (the block format the checker and the earlier paper's
  gen_block.py read; query heads 0..16 built, no query rows for heads 17..31): q 1,054, k 640, v 224, o 576, gate / up / down
  1,305 rows each: BLOCK PASSES (smallest margins v 1, o 1.01, g 1); 331 veto-zero columns are left for the programs.
- Exact test of the layer (linking/test_reading_4b.py): 300 random texts with any tokens, names and alphabet tokens at their
  places and earlier marks at reading places: 391,200 unit checks, 0 mismatches (stand-in names and project C's names alike).

## Column budget (2,212 veto-zero columns besides the anchors)
17 places: 16 x (32 feature + 69 code) = 1,616; place 1: 64 feature + one code per name used (about 200) = 264; constant column 1:
about 1,881, leaving about 331 for the programs' own gate codes (project A: about 120 needed).

## Certificate data for the Lean proof (R1)
- Heads: q bits and qn (read_layer.json), kn = 1, w and lamK, the anchor normalised value 16; the claimed margins per head under
  both rotation bounds (certs/heads_margins_32.json). The margins were computed with the frequencies in float32 as the kernel
  forms them; the contract's rotation ropeR uses the exact base^(-2i/128): the difference over 4,096 positions changes a score by
  far less than one unit, inside the margins of more than 600.
- Gates: per class (certs/feature_gates_*.json): token, feature columns, j, u, the anchor parts, S_k, the gate bound over all
  ordinary rows and the row where it is reached.
- Values: per feature column the source column, the residual column, o and sepBd; the sum of sepBd^2 (certs/sep_small_W15.json).
- Dependencies: contract Ok3 (attn_pick, rms_tight / rms_ok, lin_exact24, LinVal8, silu_neg / silu_pos), EqRowsW for the keys of
  the ordinary rows and of the mark, the veto certificate.
- Table update: project C adds up to 130 trained input rows (ids from 151,670). Every whole-table check (veto, names, alphabet
  gates, thr) is re-run on the final table before the certificate is issued.

## Frozen files (sha256; any change is announced with the new values)
- read_layer.json                b60771596ea763d1ee9c6b70581d7f3b81a36e040eec62573af9ddd97b0f0ca6
- NAMES_4B.txt (552 certified)   9a70cd13de56ee6b558c636a857d45b6a1f5f365924ee1d793256179d0dca918
- NAMES_4B_FILE.txt (200, project C; inner-tools/data/names200.txt)  562f35f9ffc480e8502a3bdbaeb56ade6cccb8c111ed8abc709e818605fd73c8
- read_block_4b.json (the final 17-place layer)                    9dd77bebc1db3308d4b8948c9cae31a99ef210db5729ef6e11eeb9609adfb12f
- reading_4b.json (codes, columns, units; the reading without its layer rows)  a4328d54fa1f1012b586a287f9c8c05590c02b6c5266655ed5e1f66e5e979fbd
- certs/heads_4b.json            7c8ecd5e3427d3b4b87fcc0148564002206a1c950925b64cfbaab6920de965cc
- certs/heads_4b_S0.json (S0 = -(sum of qy), the exact score at distance 0; S0 <= Poth for every head, smallest gap 15.3)
                                 4e8f294a9d22be1073dbd17444f2b5521abf0b031d9279f76c82e471803e0004
- certs/values_4b.json           74068ebb1488661c17b9c2705c9598e1d955d9a71af96357c922356cb949e1d8
- certs/gates_4b.json            f72aec28f300fa28c6c2746e0afde1fc5022da513d77dadafc3c01cc462bda55
