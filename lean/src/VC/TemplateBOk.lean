/-
VC.TemplateBOk: `TemplateOK` for every well-formed Template B program of a well-formed reading (the hypothesis `hB` of
`VC.main_final`), from VC.TemplateBFacts `templateB_ok'`, the producer for the programs with one sum (VC.TemplateBOne
`tb_producer_one`), the producer for the programs with several sums and the bf16 bridges for Template B (`EvalUnitsB`,
`WriterUnitsB`, VC.TemplateBBridgeProps): `templateB_ok_of` with the three as hypotheses, `templateB_ok_multi` with only the
producer for several sums as a hypothesis, and `templateB_ok` / `templateB_ok_all` with none (the producer for several sums:
VC.TemplateBMulti2 `tb_producer_multi`).
-/
import VC.TemplateBFacts
import VC.TemplateBOne
import VC.TemplateBBridgeProps
import VC.TemplateBMulti2

namespace VC

open VC.TB

/-- **`TemplateOK` for Template B** from the bf16 bridges for Template B and the producer for the programs with several sums (the
programs with one sum: `tb_producer_one`) -/
theorem templateB_ok_of {vq Kn Ks d F : ℕ} (hEU : EvalUnitsB) (hWU : WriterUnitsB)
    (hmulti : ∀ {C : Ctx} {P : ProgB} {codes : ℕ → Codes}, TBHyps C P codes → 1 < P.m → ∀ first : ℕ,
      TBProducer C P codes first)
    (Rd : Reading) (lib : AnsLib) (hRd : Rd.wfB vq d = true) (P : ProgB) (hwf : (Prog.B P).wfB Rd = true) :
    TemplateOK (hostC vq Kn Ks d F) Rd lib d vq (.B P) :=
  templateB_ok' Rd lib hRd P hwf hEU hWU
    (fun _ _ first h => if hm : P.m = 1 then tb_producer_one h hm first
      else hmulti h (by have := h.m1; omega) first)

/-- **the hypothesis `hB` of `main_final`**, from the same inputs -/
theorem templateB_ok_all_of {vq Kn Ks d F : ℕ} {Rd : Reading} {lib : AnsLib} (hEU : EvalUnitsB) (hWU : WriterUnitsB)
    (hmulti : ∀ {C : Ctx} {P : ProgB} {codes : ℕ → Codes}, TBHyps C P codes → 1 < P.m → ∀ first : ℕ,
      TBProducer C P codes first)
    (hRd : Rd.wfB vq d = true) :
    ∀ P : ProgB, (Prog.B P).wfB Rd = true → TemplateOK (hostC vq Kn Ks d F) Rd lib d vq (.B P) :=
  fun P hwf => templateB_ok_of hEU hWU hmulti Rd lib hRd P hwf

/-- **`TemplateOK` for Template B** with the bf16 bridges for Template B discharged (VC.TemplateBBridgeProps): from the producer for
the programs with several sums alone -/
theorem templateB_ok_multi {vq Kn Ks d F : ℕ}
    (hmulti : ∀ {C : Ctx} {P : ProgB} {codes : ℕ → Codes}, TBHyps C P codes → 1 < P.m → ∀ first : ℕ,
      TBProducer C P codes first)
    (Rd : Reading) (lib : AnsLib) (hRd : Rd.wfB vq d = true) (P : ProgB) (hwf : (Prog.B P).wfB Rd = true) :
    TemplateOK (hostC vq Kn Ks d F) Rd lib d vq (.B P) :=
  templateB_ok_of TBB.evalUnitsB_ok TBB.writerUnitsB_ok hmulti Rd lib hRd P hwf

/-- **`TemplateOK` for Template B**: every unit of a well-formed program with sums of a well-formed reading is made by `mkUnit`, and at
every mark row that calls it its stages run exactly and its writer writes its answer -/
theorem templateB_ok {vq Kn Ks d F : ℕ} (Rd : Reading) (lib : AnsLib) (hRd : Rd.wfB vq d = true) (P : ProgB)
    (hwf : (Prog.B P).wfB Rd = true) : TemplateOK (hostC vq Kn Ks d F) Rd lib d vq (.B P) :=
  templateB_ok_multi (fun h hm first => TB.tb_producer_multi h hm first) Rd lib hRd P hwf

/-- **the hypothesis `hB` of `main_final`**: `TemplateOK` for every well-formed Template B program of a well-formed reading -/
theorem templateB_ok_all {vq Kn Ks d F : ℕ} {Rd : Reading} {lib : AnsLib} (hRd : Rd.wfB vq d = true) :
    ∀ P : ProgB, (Prog.B P).wfB Rd = true → TemplateOK (hostC vq Kn Ks d F) Rd lib d vq (.B P) :=
  fun P hwf => templateB_ok Rd lib hRd P hwf

end VC
