module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Civil
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTBasicAPI.BasicAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTInjectAPI.InjectAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Income

/-! # Civil at WT-ready palettes -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Wall AG AG.Space Lab
set_option autoImplicit false

variable (R : Roster)
  [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
  [MarkActionLaws R.p R.k R.n R.E]
  [MarkProper R.p R.k R.n R.E] [WTProgram R]
  [AG.Orientation R.k] [ChowPointAPI R.k]
  [FlatBasic R.k] [CycleAPI R.k]
  [PostmarkAPI R.p R.k R.n R.E] [J.Valid R.p R.k R.n R.σ]
  [WTBasicAPI R] [WTInjectAPI R]

variable {R} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {d : Dial S σ}

lemma civil (a : A.WTReady) (b : d.Valid) : Civil A d where
  state := WTBasicAPI.state A a d b
  tone h v i m e :=
    fullTone (WTBasicAPI.state A a d b i m e)
      (WTInjectAPI.injectBound A a d b i m e) h v
  through h v i m e C α :=
    (WTInjectAPI.injectBound A a d b i m e).wide_through
      (WTBasicAPI.state A a d b i m e) h v C α (fun _ => one_pos)

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

