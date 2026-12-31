module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.WatchBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Shortfall
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.ShortfallBasic

/-!
# Raw torsion leakage as a criterion for product observations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active

open ArithmeticIntersections Arith Filter
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {X Y : B.R.N}
    (e : T.Active y)
    (A : T.Atlas) [A.Valid] {w : ℝ}

def shortfall (hw : 0 ≤ w) (f : Profile T.K)
    (S : Sb (e.F.bundle X).obj) (p : (T.prod J).pred (A.wire hw ⊗ₒ X)) : ℝ :=
  (e.atlas A).label.source.shortfall w f S (e.sat₂ p)

def load (hw : 0 ≤ w) (f : Profile T.K) (p : (T.prod J).pred (A.wire hw ⊗ₒ X)) :=
  (e.atlas A).label.source.load w f (e.sat₂ p)

def Fine (F : Filter (Profile T.K)) (hw : 0 ≤ w)
    (S : Sb (e.F.bundle X).obj) (p : (T.prod J).pred (A.wire hw ⊗ₒ X)) : Prop :=
  (e.atlas A).label.source.Fine F w S (e.sat₂ p)

variable {F : Filter (Profile T.K)} {hw : 0 ≤ w}
    {S : Sb (e.F.bundle X).obj} {p : (T.prod J).pred (A.wire hw ⊗ₒ X)}

theorem watches_of_fine [ActiveAPI] [B.Valid] [T.Valid] [e.Valid]
    (hp : (T.const y).mem p) (hs : IsTorsion S.quot) (h : e.Fine A F hw S p) :
    e.Watches A F hw S p :=
  ⟨hp, KernelSource.Fine.obs h hs (e.tape_neutral A hw) (e.neutral_bundle X).obj
    (e.neutral_sat₂ hp)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active
