module

public import OAI.NumberTheory.Langlands.CostWindow
public import OAI.NumberTheory.Langlands.PPHom

@[expose] public section

namespace OAI.NumberTheory.Langlands.RankPP.Window

variable {C : Ac} {R : Type} [AddCommGroup R] [Mul R] [PartialOrder R]
  {S T : RankPP C R}

/-- Compatibility of windows with a homomorphism: there exists a length-preserving
lift of the homomorphism to the destinations, commuting with specialization.
This allows comparing arbitrary PP calculations on specializations. -/
def Compat (U : S.Window) (V : T.Window) (f : S.Hom T) : Prop :=
  ∃ F : U.dst.Hom V.dst,
    (∀ {X} (q : U.dst.pred X), V.dst.len (F q) = U.dst.len q) ∧
    (∀ {X} (p : S.pred X), F (U.sp p) = V.sp (f p))

end OAI.NumberTheory.Langlands.RankPP.Window
