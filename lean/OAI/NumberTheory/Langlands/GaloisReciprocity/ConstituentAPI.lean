module

public import OAI.NumberTheory.Langlands.FRep.OpenKer
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.GeoInductionDefs
public import OAI.NumberTheory.Langlands.FinPlace.RelativeOf

/-!
# Reducing Clifford multiplicity

API. This is the Clifford-theoretic step in the source direction;
see `Payload` for proof from GeoAPI and PartingAPI.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {p : ℕ} [Fact p.Prime]

/-- Simple, with all sufficiently deep open normal restrictions multiplicity free. -/
def Solo (Z : FRep (QpBar p) (AbsGal ℚ)) : Prop :=
  Z.Simple ∧
  ∃ N : Subgroup (AbsGal ℚ), IsOpen (N : Set (AbsGal ℚ)) ∧
    ∀ M : Subgroup (AbsGal ℚ), M ≤ N → IsOpen (M : Set (AbsGal ℚ)) → M.Normal →
      ∀ S : FRep (QpBar p) M, S.Simple → S.homDim (Z.comp M.subtype) ≤ 1

/-- We can write a simple geometric representation as induced from
a tensor product: a simple geometric factor (constructed by extending
a type) and an open-kernel representation. We can arrange good behavior
at any prescribed finite set of good places. Substituting any open-kernel
line for that second factor would give a solo after inducing. -/
class HasStaves [PeriodRings] : Prop where
  part {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal ℚ)}
    (hs : X.Simple) (hg : X.Geometric) (s : Finset (FinPlace ℚ)) (ok : ∀ v ∈ s, X.Good v) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (f : ClosureHom ℚ F)
      (T W : FRep (QpBar p) (AbsGal F)),
      T.Simple ∧ T.Geometric ∧ W.OpenKer ∧
      X.Iso ((T.tensor W).galInd f) ∧
      (∀ v ∈ s, v.UnramOf f.base ∧
        ∀ u : FinPlace F, u.restrict f.base = v → T.Good u ∧ W.Good u) ∧
      (∀ Y : FRep (QpBar p) (AbsGal F), Y.dim = 1 → Y.OpenKer →
        Solo ((T.tensor Y).galInd f))

end OAI.NumberTheory.Langlands.GaloisReciprocity
