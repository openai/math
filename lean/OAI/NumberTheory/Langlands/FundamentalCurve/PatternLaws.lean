module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Frac
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.Stage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Context.ContextShift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.ContactRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Geometry

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Context TimeGroup CategoryTheory

namespace Context
variable {Z : Type} [Monoid Z]

abbrev pairDiag (x y : Z) : free Z 1 ⟶ free Z 2 := pair ⟨0,x⟩ ⟨0,y⟩

abbrev pairShift (x y : Z) : free Z 2 ⟶ free Z 2 := pair ⟨0,x⟩ ⟨1,y⟩

abbrev pairSwap (Z : Type) [Monoid Z] : free Z 2 ⟶ free Z 2 := pair ⟨1,1⟩ ⟨0,1⟩

end Context

variable {G : Ground} [ContinuousConstSMul G.Z G.Pt]

def Ground.ptTwist (G : Ground) [ContinuousConstSMul G.Z G.Pt] (z : G.Z) :
    Pattern.Twist G.Pt G.Pt where
  base := Homeomorph.smul z
  factor _ := scale z
  continuous := continuous_const
  pos _ := scale_pos z

def Pattern.turn (a : Pattern G.Pt) (z : G.Z) : Pattern G.Pt :=
  a.twist (G.ptTwist z)

@[simp] theorem Pattern.turn_apply (a : Pattern G.Pt) (z : G.Z) (p) :
    a.turn z p = scale z * a (z • p) := rfl

@[simp] theorem Pattern.mem_carrier_turn (a : Pattern G.Pt) (z : G.Z) (p) :
    p ∈ (a.turn z).carrier ↔ z • p ∈ a.carrier := .rfl

namespace Sites.Frame
variable {k : Type} [CommRing k]


/-- Order calculus for powers of Y or the separated curve.
For arbitrary leg poses, restrictions follow from these and functoriality.
The intersection formula here is for ideals; for ideal systems as modules one needs
the soft comparison lemma as well. -/
structure PatternLaws (F : Frame k G.Z) (sep : Bool)
    (M : Marks G.Pt (F.stage sep (free G.Z 1)))
    (N : Marks G.Z (F.stage sep (free G.Z 2))) : Prop where
  unary : M.Fracs
  binary : N.Fracs
  unary_inj : Function.Injective M.ord
  binary_inj : Function.Injective N.ord
  turn (a z) : (M.ord a).restrict (F.sub sep (Context.shift _ z)) = M.ord (a.turn z)
  shift (b x y) : (N.ord b).restrict (F.sub sep (pairShift x y)) = N.ord (b.shift x y)
  flip (b) : (N.ord b).restrict (F.sub sep (pairSwap G.Z)) = N.ord b.flip
  parallel {x y} {b : Pattern G.Z} : x / y ∈ b.carrier →
    (N.ord b).restrict (F.sub sep (pairDiag x y)) = ⊥
  transverse {x y} {b : Pattern G.Z} {a} : x / y ∉ b.carrier → G.Restriction x y b a →
    (N.ord b).restrict (F.sub sep (pairDiag x y)) = M.ord a
  triangle {a b c : Pattern G.Z} (h : a.Triangle b c)
    (X : F.site.Test) (i j l : Label (F.idx X)) :
    (N.ord c).on (F.point sep X (pair i l)) ≤
      (N.ord a).on (F.point sep X (pair i j)) + (N.ord b).on (F.point sep X (pair j l))
  tube (X : F.site.Test) (i j) :
    F.contactIdeal X i j = (N.ord (.single 1 0)).on (F.point sep X (pair i j))

end Sites.Frame
end OAI.NumberTheory.Langlands.FundamentalCurve
