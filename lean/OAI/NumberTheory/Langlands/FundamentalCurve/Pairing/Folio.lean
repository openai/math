module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Rated
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.Carries
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.GammaSections

/-!
# Ordinary chart and descent system for pairings

`Page` says that the ordinary chart is adequate for local valuation.
`Folio` supplies these conditions on a site and an enlargement (dropping
the test restriction); it also says that a section on the enlarged-site
chart will descend in the original site provided it agrees under
restriction to rated panels in the enlargement. Used for harmonic forms
and tropical symbols. For unary-stack pairing the enlargement may just
be the same site.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k] {n : ℕ} {K : Kit k}
variable {D D' : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]

theorem Panel.carries_id {b : Bunch K.G.Z n} {B}
    (F : Panel K b B) (m : Metering K) :
    F.Carries F m m (K.route (𝟙 _)) (𝟙 _) := by
  let r : Shift K K b b :=
    { toRoute := K.route (𝟙 _)
      f := 𝟙 _
      word := fun I => ⟨I,fun _ hx => hx⟩
      wire := AlgHom.id _ _
      eval := fun p a => by rw [K.route_id_act]; rfl }
  exact ⟨r,(Category.comp_id _).trans (Category.id_comp _).symm,m.compat_id,rfl⟩

/-- Chart valuation conditions. -/
structure Page (U : Setup D P) (X : D.Test)
    (F : Panel K (K.ord n) X.base.unop) (m : Metering K) : Prop where
  good : U.Good
  valid : m.Valid
  rated : Rated U X F m
  reaches (Y) : Nonempty (Y ⟶ X)

/-- Descent criterion. -/
def Matches (U : Setup D P) (X : D.Test) (F : Panel K (K.ord n) X.base.unop) (m : Metering K)
    (Q : D.Testᵒᵖ ⥤ Type 1) (x : SAt Q X) : Prop :=
  ∀ (b : Bunch K.G.Z n) (Y : D.Test) (G : Panel K b Y.base.unop), Rated U Y G m →
    ∀ f g : Y ⟶ X,
      F.Carries G m m (K.route (𝟙 _)) (baseMap f).unop →
      F.Carries G m m (K.route (𝟙 _)) (baseMap g).unop →
      rsec Q f x = rsec Q g x

/-- Descent system with enlarged site `D` and restricted site `D'`. -/
structure Folio (U : Setup D P) (U' : Setup D' P) (R : DisplayMap D' D)
    (X : D'.Test) (F : Panel K (K.ord n) X.base.unop) (m : Metering K) : Prop where
  large : Page U (R.obj X) F m
  small : Page U' X F m
  cmp : U.Compare U' R LinearMap.id
  descends (Q : D.Testᵒᵖ ⥤ Type 1)
    (he : ∀ Y, [Subsingleton Y.base.unop] → Subsingleton (SAt Q Y))
    (x : SAt Q (R.obj X)) :
    Matches U (R.obj X) F m Q x →
      Descends (X := X) (R.functor.op ⋙ Q) x

namespace Folio

variable {U : Setup D P} {U' : Setup D' P} {R : DisplayMap D' D}
  {X : D'.Test} {F : Panel K (K.ord n) X.base.unop} {m : Metering K}
variable (h : Folio U U' R X F m)

include h

theorem descend {r : Type} [Ring r] {Q : D.Testᵒᵖ ⥤ ModuleCat.{1} r}
    (he : ∀ Y, [Subsingleton Y.base.unop] → Subsingleton (Q.obj (.op Y)))
    (x : Q.obj (.op (R.obj X)))
    (hx : Matches U (R.obj X) F m (Q ⋙ forget _) x) :
    ∃ y : Γₘ (R.functor.op ⋙ Q), y.app X = x :=
  Γₘ.descends_iff.mp (h.descends (Q ⋙ forget _) he x hx)

end Folio

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
