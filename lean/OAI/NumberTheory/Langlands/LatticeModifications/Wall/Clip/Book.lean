module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Read
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portable

/-!
Pricing inputs at a specified seal family. A stock augments a bare
coupon representative with geometry through the bare stamp.
`Book.Assets` is compatibility with bare pricing;
`Book.Honest` is the read criterion for incidence in the marker;
`Book.Portable` is transport under a relabel.

`Quote` for the *output* pricing relation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open AG
variable {R : Roster} {S : Shape R} {A : Ordnance S} {X Y : A.Rig}
  {j : S.Panel} {Z : Space (WittVector R.p R.k)}
  {u : EStamp X.farm.gd}

lemma along (a : X.Arrow Y) :
    Along Y.farm.param X.farm.param a.farmMap.map := by
  intro B y
  rw [a.farmMap.param_eq, show a.farmMap.layer.e = 1 from a.unit]
  exact pow_one _

abbrev Through.up (w : Through A.T j X.farm.param u Z) (a : X.Arrow Y) :
    Through A.T j Y.farm.param (u.pull a.farmMap.gdMap) Z :=
  w.pull a.farmMap.gdMap (along a)

open _root_.CategoryTheory _root_.WittVector

/-- Toll to be read by the marked prices. -/
structure Goal (S : Shape R) (Seal : Setting R → Type) where
  toll {D : Setting R} (c : Seal D) {F : FieldOver R.toGround} (C : Scene S F)
    (σ : Tag R.p F.K) (h : ∀ j, C.tag j = σ) (U : Set D.Stone) (t : ℝ)
    (x : C.Strings) (l : D.Stone) : ℝ

structure Book (Z : Space (WittVector R.p R.k)) (j : S.Panel) (Seal : Setting R → Type)
    where
  Stock (A : Ordnance S) (c : Seal A.D) (n : ℕ+) (U : Set A.D.Stone)
    (X : A.Rig) (u : EStamp X.farm.gd) (w : Through A.T j X.farm.param u Z) : Prop

/-- Red special support of an effective fee. -/
abbrev Face {O : Layer S} (M : Farm O) (p : VDivR M.param) : Subsp M.special.space :=
  M.special.space.red (M.supp p)

abbrev Panels (S : Shape R) (Z : Space (WittVector R.p R.k)) :=
  S.Panel → EPicR (GD.discrete (Z.baseChange constantCoeff))

/-- At bare through: specialization and panel relation on bare support. -/
def Through.FaceValue {O : Layer S} {M : Farm O} {u : EStamp M.gd} {T : Trait S}
    (w : Through T j M.param u Z) (p : u.Vertical M.param) (L : Panels S Z) : Prop :=
  let i := (Face M p.imprint).ι
  ∃ g, w.Shows (i ≫ M.spIncl) g ∧
    ∃ m : (M.special.gd.restrict i).Map (GD.discrete _) g,
      ∀ k, EPicR.pull m (L k) =
        EPicR.pull (M.special.gd.restrictMap i) (M.hrz (Regalia.kronecker k))

variable {Seal : Setting R → Type}

namespace Book
variable (b : Book Z j Seal)

/-- Geometric and bare price compatibility of stocks.
In `up` the stamp for `Y` needn't syntactically be the pullback; in
`union` it needn't be the product. -/
structure Assets (bare : Brocade S) (A : Ordnance S)
    (c : Seal A.D) (c₀ : bare.Seal A.D) (n : ℕ+) (L : Panels S Z) : Prop where
  issue {U} : A.D.Coin U → ∃ X u w, b.Stock A c n U X u w
  priced {U X u w} : b.Stock A c n U X u w →
    ∃ p : u.Vertical X.farm.param, bare.Prices c₀ n U X p.imprint
  up {U} {X Y : A.Rig} {u w} (a : X.Arrow Y) : b.Stock A c n U X u w →
    ∃ v z, b.Stock A c n U Y v z ∧
      ((u.pull a.farmMap.gdMap).ideal = v.ideal → (w.up a).Agrees z)
  agree {U V X u v w z} : b.Stock A c n U X u w → b.Stock A c n V X v z →
    U ⊆ V → v.ideal ≤ u.ideal → w.Agrees z
  union {U V X u v w z} : b.Stock A c n U X u w → b.Stock A c n V X v z →
    Disjoint U V → ∃ s t, b.Stock A c n (U ∪ V) X s t
  face {U X u w} : b.Stock A c n U X u w → ∀ p, w.FaceValue p L

def Honest (A : Ordnance S) (c : Seal A.D) (n : ℕ+) (I : QIdeal Z)
    (goal : Goal S Seal) : Prop :=
  ∀ ⦃U X u w⦄, b.Stock A c n U X u w →
    ∀ ⦃F : FieldOver R.toGround⦄ ⦃C : Scene S F⦄ ⦃t⦄, A.Active C t →
      ∀ σ (h : ∀ j, C.tag j = σ) (y : C.Framed) l x, X.M.Arrived X.r t y.pilot l x →
        w.Aims I x (goal.toll c C σ h U ((n:ℕ) * A.depth) y.strings l)

def Portable (A : Ordnance S) {E : Setting R} (v : E.View A.D)
    (c : Seal A.D) (c' : Seal E) (n : ℕ+) (U : Set A.D.Stone) : Prop :=
  ∀ ⦃X u w⦄, b.Stock A c n U X u w →
    b.Stock (A.retitle E) c' n (v.project ⁻¹' U) (X.relabel v) u w

end Book

/-- Output pricing data. -/
structure Quote (S : Shape R) (Seal : Setting R → Type) where
  aperture : ℝ
  Prices {A : Ordnance S} (c : Seal A.D) (n : ℕ+)
    (U : Set A.D.Stone) (X : A.Rig) (e : VDivR X.farm.param) : Prop
  cash {A : Ordnance S} {c : Seal A.D} {n U X e} : Prices c n U X e → RealCoeff.Rational e

abbrev Form (S : Shape R) :=
  StencilForm S.dim ((S.Panel → ℝ) × ℝ)

def Quote.market (q : Quote S Seal) (goal : Goal S Seal) (form : Form S) : Brocade S where
  aperture := q.aperture
  Seal := Seal
  toll := goal.toll
  Prices := q.Prices
  form := form

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
