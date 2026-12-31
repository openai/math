module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Skiff

/-!
# The normalized current over the total excursion layer.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

variable {R : Roster} {S : Shape R} {O : Layer S}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

namespace Layer

/-- The strand operation of Lintel, in expanded form here to minimize imports. -/
def totalWaterOp (O : Layer S) [NeZero O.level] : AbsOp (R.line ×ₛ S.atlas O.level) :=
  boxOp (Space.prod.isPullback ..)
    (R.chartOp Unit ⟨fun x _ => x, fun _ _ => rfl⟩) (S.atlasOp O.level)

/-- Top cycle over the layer. Pull as étale cycles along the forgetful map.
Only used in positive level on a valid layer. -/
def streamWater (O : Layer S) : ECy O.space (O.fdim S.dim + 1) := by
  classical
  exact if _ : NeZero O.level then
    ECy.pull O.forget (waterOf O.totalWaterOp _)
  else 0

/-- Product cycle with constant payload. -/
def cargo (O : Layer S) (P : Payload R.k) :
    ECy (O.space ×ₛ P.space) (O.fdim (S.dim + P.dim) + 1) :=
  ECy.cap (P.op.base (Space.prod.isPullback O.space P.space).flip) _ O.streamWater

end Layer

namespace Farm.Skiff

variable {M : Farm O} {P : Payload R.k} (W : M.Skiff P)

/-- Canonical current over the layer. -/
def current : M.Current (S.dim + P.dim) :=
  Classical.epsilon fun θ => ECy.push W.pair θ = O.cargo P

/-- The vertical charges from the payload current. -/
def revenue (μ : O.Tax) : M.Crop :=
  M.mint (S.dim + P.dim) W.current μ

/-- Generic map into the product of the excursion coordinates and the fibre. -/
def coords : M.space ⟶ (R.line ×ₛ S.atlas O.level) ×ₛ P.space :=
  Space.prod.lift (W.base ≫ O.forget) W.view

/-- Water and charge formulas. -/
structure Facts : Prop where
  /-- Exact pushforward normalization. -/
  push : ECy.push W.pair W.current = O.cargo P
  injective : Function.Injective (ECy.push W.pair : M.Current (S.dim + P.dim) →ₗ[ℚ] _)
  effective : ECy.Effective W.current
  /-- Formula on the open generic part. -/
  eval [NeZero O.level] {U : Space R.k} {u : U ⟶ M.space}
    (hu : PQPChart u) (hg : Set.range (ptMap (u ≫ W.base)) ⊆ O.generic) :
    ECy.eval u W.current =
      ((boxOp (Space.prod.isPullback _ _) O.totalWaterOp P.op).chain
        (flatOp (u ≫ W.coords))).eval (ptClass _)
  minted {μ : O.Tax} (hv : μ.Valid) :
    (W.revenue μ).Minted (S.dim + P.dim) W.current μ

end Farm.Skiff
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
