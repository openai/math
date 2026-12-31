module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.WireSys.RightAct.IntervalClassification

/-!
# Classification over open-subgroup invariant systems (dl:compact)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

variable (T)

/-- Compact fiber included into motion group. -/
def fiberIn (J : Type) : (J → T.K) →ₜ* (J → T.Z) where
  toFun k j := (1,k j)
  map_one' := rfl
  map_mul' _ _ := funext fun _ => Prod.ext (one_mul _).symm rfl
  continuous_toFun := continuous_pi fun _ => continuous_const.prodMk (continuous_apply _)

/-- Compact fiber subgroup action. -/
def compactAct (H : Subgroup (J → T.K)) : (T.prod J).RightAct H :=
  ((T.action J).comp (T.fiberIn J).toMonoidHom).comp H.subtype

/-- Invariant subsystem. -/
abbrev compactFix (H : Subgroup (J → T.K)) := (T.compactAct H).fix Set.univ

/-!
For an open subgroup:

* The invariant subsystem is contained in a product of **finite quotient**
  levels.
* It satisfies classification by splitting in the completed product.
* Every splitting of a cocycle with compact Lie target has all cells
  at Lie levels: by the kernel criterion of `Classification.splitting_level`,
  apply `lie_level` to the classifying homomorphism.

Also holds on intervals (`IntervalClassification`); details/corollaries in
`Tower.OpenClassification.CompactCases`.
-/

structure OpenClassification (H : Subgroup (J → T.K)) : Prop extends
    (T.compactAct H).IntervalClassification (T.compactFix H).incl where
  finite_level :
    ∃ q : J → LieQuotient T.K, (∀ j, Finite (q j).G) ∧
      T.compactFix H ≤ T.stages (fun j => .lie (q j))
  lie_level {G : Type} [Group G] [TopologicalSpace G] [IsLie G] (φ : H →ₜ* G) :
    ∃ q : J → LieQuotient T.K,
      (T.compactAct H).fix φ.ker ≤ T.stages (fun j => .lie (q j))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
namespace OAI.NumberTheory.Langlands.FundamentalCurve

class ProductCompactAPI : Prop where
  classification {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    {J : Type} [Finite J] (H : Subgroup (J → T.K)) (h : IsOpen (H : Set (J → T.K))) :
    T.OpenClassification H

end OAI.NumberTheory.Langlands.FundamentalCurve
