module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductTower
public import OAI.NumberTheory.Langlands.ModelProperties

/-!
# Measured tensor realization of the products

In any model, the wire functor is exact and length-preserving.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections

variable [HasWireExtensions.{0}] {B : Base} [B.R.NeutralTensor] {T : Tower B}

theorem scales_unary (m : T.unary.Model) : m.wire.Scales 1 := by
  obtain ⟨s,_⟩ := m.lift (a := B.R.nInclT.seq B.R.genT) T.D.sub.incl
  exact (s.scales_iff _).mpr (AF.scales_one_iff.mpr ⟨B.R.exact_nGen,fun _ => rfl⟩)

theorem scales_prod [HasWireRealizations.{0}] [T.product.Valid]
    {J : Type} [Finite J] (m : (T.prod J).Model) : m.wire.Scales 1 := by
  obtain ⟨u⟩ : Nonempty T.unary.Model := inferInstance
  obtain ⟨k⟩ : Nonempty (T.prod (Option J)).Model := inferInstance
  obtain ⟨s,_⟩ := m.liftModel k (T.reindex ⟨some, Option.some_injective _⟩)
  obtain ⟨a,_⟩ := u.liftModel k (T.axis none)
  exact (s.scales_iff _).mpr ((a.scales_iff _).mp (scales_unary u))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
