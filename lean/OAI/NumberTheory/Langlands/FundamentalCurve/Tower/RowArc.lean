module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.CentralClosure

import OAI.NumberTheory.Langlands.BlochKato.WeightClosure
import OAI.NumberTheory.Langlands.MotionArc.ArcProperties
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.FRep.Geo

/-! Paper 9, provenance of coefficient under base extension. -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open BlochKato GaloisReciprocity

open scoped ED.Standard Period.Canonical LocalWD.Canonical
attribute [local instance] _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.spine reciprocitySpine geoAPI

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid]

public theorem stationary_row_extension
    {F E : Type} [Field F] [Field E] [NumberField F] [NumberField E]
    (e : ClosureHom ℚ F) (f : ClosureHom F E)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)}
    (hX : X.Geometric) (hw : X.HasWeight ι (-1)) :
    let Y := (centralParam T.K e ι X).rep
    let e' := f.comp e
    let a : MotionArc T.K e e' := MotionArc.incl T.K f rfl
    -- Z_E is identified with the preimage of G_E in Z_F,
    -- compatibly with the projections.
    Topology.IsOpenEmbedding a.map ∧
    (∀ z, ZF.subtype T.K e (a.map z) = ZF.subtype T.K e' z) ∧
    (∀ z, ZF.gal T.K e (a.map z) = f.galMap (ZF.gal T.K e' z)) ∧
    (∀ z, z ∈ Set.range a.map ↔ ZF.gal T.K e z ∈ Set.range f.galMap) ∧
    -- Time on the subgroup. Any finite twist is likewise trivial
    -- there, as its group receives (t,1) at the identity.
    (∀ t, a.map (t,1) = (t,1) ∧ Y.ρ (t,1) = 1 ∧ ZF.gal T.K e' (t,1) = 1) ∧
    -- Row on actual restriction.
    (X.galRes f).Geometric ∧ (X.galRes f).HasWeight ι (-1) ∧
    (Y.comp a.map.toMonoidHom).Iso (centralParam T.K e' ι (X.galRes f)).rep := by
  intro Y e' a
  refine ⟨a.map_isOpenEmbedding,fun z => ?_, a.gal_map, a.mem_range_map, fun t => ?_,
    hX.galRes _, hw.galRes hX.finitelyRamified _, ?_⟩
  · rw [a.subtype_map]
    change 1 * _ * 1⁻¹ = _
    rw [one_mul, inv_one, mul_one]
  · exact ⟨by simp, (T.centralRecord e ι X hX hw).2.1 t, map_one (KF.gal _ _)⟩
  have sat : aut T.K e' ι (X.galRes f) = (aut T.K e ι X).comp a.map :=
    ((satake T.K e ι hX).res hX.finitelyRamified a).aut_eq
  have cen : centralParam T.K e' ι (X.galRes f) = (centralParam T.K e ι X).comp a.map := by
    rw [centralParam,centralParam,sat]
    ext z
    simp [show HasTime.time (a.map z) = HasTime.time z from rfl]
  rw [cen]
  exact ((centralParam.unitary T.K e hX hw).rep_comp a.map).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
