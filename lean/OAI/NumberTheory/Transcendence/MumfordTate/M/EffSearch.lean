module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffSysOps
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactBoundSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.GeomAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellAPI

/-!
# Searching by systems
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm

open AlgebraicGeometry CategoryTheory Matrix
open Effective Deep Groups Measurement Cell Trellis
local notation "cc" => algebraMap ℚ ℂ

open scoped GeoSpace

/-- Interface to front computation: in particular, find a front given
a system with the target promise. -/
structure Access [EtaleAnFacts] (pp : PP) : Prop where
  semi_target : Can (SINDEX n, INPUT x : GeoSpace pp ⊥ n,
    semi (MeasurementTarget pp x.val))
  front : Can (SINDEX n, INPUT x : GeoSpace pp ⊥ n,
    ALL _ : MeasurementTarget pp x.val, actualFront pp x.val)

/-- Interface to pure-geometry search. -/
structure PrimitiveSearch (pp : PP) : Prop where
  semi_test : Can (SINDEX n, INPUT x : GeoSpace pp ⊥ n,
    semi (TwistedPrimitive pp x.val))
  present : Can (SINDEX n, INPUT x : GeoSpace pp ⊥ n,
    ALL _ : TwistedPrimitive pp x.val, primitivePresentation pp x.val)

open scoped KZScope

lemma semi_if : Can (INPUT c : Prop, ALL [Decidable c] (p q : Prop),
    semi p ⟶ₑ semi q ⟶ₑ semi (if c then p else q)) := by
  eff_intro c _ p q _ _
  eff_cases hc : c
  · eff
  · rw [ite_eq_left hc]
    eff
  · rw [ite_eq_right hc]
    eff

lemma embeds_rat [GeneratorInput] : Can (embedsEff ℚ) := by
  eff_use cc
  eff_apply GeneratorInput.rat eff_snd

attribute [local effect] semi_if embeds_rat GeneratorInput.rat

variable (pp : PP) [SysKit pp] [GeoSpaceTools]

@[effect] lemma semi_split : Can (SINDEX n m,
    INPUT (x : GeoSpace pp ⊥ n) (y : GeoSpace pp ⊥ m),
    INPUT q j, semi (SplitMaps x.val y.val q j)) := by
  unfold SplitMaps
  eff

@[effect] lemma semi_quotient : Can (SINDEX n m,
    INPUT (x : GeoSpace pp ⊥ n) (y : GeoSpace pp ⊥ m),
    INPUT q, semi (QuotientMap x.val y.val q)) := by
  unfold QuotientMap
  eff

/-! ## Computing thresholds -/

section
variable [SchAPI] [AffineAPI] [GeomAPI] [CellAPI]

@[effect] lemma semi_source : Can (SINDEX n,
    INPUT sp N, INPUT x : GeoSpace pp ⊥ n, semi (SourcePiece pp sp N x.val)) := by
  eff_intro' n sp N x
  eff_semi_via ∃ (A : DSch ℚ) (i t : ℤ) (r : (single A.obj).Frames cc i n),
    0 ≤ i ∧ i + 21 ≤ N + t ∧
    Smooth A.obj.π ∧ (if sp then IsProjective A.obj.π else IsAffine A.obj.X) ∧
    x.val = ((GeoSpace.cell pp ⊥ r).twist t).val
  · eff
  · exact ⟨fun ⟨A,i,t,r,h⟩ => ⟨A.obj,i,t,r,h⟩, fun ⟨A,i,t,r,h⟩ => by
      obtain ⟨A,rfl⟩ := DSch.surj A
      exact ⟨A,i,t,r,h⟩⟩

omit [SchAPI] [AffineAPI] [GeomAPI] [CellAPI] [GeoSpaceTools] in
lemma source_geo {n : Type} [DecidableEq n] [Fintype n]
    {x : Sys ⊥ n} {sp N} (h : SourcePiece pp sp N x) : Geometric pp ⊥ x := by
  obtain ⟨A,i,t,r,_,_,_,_,rfl⟩ := h
  exact ((GeoSpace.cell pp ⊥ r).twist t).geo

@[effect] lemma semi_bound : Can (SINDEX n,
    INPUT sp N, INPUT x : GeoSpace pp ⊥ n, semi (Bound pp sp x.val N)) := by
  eff_intro' n sp N x
  eff_semi_via ∃ (l : SEFI) (m : l → SEFI) (y : ∀ i, GeoSpace pp ⊥ (m i)),
    (∀ i, SourcePiece pp sp N (y i).val) ∧
    (if sp then ∃ q j, SplitMaps (GeoSpace.sum y).val x.val q j
      else x.val.Subquotient (GeoSpace.sum y).val)
  · eff
  · exact ⟨fun ⟨l,m,y,h⟩ => ⟨l.toFI,fun i => (m i).toFI,fun i => (y i).val,h⟩,
      fun ⟨l,m,y,h⟩ => ⟨.on l,fun i => .on (m i),fun i => ⟨y i, source_geo pp (h.1 i)⟩,h⟩⟩

end

/-! ## After twisting -/

section

variable [EtaleAnFacts]

lemma mixed_promised (acc : Access pp) :
    Can (SINDEX n, INPUT x : GeoSpace pp ⊥ n, ALL _ : MixedGoal pp x.val,
      mixedMeasurement pp x.val) := by
  have hs := acc.semi_target
  eff_intro' n x h
  eff_obtain y hy : FIND y : Σ m : SEFI, GeoSpace pp ⊥ m × Matrix n m ℚ,
      MeasurementTarget pp y.2.1.val ∧ QuotientMap y.2.1.val x.val y.2.2
  · eff_search
    · obtain ⟨m,V,g,h,q,hq⟩ := h
      exact ⟨⟨.on m, ⟨V,g⟩, q⟩, h, hq⟩
    · eff
    · eff
  eff_use y.1.toEFI
  eff_use y.2.1.val
  eff_use y.2.2
  eff_split
  · eff_split
    · eff
    eff_split
    · eff_change getE y.2.1
      eff
    eff_split
    · eff_apply acc.front y.1 y.2.1 hy.1 <;> eff
    · eff
  · exact hy.2

lemma pure_promised (acc : Access pp) (pr : PrimitiveSearch pp) :
    Can (SINDEX n, INPUT x : GeoSpace pp ⊥ n, ALL _ : PureGoal pp x.val,
      pureMeasurement pp x.val) := by
  have hs := acc.semi_target
  have hp := pr.semi_test
  eff_intro' n x h
  eff_obtain y hy : FIND y :
      Σ (l : SEFI) (m : l → SEFI), (∀ i, GeoSpace pp ⊥ (m i)) ×
        Matrix n (Σ i, (m i).α) ℚ × Matrix (Σ i, (m i).α) n ℚ,
      (∀ i, TwistedPrimitive pp (y.2.2.1 i).val) ∧
      MeasurementTarget pp (GeoSpace.sum y.2.2.1).val ∧
      SplitMaps (GeoSpace.sum y.2.2.1).val x.val y.2.2.2.1 y.2.2.2.2
  · eff_search
    · obtain ⟨l,m,V,p,g,h,q,j,s⟩ := h
      exact ⟨⟨.on l,fun i => .on (m i),
          fun i => ⟨V i,(GeoSpace.closed.iSum_iff).mp g i⟩,q,j⟩,
        p,h,s⟩
    · eff
    · eff
  eff_use y.1.toEFI
  eff_use fun i => (y.2.1 i).toEFI
  eff_use fun i => (y.2.2.1 i).val
  eff_use y.2.2.2.1
  eff_use y.2.2.2.2
  eff_split
  · eff_split
    · eff
    eff_split
    · eff
    eff_split
    · eff_intro i
      eff_split
      · eff_change getE (y.2.2.1 i)
        eff
      eff_apply pr.present _ (y.2.2.1 i) (hy.1 i) <;> eff
    eff_split
    · eff_apply acc.front _ (GeoSpace.sum y.2.2.1) hy.2.1 <;> eff
    · eff
  · exact ⟨fun i => (y.2.2.1 i).geo,hy.1,hy.2.2⟩

end

variable [EtaleAnFacts] [SchAPI] [AffineAPI] [GeomAPI] [CellAPI]

lemma mixed_search (acc : Access pp) (br : BoundedResult pp) :
    Can (INPUT n : EFI, ALL X : Sys ⊥ n,
      sysPeriodData (Geometric pp) ⊥ X ⟶ₑ
      SOME N : ℤ, getE N ∧ₑ INPUT a : ℤ, ALL _ : N ≤ a,
        mixedMeasurement pp (X.tateTwist tateSys a)) := by
  eff_intro n X h
  eff_obtain g := h
  let x : GeoSpace pp ⊥ n := ⟨X,g⟩
  eff_have : getE x
  · eff_apply (GeoSpace.of_period_data pp)
    · eff
    · eff
    eff_apply h
  eff_obtain N hN : FIND N, Bound pp false x.val N
  · eff_search
    · exact br.mixed_bound X g
    · eff
    · eff
  eff_use N
  eff_split
  · eff
  eff_intro a ha
  eff_apply (mixed_promised pp acc) _ (x.twist a) (br.mixed_goal X hN ha)
  · eff
  · eff

lemma pure_search (acc : Access pp) (pr : PrimitiveSearch pp) (br : BoundedResult pp) :
    Can (INPUT n : EFI, ALL (X : Sys ⊥ n) (_ : PurePart pp X),
      sysPeriodData (Geometric pp) ⊥ X ⟶ₑ
      SOME N : ℤ, getE N ∧ₑ INPUT a : ℤ, ALL _ : N ≤ a,
        pureMeasurement pp (X.tateTwist tateSys a)) := by
  eff_intro n X hp h
  eff_obtain g := h
  let x : GeoSpace pp ⊥ n := ⟨X,g⟩
  eff_have : getE x
  · eff_apply (GeoSpace.of_period_data pp)
    · eff
    · eff
    eff_apply h
  eff_obtain N hN : FIND N, Bound pp true x.val N
  · eff_search
    · exact br.pure_bound X hp
    · eff
    · eff
  eff_use N
  eff_split
  · eff
  eff_intro a ha
  eff_apply (pure_promised pp acc pr) _ (x.twist a) (br.pure_goal X hN ha)
  · eff
  · eff

end OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm
