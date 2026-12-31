module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Packets

/-!
# Generator rows without redundant principal terms

For FC §70 and P3, the row predicate expressed using just finite rational
combinations of point squares with their theta terms. No extra ordinary
principal summands needed: these absorb into the unit.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Phi

open Analysis.Langlands

open CategoryTheory

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}
variable {E : Type} [AddCommGroup E] [Module ℚ E]

/-- Finite rational combinations of point squares with theta terms. -/
noncomputable def thetaRows (f : E →ₗ[ℚ] Phi R) : Submodule ℚ (Square ℚ E × Trop k R) :=
  Submodule.span ℚ {z | ∃ p, z.1 = Square.sq ℚ p ∧ Lift (f p) z.2}

variable {f : E →ₗ[ℚ] Phi R} {x : Square ℚ E} {d : Trop k R}

lemma thetaRows_sub {z} (h : z ∈ thetaRows f) : LiftOf f z.1 z.2 := by
  induction h using Submodule.span_induction with
  | mem z h =>
    obtain ⟨p,e,h⟩ := h
    rw [e]
    exact .sq h
  | zero => exact .zero
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact a.smul c

lemma LiftOf.theta (h : LiftOf f x d) :
    ∃ d', (x,d') ∈ thetaRows f ∧ d' - d ∈ Trop.principals k R := by
  induction h with
  | sq h =>
    exact ⟨_, Submodule.subset_span ⟨_,rfl,h⟩, by rw [sub_self]; exact Submodule.zero_mem _⟩
  | principal h =>
    exact ⟨0,(thetaRows f).zero_mem, Submodule.sub_mem _ (Submodule.zero_mem _) h⟩
  | add _ _ a b =>
    obtain ⟨d',ha,ha'⟩ := a
    obtain ⟨e',hb,hb'⟩ := b
    exact ⟨d'+e',(thetaRows f).add_mem ha hb, by rw [add_sub_add_comm]; exact add_mem ha' hb'⟩
  | smul c _ a =>
    obtain ⟨d',ha,ha'⟩ := a
    exact ⟨c • d',(thetaRows f).smul_mem _ ha, by rw [← smul_sub]; exact Submodule.smul_mem _ _ ha'⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Phi

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms

variable {k : Type} [Field k] [Points k] {D : Display k}
    {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P] {U : Setup D P} [U.Good]
    {X : D.Test} {s : U.ord.S} {p e : P}

theorem row_theta {x y} :
    U.Row X s p e x y ↔ ∃ a b,
      (x,a) ∈ Phi.thetaRows (U.dec X).Still.subtype ∧
      U.ord.Trace s X p e b ∧
      y = Trop.map ((U.dec X).inc ≫ (U.dec X).mer).hom a - Trop.map (U.toMer s X).hom b := by
  rw [row_iff]
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    obtain ⟨d,hd,h⟩ := ha.theta
    refine ⟨d,_,hd,hb.add_inc (Trop.map_mem_principals (U.dec X).inc.hom h),?_⟩
    rw [map_add, ← trop_comp, U.inc_toMer, ← trop_comp, map_sub]
    abel
  · rintro ⟨a,b,ha,hb,rfl⟩
    exact ⟨a,b,Phi.thetaRows_sub ha,hb,rfl⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
