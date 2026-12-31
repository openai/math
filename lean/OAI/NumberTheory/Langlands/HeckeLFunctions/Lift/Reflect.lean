module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Restrict
public import OAI.NumberTheory.Langlands.RestrictBound
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Packets

/-! Reflect lifting along a restriction that reflects order bounds. -/

@[expose] public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Langlands.FundamentalCurve.Sites OAI.NumberTheory.Langlands.FundamentalCurve.Forms
namespace OAI.NumberTheory.Langlands.HeckeLFunctions

variable {k : Type} [Field k] {C D : Display k} {P : Type}

namespace Lift

/-- Compatibility of decorated coefficient restriction maps. -/
lemma resm_restrict (T : VP (Deco.display k)) (d : Deco.Family D) (F : DisplayMap C D)
    {X Y : C.Test} (f : X ⟶ Y) :
    resm (decPull T (d.restrict F)) f = resm (decPull T d) (F.map f) := by
  refine congrArg (resm T)
    (show ((d.restrict F).hom f).arrow = (d.hom (F.map f)).arrow from ?_)
  apply Deco.arrow_ext
  exact (F.base_map f).symm

namespace Setup
open FundamentalCurve

variable [Points k] [AddCommGroup P] [Module ℝ P]
  {U : Setup D P} {F : DisplayMap C D} (a : U.ord.Reflects F)
  {X : C.Test}
include a

lemma reflect_row {s p e x y}
    (h : (U.restrict F).Row X s p e x y) :
    U.Row (F.obj X) s p e x y := by
  obtain ⟨g,t,u,ht,⟨n,hn,z,hz,E⟩,H⟩ := h
  exact ⟨g,t,u,ht,⟨n,hn,z,a.test hz,E⟩,H⟩

variable [Lattice P]

lemma reflect_gen {t p d} (h : (U.restrict F).Gen X t p d) :
    U.Gen (F.obj X) t p d := by
  obtain ⟨s,x,y,⟨fit,ok,r,pos,rf,eps,ep,et,rows⟩,h1,h2⟩ := h
  exact ⟨s,x,y,⟨fit,ok,r,pos,rf,eps,ep,et,fun i => reflect_row a (rows i)⟩,h1,h2⟩

variable [IsSite C] [IsSite D] [HaveOmega k] [U.Good]

lemma reflect_presented {t p d} (h : (U.restrict F).ext.Presented (Y := X) t p d) :
    U.ext.Presented (Y := F.obj X) t p d := by
  have le : (U.restrict F).span X ≤ U.span (F.obj X) :=
    Submodule.span_mono (fun _ hz => reflect_gen a hz)
  exact presented_iff.mpr (le (presented_iff.mp h))

lemma reflect_lifted [IsSiteMap F] {t p d} (h : (U.restrict F).ext.Lifted (Y := X) t p d) :
    U.ext.Lifted (Y := F.obj X) t p d := by
  refine Locally.map h F ?_
  intro Y f hf Z g
  erw [resm_comp_apply, resm_comp_apply]
  apply Extension.Presented.res
  -- Swap coefficient restrictions along f.
  erw [← resm_restrict (Deco.tSheaf k) U.family F f,
    ← resm_restrict (Deco.dSheaf k) U.family F f]
  exact reflect_presented a hf

end Setup
end Lift
end OAI.NumberTheory.Langlands.HeckeLFunctions
