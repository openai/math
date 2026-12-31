module

public import OAI.NumberTheory.Langlands.GlobalAssembly.Square
public import OAI.NumberTheory.Langlands.GlobalAssembly.Morph
import OAI.NumberTheory.Langlands.NormModulus

/-!
# Uniqueness of localizations
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open CFT WeilAtlas

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

variable {X : ClassFamily K} {F : Type} [Field F] [NumberField F]
  {i : ClosureHom ℚ F} {v : Place F} {j : ClosureHom F v.Comp}
  {l r : LocalWeil v.Comp →ₜ* ZF K i}

theorem loc_unique [GlobalFormation] (t : IsWeilBase X)
    (hl : X.IsLoc i v j l) (hr : X.IsLoc i v j r) :
    ∃ z, ZF.gal K i z = 1 ∧ ∀ x, l x = z * r x * z⁻¹ := by
  let U := ZF.subtype K i
  have e (x) : TimeGroup.gal K (U (r x)) = TimeGroup.gal K (U (l x)) :=
    (ZF.galMap_gal ..).symm.trans
      ((congrArg i.galMap ((hr.gal x).trans (hl.gal x).symm)).trans (ZF.galMap_gal ..))
  have conj : ∃ w, TimeGroup.gal K w = 1 ∧ ∀ x, w * U (r x) / w = U (l x) := by
    refine conjugate t (U.comp r).toMonoidHom (U.comp l).toMonoidHom e ?_
    obtain ⟨T⟩ := exists_atlas P Q
    intro E f
    obtain ⟨n,h,⟨g,d⟩⟩ := ((Ledger.tail T f.toArrow).and (T.eventually_cut (arrow i))).exists
    refine ⟨_,T.f n,h,?_⟩
    intro x y z hy hz
    let A := MotionArc.incl K g.toClosureHom (congrArg Arrow.toClosureHom d.eq)
    have ry : A.map y = r x := ZF.subtype_injective K i ((subtype_incl
      (i := arrow i) (j := (T.f n).toArrow) _ _ _).trans hy)
    have lz : A.map z = l x := ZF.subtype_injective K i ((subtype_incl
      (i := arrow i) (j := (T.f n).toArrow) _ _ _).trans hz)
    let a : Spot F := ⟨v,j,hl.base⟩
    obtain ⟨b,⟨s⟩⟩ := a.extend A.f
    have m : a.gal x ∈ A.f.range :=
      ⟨_,(A.gal_map y).symm.trans ((congrArg _ ry).trans (hr.gal x))⟩
    obtain ⟨x,rfl⟩ := (s.mem _).mp m
    exact (hr.square A b.v b.loc b.base s.g s.cont s.eq x y ry).trans
      (hl.square A b.v b.loc b.base s.g s.cont s.eq x z lz).symm
  obtain ⟨w,g,e⟩ := conj
  obtain ⟨z,rfl⟩ := (ZF.mem_range_subtype_iff K i w).mpr ⟨1,(map_one _).trans g.symm⟩
  refine ⟨z,i.injective_galMap i.finite (by rw [ZF.galMap_gal,g,map_one]),fun x => ?_⟩
  apply ZF.subtype_injective
  rw [← div_eq_mul_inv,map_div,map_mul]
  exact (e x).symm

theorem loc_time [LocalReciprocity] (t : IsWeilBase X) (hl : X.IsLoc i v j l) (x) :
    (l x).1 = LocalWeil.ntime _ x := by
  rw [← t.time_cl,hl.cl_apply,IdeleClass.time_single,LocalReciprocity.localTime_classArith]

end OAI.NumberTheory.Langlands.GlobalAssembly
