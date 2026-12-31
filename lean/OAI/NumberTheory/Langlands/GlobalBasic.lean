module

public import OAI.NumberTheory.Langlands.MotionArc.Arc
public import OAI.NumberTheory.Langlands.TraceNorm
public import OAI.NumberTheory.Langlands.AdeleSplit
public import OAI.NumberTheory.Langlands.GlobalArtin
public import OAI.GroupTheory.Langlands.WeilTransfer

import OAI.NumberTheory.Langlands.AlgClosure.Countable
import OAI.GroupTheory.Langlands.TopAbMore

/-!
# Global Weil group

An axiomatic definition in terms of class maps on all the field subgroups
(see Tate's axioms for Weil groups) and a chosen model.

Time is split as usual, so the type of the Weil group is `TimeGroup K`
for a certain compact K with Galois projection.
-/

open OAI.GroupTheory.Langlands

open Topology TopologicalSpace

namespace OAI.NumberTheory.Langlands

public section

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

/-- Class maps on the field subgroups. -/
structure ClassFamily where
  cl {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) : ZF K ι →ₜ* IdeleClass F

/-- Separation by class maps at Galois levels. -/
@[expose] def ClassFamily.Separates {K : Type} [Group K] [TopologicalSpace K]
    [GalCompact K] (P : ClassFamily K) : Prop :=
  ∀ x : TimeGroup K,
    (∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (ι : ClosureHom ℚ F),
      ∃ y, ZF.subtype K ι y = x ∧ P.cl ι y = 1) →
    x = 1

variable {K}

/-- Axioms for a split model of the global Weil group with arithmetic
class maps. The time coordinate is the negative log absolute value.
-/
structure IsWeilBase (P : ClassFamily K) : Prop where
  isTopAb {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    IsTopAb (P.cl ι)
  cl_map {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E} (a : MotionArc K ι ι') (x : ZF K ι') :
    P.cl ι (a.map x) = IdeleClass.norm a.f.base (P.cl ι' x)
  ver_cl {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E} (a : MotionArc K ι ι') (x : ZF K ι) :
    ver a.map.toMonoidHom (P.cl ι').toMonoidHom x = IdeleClass.map a.f.base (P.cl ι x)
  separates : P.Separates
  time_cl {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (x : ZF K ι) :
    IdeleClass.time F (P.cl ι x) = x.1
  cl_time {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (t : Multiplicative ℝ) :
    P.cl ι (t, 1) = IdeleClass.sectionTime F t

/-- Axioms including compatibility with global reciprocity, fixing a normalization. -/
structure IsTate (P : ClassFamily K) : Prop extends IsWeilBase P where
  artGlobal_cl {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (x : ZF K ι) :
    artGlobal F (P.cl ι x) = TopAb.mk _ (ZF.gal K ι x)

end

noncomputable section

private structure Candidate where
  K : Type
  [g : Group K]
  [t : TopologicalSpace K]
  [gc : GalCompact K]
  [sc : SecondCountableTopology K]
  family : ClassFamily K

attribute [local instance] Candidate.g Candidate.t Candidate.gc Candidate.sc

private def fallback : Candidate := by
  letI : GalCompact (AbsGal ℚ) :=
    { projection := ContinuousMonoidHom.id _
      projection_surjective := fun x => ⟨x, rfl⟩ }
  exact { K := AbsGal ℚ, family := ⟨fun _ => 1⟩ }

open Classical in
private def candidate : Candidate :=
  if h : ∃ c : Candidate, IsTate c.family then h.choose else fallback

public section

/-- Chosen compact part of the global Weil group. -/
def GlobalWeilCompact : Type := candidate.K

@[no_expose] instance : Group GlobalWeilCompact := candidate.g
@[no_expose] instance : TopologicalSpace GlobalWeilCompact := candidate.t
@[no_expose] instance : GalCompact GlobalWeilCompact := candidate.gc
instance : SecondCountableTopology GlobalWeilCompact := candidate.sc

instance : MeasurableSpace GlobalWeilCompact := borel _
instance : BorelSpace GlobalWeilCompact := ⟨rfl⟩

/-- Global Weil group (over ℚ). -/
abbrev GlobalWeil := TimeGroup GlobalWeilCompact

variable {F : Type} [Field F] [NumberField F]

/-- Global Weil group over `F` (a field subgroup of `GlobalWeil`). -/
abbrev GW (ι : ClosureHom ℚ F) := ZF GlobalWeilCompact ι

def GW.classArith (ι : ClosureHom ℚ F) : GW ι →ₜ* IdeleClass F :=
  candidate.family.cl ι

@[expose] def GW.family : ClassFamily GlobalWeilCompact :=
  ⟨GW.classArith⟩

def GW.classGeom (ι : ClosureHom ℚ F) : GW ι →ₜ* IdeleClass F :=
  (GW.classArith ι)⁻¹

theorem GW.classGeom_apply (ι : ClosureHom ℚ F) (x : GW ι) :
    GW.classGeom ι x = (GW.classArith ι x)⁻¹ := by rfl

/-- The chosen model satisfies the axioms of a global Weil group. -/
class GlobalWeilLaws : Prop where
  model : IsTate GW.family

theorem GlobalWeilLaws.of_model {K : Type} [Group K] [TopologicalSpace K]
    [GalCompact K] [SecondCountableTopology K] {P : ClassFamily K}
    (h : IsTate P) : GlobalWeilLaws := by
  have hex : ∃ c : Candidate, IsTate c.family := ⟨{ K, family := P }, h⟩
  constructor
  change IsTate candidate.family
  rw [candidate, dite_eq_left hex]
  exact hex.choose_spec

end
end
end OAI.NumberTheory.Langlands

public section

namespace OAI.NumberTheory.Langlands.GlobalWeilLaws

open GW

variable [GlobalWeilLaws] {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

theorem isTopAb_classArith : IsTopAb (classArith ι) :=
  model.isTopAb ι

theorem surjective_classArith : Function.Surjective (classArith ι) :=
  (isTopAb_classArith ι).surjective

theorem time_classArith (x : GW ι) :
    IdeleClass.time F (classArith ι x) = x.1 :=
  model.time_cl ι x

theorem classArith_time (t : Multiplicative ℝ) :
    classArith ι (t, 1) = IdeleClass.sectionTime F t :=
  model.cl_time ι t

theorem artGlobal_classArith (x : GW ι) :
    artGlobal F (classArith ι x) = TopAb.mk _ (ZF.gal _ ι x) :=
  model.artGlobal_cl ι x

theorem isTopAb_classGeom : IsTopAb (classGeom ι) :=
  (isTopAb_classArith ι).inv

theorem time_classGeom (x : GW ι) :
    IdeleClass.time F (classGeom ι x) = x.1⁻¹ := by
  rw [classGeom_apply, map_inv, time_classArith]

variable {ι} {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
    (a : MotionArc GlobalWeilCompact ι ι')

theorem classArith_map (x : GW ι') :
    classArith ι (a.map x) = IdeleClass.norm a.f.base (classArith ι' x) :=
  model.cl_map a x

theorem ver_classArith (x : GW ι) :
    ver a.map.toMonoidHom (classArith ι').toMonoidHom x =
      IdeleClass.map a.f.base (classArith ι x) :=
  model.ver_cl a x

theorem classGeom_map (x : GW ι') :
    classGeom ι (a.map x) = IdeleClass.norm a.f.base (classGeom ι' x) := by
  rw [classGeom_apply, classGeom_apply, map_inv, classArith_map]

theorem ver_classGeom (x : GW ι) :
    ver a.map.toMonoidHom (classGeom ι').toMonoidHom x =
      IdeleClass.map a.f.base (classGeom ι x) := by
  change ver _ (invMonoidHom.comp (classArith ι').toMonoidHom) x = _
  rw [← map_ver, ver_classArith, classGeom_apply, map_inv]
  rfl

end OAI.NumberTheory.Langlands.GlobalWeilLaws
