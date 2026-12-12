module

public import OAI.NumberTheory.Transcendence.AffineSol
public import OAI.Topology.UniversalCover
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# Smooth affine base and marking

For spread, chart, line minus punctures, etc., in *Arithmetic estimates*.
The point (anchor) needn't be generic; in the §8 refinement
calculus we will take it generic on the main base.

Uses and adapts this project throughout, e.g. OAI.NumberTheory.Transcendence.PeriodSystems marking model,
universal-cover syntax from IteratedPeriods.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open scoped TensorProduct
open Function

@[expose] public section

/-- Smooth geometrically integral affine over a number field,
anchored at a complex point. -/
structure Hall where
  E : IntermediateField ℚ ℂ
  [finite : FiniteDimensional ℚ E]
  A : Type
  [ring : CommRing A]
  [alg : Algebra E A]
  [rat : Algebra ℚ A]
  [smooth : Algebra.Smooth E A]
  geometric (F : Type) [Field F] [Algebra E F] : IsDomain (A ⊗[E] F)
  a : Sol (algebraMap E ℂ) A

attribute [instance] Hall.finite Hall.ring Hall.alg Hall.rat Hall.smooth

variable (H J : Hall)

example : IsScalarTower ℚ H.E H.A := by infer_instance

instance : IsDomain H.A := by
  let e := Algebra.TensorProduct.rid H.E H.E H.A
  let := H.geometric H.E
  exact e.symm.injective.isDomain _

abbrev Hall.Pt := Sol (algebraMap H.E ℂ) H.A

/-- Morphism of bases (arrow points like the map on points).
Not required to preserve the anchor. -/
@[ext]
structure Hom where
  ψ : J.A →+* H.A
  le : J.E ≤ H.E
  comm (r : J.E) : ψ (algebraMap J.E J.A r) = algebraMap H.E H.A (IntermediateField.inclusion le r)

namespace Hom

variable {H J} {K L : Hall}

def pt (f : Hom H J) : C(H.Pt, J.Pt) where
  toFun x := ⟨x.toRingHom.comp f.ψ, fun _ => by
    rw [RingHom.comp_apply, f.comm, Sol.coe_toRingHom, x.commutes]; rfl⟩
  continuous_toFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _

@[simp] lemma pt_apply (f : Hom H J) (x : H.Pt) (r : J.A) :
    f.pt x r = x (f.ψ r) := rfl

def Anchored (f : Hom H J) : Prop := f.pt H.a = J.a

def id (H : Hall) : Hom H H where
  ψ := .id _
  le := le_rfl
  comm _ := rfl

def comp (g : Hom J K) (f : Hom H J) : Hom H K where
  ψ := f.ψ.comp g.ψ
  le := g.le.trans f.le
  comm _ := by rw [RingHom.comp_apply, g.comm, f.comm]; rfl

@[simp] lemma id_ψ : (id H).ψ = RingHom.id H.A := rfl
@[simp] lemma id_pt : (id H).pt = ContinuousMap.id H.Pt := rfl

@[simp] lemma comp_ψ (g : Hom J K) (f : Hom H J) : (g.comp f).ψ = f.ψ.comp g.ψ := rfl
@[simp] lemma comp_pt (g : Hom J K) (f : Hom H J) : (g.comp f).pt = g.pt.comp f.pt := rfl

@[simp] lemma id_comp (f : Hom H J) : (id J).comp f = f := rfl
@[simp] lemma comp_id (f : Hom H J) : f.comp (id H) = f := rfl
lemma comp_assoc (h : Hom K L) (g : Hom J K) (f : Hom H J) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

lemma Anchored.id : (id H).Anchored := rfl

lemma Anchored.comp {g : Hom J K} {f : Hom H J} (hg : g.Anchored) (hf : f.Anchored) :
    (g.comp f).Anchored := (congrArg g.pt hf).trans hg

end Hom

end

namespace Hall

variable (H : Hall)

/- Choose a marking space. Fallback here to keep cone small;
the API here is used with a geometric proof of existence. -/


private structure Place where
  T : Type
  [top : TopologicalSpace T]
  z : T
  p : C(T, H.Pt)
  eq : p z = H.a
  props : Nonempty (OAI.Topology.UniversalCover H.a) →
    IsCoveringMap p ∧ Surjective p ∧ SimplyConnectedSpace T

attribute [local instance] Place.top

private def chosen : Place H := by
  classical
  exact if h : Nonempty (OAI.Topology.UniversalCover H.a) then
    ⟨h.some.Cover, h.some.origin, h.some.proj, h.some.proj_origin,
      fun _ => ⟨h.some.covering, h.some.surjective, h.some.simply⟩⟩
    else
      ⟨H.Pt, H.a, .id H.Pt, rfl, fun h' => (h h').elim⟩

public section

def markSpace : (T : Type) × TopologicalSpace T := ⟨H.chosen.T, H.chosen.top⟩

/-- Universal covering space. -/
@[expose] def Mark : Type := H.markSpace.1

instance : TopologicalSpace H.Mark := H.markSpace.2

def zero : H.Mark := H.chosen.z

def loc : C(H.Mark, H.Pt) := H.chosen.p

@[simp] lemma loc_zero : H.loc H.zero = H.a := H.chosen.eq

theorem mark_properties [StronglyLocallyContractibleSpace H.Pt] [ConnectedSpace H.Pt] :
    IsCoveringMap H.loc ∧ Surjective H.loc ∧ SimplyConnectedSpace H.Mark :=
  H.chosen.props (OAI.Topology.exists_universalCover H.a)

end

end Hall

@[expose] public section

/-- Lifted morphism. -/
@[ext]
structure Pass (H J : Hall) extends Hom H J where
  lift : C(H.Mark, J.Mark)
  loc_lift (z : H.Mark) : J.loc (lift z) = toHom.pt (H.loc z)

attribute [simp] Pass.loc_lift

namespace Pass

variable {H J K L : Hall}

def Pointed (f : Pass H J) : Prop := f.lift H.zero = J.zero

lemma Pointed.anchored {f : Pass H J} (h : f.Pointed) : f.Anchored := by
  unfold Hom.Anchored
  rw [← H.loc_zero, ← f.loc_lift, h, J.loc_zero]

def id (H : Hall) : Pass H H :=
  ⟨.id _, .id _, fun _ => rfl⟩

def comp (g : Pass J K) (f : Pass H J) : Pass H K :=
  ⟨g.toHom.comp f.toHom, g.lift.comp f.lift, fun _ => by simp⟩

@[simp] lemma id_toHom : (id H).toHom = Hom.id H := rfl
@[simp] lemma id_lift : (id H).lift = ContinuousMap.id _ := rfl
@[simp] lemma comp_toHom (g : Pass J K) (f : Pass H J) :
    (g.comp f).toHom = g.toHom.comp f.toHom := rfl
@[simp] lemma comp_lift (g : Pass J K) (f : Pass H J) :
    (g.comp f).lift = g.lift.comp f.lift := rfl
@[simp] lemma id_comp (f : Pass H J) : (id J).comp f = f := rfl
@[simp] lemma comp_id (f : Pass H J) : f.comp (id H) = f := rfl
lemma comp_assoc (h : Pass K L) (g : Pass J K) (f : Pass H J) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

lemma Pointed.id : (id H).Pointed := rfl

lemma Pointed.comp {g : Pass J K} {f : Pass H J} (hg : g.Pointed) (hf : f.Pointed) :
    (g.comp f).Pointed := (congrArg g.lift hf).trans hg

end Pass

end

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
