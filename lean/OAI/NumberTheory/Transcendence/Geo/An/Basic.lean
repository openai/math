module

public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# The topology on complex points

We put on `X.pt ℂ` (for every scheme `X`, considered absolutely) the final topology from
all affine test schemes mapping to X. For an affine test `Sp R` we use the usual topology
of pointwise convergence. Thus functoriality doesn't require any finiteness hypotheses.

In particular we have the relative complex point space `π.An s`, the fiber over
`s : S.pt ℂ` in case of a scheme `π : X ⟶ S`, with its subspace topology.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology

namespace AlgebraicGeometry

variable {X Y Z S S' : Scheme.{0}}

namespace Scheme.pt

/-- Auxiliary: pointwise convergence for affine scheme points. -/
abbrev affineComplexTopology (R : Type) [CommRing R] : TopologicalSpace ((Sp R).pt ℂ) :=
  .induced (fun x => (x.toRingHom : R → ℂ)) inferInstance

/-- The analytic topology on complex points. -/
instance complexTopology : TopologicalSpace (X.pt ℂ) :=
  ⨆ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X),
    .coinduced g.pt (affineComplexTopology R)

private theorem isOpen_aux_iff {t : Set (X.pt ℂ)} :
    IsOpen t ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      IsOpen[affineComplexTopology R] (g.pt ⁻¹' t) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

theorem complexTopology_affine (R : Type) [CommRing R] :
    (complexTopology (X := Sp R)) = affineComplexTopology R := by
  ext t
  rw [isOpen_aux_iff]
  constructor
  · intro h
    have hid : (Scheme.Hom.pt (𝟙 (Sp R)) : (Sp R).pt ℂ → _) = id := funext pt_id
    simpa only [hid, Set.preimage_id] using h R (𝟙 _)
  · intro ht A inst g
    let := affineComplexTopology A
    let := affineComplexTopology R
    suffices Continuous[affineComplexTopology A, affineComplexTopology R] g.pt from
      ht.preimage this
    rw [affineComplexTopology, affineComplexTopology, continuous_induced_rng]
    rw [← Sp.map_pre g]
    simp only [Function.comp_def, Sp.map_pt, Sp.toRingHom_pt, continuous_pi_iff]
    intro r
    exact (continuous_apply (Sp.pre g r)).comp continuous_induced_dom

theorem isOpen_complex_iff {t : Set (X.pt ℂ)} :
    IsOpen t ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X), IsOpen (g.pt ⁻¹' t) := by
  rw [isOpen_aux_iff]
  apply forall_congr' fun R => forall_congr' fun _ => forall_congr' fun g => ?_
  rw [← complexTopology_affine]

end Scheme.pt

@[fun_prop]
theorem Scheme.Hom.continuous_pt (f : X ⟶ Y) : Continuous (f.pt : X.pt ℂ → _) := by
  refine continuous_def.2 fun t ht => Scheme.pt.isOpen_complex_iff.mpr fun R _ g => ?_
  have h : f.pt ∘ g.pt = ((g ≫ f).pt : (Sp R).pt ℂ → _) :=
    funext fun x => (pt.pt_comp g f x).symm
  rw [← Set.preimage_comp, h]
  exact Scheme.pt.isOpen_complex_iff.mp ht R (g ≫ f)

namespace Sp

variable (R : Type) [CommRing R]

theorem isEmbedding_toRingHom : IsEmbedding
    (fun x : (Sp R).pt ℂ => (x.toRingHom : R → ℂ)) := by
  refine ⟨⟨Scheme.pt.complexTopology_affine R⟩, fun x y h => ?_⟩
  exact Sp.ptEquiv.injective (DFunLike.coe_injective h)

theorem continuous_toRingHom_apply (r : R) :
    Continuous (fun x : (Sp R).pt ℂ => x.toRingHom r) :=
  (continuous_apply _).comp (isEmbedding_toRingHom R).continuous

variable {R}

theorem continuous_toRingHom {T : Type*} [TopologicalSpace T] {x : T → (Sp R).pt ℂ}
    (h : Continuous x) (r : R) : Continuous (fun t => (x t).toRingHom r) :=
  (continuous_toRingHom_apply R r).comp h

theorem continuous_point_iff {T : Type*} [TopologicalSpace T] {x : T → (Sp R).pt ℂ} :
    Continuous x ↔ ∀ r : R, Continuous (fun t => (x t).toRingHom r) :=
  (isEmbedding_toRingHom R).continuous_iff.trans continuous_pi_iff

theorem continuous_pt_iff {T : Type*} [TopologicalSpace T] {x : T → R →+* ℂ} :
    Continuous (fun t => pt (x t)) ↔ ∀ r : R, Continuous (fun t => x t r) := by
  rw [continuous_point_iff]
  simp only [toRingHom_pt]

@[fun_prop]
theorem continuous_pt {T : Type*} [TopologicalSpace T] {x : T → R →+* ℂ}
    (h : ∀ r : R, Continuous (fun t => x t r)) : Continuous (fun t => pt (x t)) :=
  continuous_pt_iff.mpr h

end Sp

namespace Scheme.Hom

/-- The analytic space of complex points above `s`. -/
abbrev An (π : X ⟶ S) (s : S.pt ℂ) : Type := {x : X.pt ℂ // π.pt x = s}

variable (f : X ⟶ Y) {π : X ⟶ S} {s : S.pt ℂ}

/-- Induced map on analytifications; `an` and `anSq` are common specializations. -/
def anOf {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s') : π.An s → π'.An s' :=
  fun x => ⟨f.pt x.1, h x⟩

section Square

variable {π' : Y ⟶ S'} {s' : S'.pt ℂ}
  (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s')

@[simp]
theorem anOf_val (x : π.An s) : (f.anOf h x).1 = f.pt x.1 := rfl

@[fun_prop]
theorem continuous_anOf : Continuous (f.anOf h) :=
  (f.continuous_pt.comp continuous_subtype_val).subtype_mk _

variable (k : S ⟶ S') (w : f ≫ π' = π ≫ k) (hs : k.pt s = s')

/-- Map on analytifications induced by a commutative square. -/
def anSq (w : f ≫ π' = π ≫ k) (hs : k.pt s = s') : π.An s → π'.An s' :=
  f.anOf (fun x => by rw [← pt.pt_comp, w, pt.pt_comp, x.2, hs])

@[simp]
theorem anSq_val (x : π.An s) : (f.anSq k w hs x).1 = f.pt x.1 := rfl

@[fun_prop]
theorem continuous_anSq : Continuous (f.anSq k w hs) :=
  f.continuous_anOf _

end Square

section Triangle

variable {π' : Y ⟶ S} (w : f ≫ π' = π)

/-- Map on analytifications for an S-morphism. -/
def an (w : f ≫ π' = π) : π.An s → π'.An s :=
  f.anOf (fun x => by rw [← pt.pt_comp, w, x.2])

@[simp]
theorem an_val (x : π.An s) : (f.an w x).1 = f.pt x.1 := rfl

@[fun_prop]
theorem continuous_an : Continuous (f.an (s := s) w) :=
  f.continuous_anOf _

theorem an_id (h : 𝟙 X ≫ π = π) :
    an (𝟙 X) (s := s) h = id :=
  funext fun _ => Subtype.ext (pt.pt_id _)

theorem an_comp {π'' : Z ⟶ S} (g : Y ⟶ Z) (w' : g ≫ π'' = π') :
    (f ≫ g).an (π := π) (π' := π'') (s := s)
        (by rw [Category.assoc, w', w]) = (g.an w') ∘ (f.an w) :=
  funext fun _ => Subtype.ext (pt.pt_comp _ _ _)

end Triangle

end Scheme.Hom

end AlgebraicGeometry
