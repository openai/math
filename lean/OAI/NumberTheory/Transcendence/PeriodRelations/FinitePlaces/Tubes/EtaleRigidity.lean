module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.HenselianAlgebras
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.SmoothSpec
public import OAI.NumberTheory.Transcendence.Deep.PBC.DevSpec

/-!
# Rigidity for affine henselization

Low- and high-side statements needed from the henselian theory.
The first compares to any characteristic-p special fiber cut out by an ideal with
radical √p, and includes a version for torsion complexes.
The second compares to generic fiber in the smooth case.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes
open CategoryTheory Limits AlgebraicGeometry Spread

universe u

/-- A map into X exhibits the generic fiber if it picks
precisely the absolute open fiber for p. We use this as terminology only here. For a localization-away
ring presentation on an affine scheme, use `high_map_loc`. -/
abbrev IsGeneric (p : ℕ) {W X : Scheme.{0}} (j : W ⟶ X) := RegionMap (High p) j

/-- A map into X exhibits a special fiber when it's a closed immersion,
characteristic p, hits all characteristic p field points. -/
structure IsSpecial (p : ℕ) {W X : Scheme.{0}} (i : W ⟶ X) : Prop where
  closed : IsClosedImmersion i
  low : InRegion (Low p) W
  pt (K : Type) [Field K] (h : (p : K) = 0) : Function.Surjective (i.pt : W.pt K → _)

namespace IsSpecial

variable {p : ℕ} {W X Y Z : Scheme.{0}} {i : W ⟶ X}

/-- Canonical lifting to henselization. -/
abbrev lift [IsAffine X] (h : IsSpecial p i) : W ⟶ Hen p X :=
  Hen.liftLow p i h.low

@[reassoc (attr := simp)]
lemma lift_π [IsAffine X] (h : IsSpecial p i) :
    h.lift ≫ Hen.π p X = i := Hen.liftLow_π ..

lemma naturality [IsAffine X] [IsAffine Y]
    (h : IsSpecial p i) {k : Z ⟶ Y} (h' : IsSpecial p k)
    {a : W ⟶ Z} {b : X ⟶ Y} (w : a ≫ k = i ≫ b) :
    a ≫ h'.lift = h.lift ≫ Hen.map p b :=
  Hen.liftLow_naturality _ _ _ _ _ w

lemma of_low (p : ℕ) (X : Scheme.{0}) :
    IsSpecial p ((Tubes.low p).incl X) where
  closed := inferInstance
  low := (Tubes.low p).mem X
  pt _ _ h := (((Tubes.low p).region X).bij h).surjective

lemma pullback (h : IsSpecial p i) {a : Z ⟶ W} {b : Y ⟶ X} {k : Z ⟶ Y}
    (sq : IsPullback a k i b) : IsSpecial p k where
  closed := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq h.closed
  low := h.low.of a
  pt K _ hp y :=
    let ⟨x,e⟩ := h.pt K hp (b.pt y)
    ⟨_, sq.ptLift_snd x y e⟩

lemma of_sp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) (hp : (p : B) = 0)
    (hk : RingHom.ker f ≤ (Ideal.span {(p : A)}).radical) :
    IsSpecial p (Sp.map f) where
  closed := IsClosedImmersion.spec_of_surjective _ hf
  low := low_sp _ hp
  pt K _ h x := by
    have sp : Ideal.span {(p : A)} ≤ RingHom.ker x.toRingHom := by simp [Ideal.span_le, h]
    have kp : (Ideal.span {(p : A)}).radical ≤ RingHom.ker x.toRingHom := by
      intro a ha
      obtain ⟨n, hn⟩ := ha
      have e := RingHom.mem_ker.mp (sp hn)
      rw [map_pow] at e
      exact RingHom.mem_ker.mpr (IsNilpotent.eq_zero ⟨_, e⟩)
    let r : B →+* K := RingHom.liftOfSurjective f hf ⟨_, hk.trans kp⟩
    have w : r.comp f = x.toRingHom :=
      congrArg Subtype.val ((RingHom.liftOfSurjective f hf).symm_apply_apply _)
    exact ⟨Sp.pt r, by rw [Sp.map_pt, Sp.toRingHom_pt, w, Sp.pt_toRingHom]⟩

end IsSpecial

/-- Rigidity for torsion complexes. -/
class RigidityTorsion : Prop where
  low (p : ℕ) (X : Scheme.{0}) [IsAffine X] :
    Geom.CompareTorsion.{_,_,u} (EtSite.map ((Tubes.low p).incl (Hen p X)))

/-- Practical forms for constant finite coefficients. -/
class Rigidity : Prop where
  special {p : ℕ} {W X : Scheme.{0}} [IsAffine X]
      {i : W ⟶ X} (h : IsSpecial p i) {n : ℕ} (hn : 0 < n) :
    (Et.pull (ZMod n) h.lift).Qiso
  high {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
      (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
      (p : ℕ) [IsLocalization.Away (p : R) K]
      {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Sp R) [Smooth f]
      {n : ℕ} (hn : IsUnit (n : R)) :
    (Et.pull (ZMod n) ((Tubes.high p).incl (Hen p X))).Qiso

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes
