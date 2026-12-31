module

public import OAI.NumberTheory.Langlands.LatticeModifications.JetSpace
public import OAI.NumberTheory.Langlands.WittVector.Unit
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Lifting jets -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG

variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
variable {l m : ℕ∞}

namespace JetRing

lemma residue_lower (h : 0 < l) (hle : l ≤ m) (x : JetRing p m R) :
    residue h (lower hle x) = residue (h.trans_le hle) x := by
  simp [residue_eq]

lemma residue_map (h : 0 < l) (f : R →+* S) (x : JetRing p l R) :
    residue h (map f x) = f (residue h x) := by
  simp [residue_eq]

variable [ZeroCast R p]

lemma isUnit_of_iff (h : 0 < l) (w : WittVector p R) :
    IsUnit (of (l := l) w) ↔ IsUnit w :=
  ⟨fun hw => (WittVector.isUnit_iff_coeff_zero w).mpr <| by
      rw [← residue_of h]
      exact hw.map _,
    fun hw => hw.map _⟩

lemma isUnit_iff (h : 0 < l) (x : JetRing p l R) :
    IsUnit x ↔ IsUnit (residue h x) := by
  obtain ⟨w, rfl⟩ := of_surjective x
  rw [residue_of, isUnit_of_iff h, WittVector.isUnit_iff_coeff_zero]

lemma matrix_isUnit_iff {I : Type*} [Fintype I] [DecidableEq I]
    (h : 0 < l) (x : Matrix I I (JetRing p l R)) :
    IsUnit x ↔ IsUnit ((residue h).mapMatrix x) := by
  simp only [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
  exact isUnit_iff h _

lemma matrix_isUnit_of_iff {I : Type*} [Fintype I] [DecidableEq I]
    (h : 0 < l) (x : Matrix I I (WittVector p R)) :
    IsUnit ((of (l := l)).mapMatrix x) ↔ IsUnit x := by
  simp only [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
  exact isUnit_of_iff h _

end JetRing

variable {n : ℕ} {E : Type}

namespace Gauge

/-- Truncate to a jet. -/
abbrev trunc (l : ℕ∞) :
    Gauge n E (WittVector p R) →* Gauge n E (JetRing p l R) :=
  map JetRing.of

@[simp] lemma lower_trunc (h : l ≤ m) (x : Gauge n E (WittVector p R)) :
    map (JetRing.lower h) (trunc m x) = trunc l x := by
  rw [trunc, ← map_comp_apply,
    show (JetRing.lower h).comp JetRing.of = (JetRing.of (p := p) (R := R)) from
      RingHom.ext (JetRing.lower_of h)]

lemma trunc_map (l : ℕ∞) (f : R →+* S) (x : Gauge n E (WittVector p R)) :
    trunc l (map (WittVector.map f) x) = map (JetRing.map f) (trunc l x) := by
  unfold trunc
  rw [← map_comp_apply, ← map_comp_apply,
    show (JetRing.map (l := l) f).comp JetRing.of =
        JetRing.of.comp (WittVector.map (p := p) f) from RingHom.ext (JetRing.map_of f)]

variable [ZeroCast R p]


private lemma out_isUnit (h : 0 < l) (x : Gauge n E (JetRing p l R)) (e : E) :
    IsUnit ((matrix x e).map JetRing.out) := by
  rw [← JetRing.matrix_isUnit_of_iff h]
  have h' : JetRing.of.mapMatrix ((matrix x e).map JetRing.out) = (x e).val := by
    ext : 1; exact JetRing.of_out _
  rw [h']
  exact (x e).isUnit

/-- Lift a jet by padding coefficients with zeros. -/
def out (h : 0 < l) (x : Gauge n E (JetRing p l R)) : Gauge n E (WittVector p R) :=
  fun e => (out_isUnit h x e).unit

lemma matrix_out (h : 0 < l) (x : Gauge n E (JetRing p l R)) (e : E) :
    matrix (out h x) e = (matrix x e).map JetRing.out := by
  rfl

@[simp] lemma trunc_out (h : 0 < l) (x : Gauge n E (JetRing p l R)) :
    trunc l (out h x) = x := by
  funext e
  apply Units.ext; ext : 1
  exact JetRing.of_out _

lemma out_map [ZeroCast S p] (h : 0 < l) (f : R →+* S) (x : Gauge n E (JetRing p l R)) :
    out h (map (JetRing.map f) x) = map (WittVector.map f) (out h x) := by
  funext e
  apply Units.ext; ext : 1
  exact JetRing.out_map _ _

end Gauge


namespace jet

open CategoryTheory
variable {k : Type} [CommRing k] [ZeroCast k p]

/-- Zero-padding lift (to finite or infinite precision). -/
@[expose] def lift (h : 0 < l) (m : ℕ∞) : jet p k n E l ⟶ jet p k n E m where
  app x := Gauge.trunc m (Gauge.out h x)
  naturality f x := by
    erw [jet.map_def, Gauge.out_map, Gauge.trunc_map]; rfl

lemma lift_lower (h : 0 < l) (hle : l ≤ m) :
    lift h m ≫ lower hle = 𝟙 (jet p k n E l) :=
  Space.hom_ext fun _ x => (Gauge.lower_trunc hle _).trans (Gauge.trunc_out h x)

end OAI.NumberTheory.Langlands.LatticeModifications.jet
