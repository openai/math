module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Thermal
public import OAI.NumberTheory.Langlands.EntropyGeoMetric
public import OAI.NumberTheory.Langlands.CAT0Mean
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.CapMetric

/-!
# The finite controller orbit

For a thermal average, on appending a hot controller, take the orbit of the
unaveraged state under shifts by arbitrary functions of the controller.
We study its metric barycenter, also its circumcenter.

All controller labels are allowed; for limits they increase under taking
products.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Lab

section Projection

variable {H : Geo finiteKit} (A : ALab finiteKit) (T : ℝ)

lemma convex_high :
    GeoConvex {y : State H A.lab | High (.reg A) y T} :=
  fun _ hx _ hy _ _ _ => High.interp hx hy _

lemma closed_high :
    IsClosed {y : State H A.lab | High (.reg A) y T} :=
  isClosed_eq (by fun_prop) (by fun_prop)

lemma proj_average (x : State H A.lab) :
    IsGeoProj {y | High (.reg A) y T} x (average A T x) := by
  have hp := (convex_high A T).isGeoProj (closed_high A T).isComplete
    ⟨_, high_anchor _ _ le_rfl⟩ x
  have h := Classical.epsilon_spec (p := fun y => High (.reg A) y T ∧
    ∀ z, High (.reg A) z T → dist x y ≤ dist x z)
    ⟨_,hp.mem, fun _ => hp.min⟩
  exact isGeoProj_of_min (convex_high A T) h.1 h.2

lemma high_average (x : State H A.lab) : High (.reg A) (average A T x) T :=
  (proj_average A T x).mem

end Projection

namespace Controller

section Shell

/-- Equidistant finite family around its barycenter. -/
structure Shell {I X : Type*} [Finite I] [MetricSpace X] (x : I → X) (c : X) (r : ℝ) : Prop where
  mean : IsGeoMean Set.finite_univ.toFinset (fun _ => 1) x c
  sphere : ∀ i, dist c (x i) = r

namespace Shell

variable {I J X : Type*} [Finite I] [Finite J] [MetricSpace X]
  {x : I → X} {y : J → X} {c d : X} {r s ε : ℝ}

lemma nonneg (h : Shell x c r) : 0 ≤ r := by
  obtain ⟨i,_⟩ := h.mean.weights.exists_pos
  rw [← h.sphere i]
  exact dist_nonneg

lemma variance (h : Shell x c r) (h' : ∀ i, dist d (x i) ≤ s) :
    r^2 + dist c d ^ 2 ≤ s^2 := by
  apply (mul_le_mul_iff_right₀ h.mean.weights.pos).mp
  rw [mul_add, Finset.sum_mul, Finset.sum_mul _ _ (s^2)]
  have := h.mean.variance d
  unfold geoEnergy at this
  simp_rw [h.sphere] at this
  refine this.trans (Finset.sum_le_sum fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (h' i) _) zero_le_one

lemma radius_le (h : Shell x c r) (h' : ∀ i, dist d (x i) ≤ s) :
    r ≤ s := by
  obtain ⟨i,_⟩ := h.mean.weights.exists_pos
  exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (h.variance h'))
    (dist_nonneg.trans (h' i))

lemma near (h : Shell x c r) (k : Shell y d s)
    (incl : ∀ i, ∃ j, dist (x i) (y j) ≤ ε) :
    r^2 + dist c d ^ 2 ≤ (s + ε)^2 ∧ r ≤ s + ε := by
  have aux (i) : dist d (x i) ≤ s + ε := by
    obtain ⟨j,hj⟩ := incl i
    exact (dist_triangle d (y j) _).trans (add_le_add (k.sphere j).le
      ((dist_comm ..).le.trans hj))
  exact ⟨h.variance aux,h.radius_le aux⟩

lemma incl (h : Shell x c r) (k : Shell y d s) (incl : ∀ i, ∃ j, x i = y j) :
    r^2 + dist c d ^ 2 ≤ s^2 ∧ r ≤ s := by
  simpa only [add_zero] using h.near k (ε := 0) fun i => by simpa using incl i

variable [CAT0 X] [CompleteSpace X]

lemma mem (h : Shell x c r) {S : Set X} (hs : GeoConvex S)
    (hc : IsClosed S) (hx : ∀ i, x i ∈ S) : c ∈ S :=
  h.mean.mem hs hc.isComplete fun i _ _ => hx i

lemma map {Y : Type*} [MetricSpace Y] [CAT0 Y] (h : Shell x c r) {f : X → Y} (hf : Isometry f) :
    Shell (fun i => f (x i)) (f c) r :=
  ⟨h.mean.map hf, fun i => (hf.dist_eq ..).trans (h.sphere i)⟩

end Shell
end Shell

variable {H : Geo finiteKit}
  (A : ALab finiteKit) (T : ℝ) (x : State H A.lab) (C : Lab finiteKit)

def op (f : C → A) : Gate (C.prod A.lab) (C.prod A.lab) :=
  ((Shift.reg A).fiberGate.pull ⟨f,True.intro⟩).gate

lemma op_apply (f : C → A) (i) : op A C f i = (i.1, i.2 + f i.1) := rfl

def orbit (f : C → A) : State H (C.prod A.lab) :=
  push (op A C f) (anchor H C T ⊗ₑ x)

def center : State H (C.prod A.lab) :=
  geoMean Set.finite_univ.toFinset (fun _ => 1) (orbit A T x C)

def radius : ℝ :=
  dist (center A T x C) (anchor H C T ⊗ₑ x)

lemma orbit_zero : orbit A T x C 0 = anchor H C T ⊗ₑ x := by
  have he : op A C 0 = .refl _ := Gate.ext fun i => Prod.ext rfl (add_zero _)
  rw [orbit, he, push_refl]

lemma push_orbit (f g : C → A) :
    push (op A C g) (orbit A T x C f) = orbit A T x C (f+g) := by
  rw [orbit, orbit, ← push_trans]
  congr 1
  exact Gate.ext fun i => Prod.ext rfl (add_assoc ..)

lemma orbit_mean :
    IsGeoMean Set.finite_univ.toFinset (fun _ => 1) (orbit A T x C) (center A T x C) :=
  isGeoMean_geoMean (geoWeights_one ⟨0,by simp⟩) _

lemma fixed (g : C → A) :
    push (op A C g) (center A T x C) = center A T x C := by
  symm
  apply (orbit_mean A T x C).eq_of_le
  apply le_of_eq
  symm
  refine Finset.sum_equiv (Equiv.addRight g) (fun _ => by simp) (fun f _ => ?_)
  rw [Equiv.coe_addRight, ← push_orbit, dist_push]

lemma shell : Shell (orbit A T x C) (center A T x C) (radius A T x C) := by
  refine ⟨orbit_mean A T x C, fun f => ?_⟩
  rw [orbit, ← fixed A T x C f, dist_push, radius]

lemma variance_average :
    (radius A T x C)^2 + dist (center A T x C) (anchor H C T ⊗ₑ average A T x) ^ 2 ≤
      dist x (average A T x) ^ 2 := by
  refine (shell A T x C).variance fun f => ?_
  have he : push (op A C f) (anchor H C T ⊗ₑ average A T x) = _ :=
    (high_average A T x).control ⟨f,True.intro⟩ le_rfl
  rw [orbit, ← he, dist_push]
  simp [dist_comm]

lemma radius_le : radius A T x C ≤ dist x (average A T x) :=
  le_of_sq_le_sq
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (variance_average A T x C)) dist_nonneg

lemma enlarge {B D : Lab finiteKit} (e : Gate D (B.prod C)) :
    (radius A T x C)^2 +
      dist (anchor H B T ⊗ₑ center A T x C)
        (push ((e.prod (.refl _)).trans (.assoc ..)) (center A T x D)) ^ 2 ≤
      (radius A T x D)^2 ∧
    radius A T x C ≤ radius A T x D := by
  let g := (e.prod (.refl A.lab)).trans (.assoc ..)
  refine ((shell A T x C).map (isometry_tens (anchor H B T) _)).incl
    ((shell A T x D).map (isometry_push g)) (fun i => ?_)
  let j (d : D) := i (e d).2
  refine ⟨j, ?_⟩
  have he : (op A D j).trans g = g.trans ((Gate.refl B).prod (op A C i)) :=
    Gate.ext fun _ => rfl
  rw [orbit, orbit, ← push_trans, he, push_trans]
  unfold g
  rw [push_trans, push_prod, push_anchor, push_refl, anchor_prod, push_assoc, push_prod, push_refl]

open _root_.Filter

def Extends (C D : Lab finiteKit) : Prop :=
  ∃ B : Lab finiteKit, Nonempty (Gate D (B.prod C))

lemma Extends.trans {C D E : Lab finiteKit}
    (h : Extends C D) (k : Extends D E) : Extends C E := by
  obtain ⟨_,⟨e⟩⟩ := h
  obtain ⟨_,⟨d⟩⟩ := k
  exact ⟨_,⟨(d.trans ((Gate.refl _).prod e)).trans (Gate.assoc ..).symm⟩⟩

def larger : Filter (Lab finiteKit) :=
  ⨅ C, 𝓟 {D | Extends C D}

lemma eventually_extends : ∀ᶠ D in larger, Extends C D :=
  le_principal_iff.mp (iInf_le _ C)

instance : larger.NeBot := by
  let : Nonempty (Lab finiteKit) := ⟨finiteKit.unit⟩
  refine iInf_neBot_of_directed (fun C D => ⟨C.prod D,?_,?_⟩) (fun C => ?_)
  · exact principal_mono.mpr (fun _ => Extends.trans ⟨_,⟨Gate.swap ..⟩⟩)
  · exact principal_mono.mpr (fun _ => Extends.trans ⟨_,⟨Gate.refl _⟩⟩)
  · exact principal_neBot_iff.mpr ⟨C.prod C,C,⟨Gate.refl _⟩⟩

lemma eventually_radius : ∀ᶠ D in larger, radius A T x C ≤ radius A T x D := by
  refine (eventually_extends C).mono ?_
  rintro D ⟨B,⟨e⟩⟩
  exact (enlarge A T x C e).2

end Controller
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
