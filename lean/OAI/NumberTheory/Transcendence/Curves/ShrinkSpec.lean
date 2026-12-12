module

public import OAI.NumberTheory.Transcendence.Curves.Algebra
public import OAI.NumberTheory.Transcendence.Curves.Basic
public import OAI.NumberTheory.Transcendence.Curves.SolMaps
public import Mathlib.Topology.Connected.PathConnected

/-!
# Shrinking an affine curve

For a smooth affine curve over a field of characteristic zero we need
cofinal charts by finite étale covers of punctured lines. We state the
projection and navigation specifications here:

* `Shrinking.projection`: a finite projection étale over 0, taking prescribed
  closed points to 0. Over a punctured line, this gives the desired cover.
* `Shrinking.inside`: basis of principal neighbourhoods of cover type.
* `CurveTopo`: charts, and lifting paths up to homotopy upon deleting finitely
  many points.
* `CurveConn`: comparison of geometric and analytic connectivity.

Also provides APIs for points, projection on complex points and so forth.
-/

@[expose] public section
noncomputable section

open Polynomial TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

/-- Geometrically connected (affine definition, quantifying over field
extensions). Includes nonempty. -/
def GeoConn (k A : Type) [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K], ConnectedSpace (PrimeSpectrum (K ⊗[k] A))

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

/-- A finite projection giving an affine cover after inverting `d`. The
particular choice of punctures is for convenience. -/
structure Projection (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  t : A
  finite : (aeval (R := k) t).Finite
  L : Line k
  B : Cover L
  [alg : Algebra A B]
  [tower : IsScalarTower k A B]
  t_map : algebraMap A B t = B.t
  away : IsLocalization.Away (aeval t L.d) B
  good : L.d.eval 0 ≠ 0
  one : L.d.eval 1 = 0
  neg_one : L.d.eval (-1) = 0

attribute [instance] Projection.alg Projection.tower

namespace Projection

variable (P : Projection k A)

/-- Element to invert in `A`. -/
def s : A := aeval P.t P.L.d

instance : IsLocalization.Away P.s P.B := P.away

variable {K : Type} [Field K] {ι : k →+* K}

/-- Projection on points. -/
def z (x : Sol ι A) := x P.t

@[simp]
lemma z_restrict (y : Sol ι P.B) :
    P.z (y.restrict A) = P.B.z y := by
  rw [z, Sol.restrict_apply, P.t_map]; rfl

lemma apply_s (x : Sol ι A) :
    x P.s = P.L.d.eval₂ ι (P.z x) := by
  let := ι.toAlgebra
  change Sol.equivAlgHom x (aeval _ _) = aeval (P.z x) _
  rw [← aeval_algHom_apply]; rfl

lemma ne_zero_of_z {x : Sol ι A} (h : P.z x = 0) : x P.s ≠ 0 := by
  rw [P.apply_s, h, ← map_zero ι, eval₂_at_apply]
  exact ι.injective.ne P.good

section

variable [Algebra k[X] A] [IsScalarTower k k[X] A]

private lemma z_eq (h : algebraMap k[X] A X = P.t) :
    P.z (ι := ι) = Sol.polynomialEquiv ι ∘ Sol.restrict k[X] := by
  funext x
  simp only [z, Function.comp_apply, Sol.polynomialEquiv_apply, Sol.restrict_apply, h]

end

lemma finite_fiber (a : K) : {x : Sol ι A | P.z x = a}.Finite := by
  let := (aeval (R := k) P.t).toRingHom.toAlgebra
  let : IsScalarTower k k[X] A := .of_algebraMap_eq (fun a => (aeval P.t |>.commutes a).symm)
  let : Module.Finite k[X] A := P.finite
  simp_rw [P.z_eq (aeval_X ..), Function.comp_apply, ← Equiv.eq_symm_apply]
  exact Sol.finite_restrictFiber ..

variable (σ : k →+* ℂ)

lemma isProperMap : IsProperMap (P.z (ι := σ)) := by
  let := (aeval (R := k) P.t).toRingHom.toAlgebra
  let : IsScalarTower k k[X] A := .of_algebraMap_eq (fun a => (aeval P.t |>.commutes a).symm)
  let : Module.Finite k[X] A := P.finite
  rw [P.z_eq (aeval_X ..)]
  exact (Sol.polynomialHomeo σ).isProperMap.comp (Sol.isProperMap_restrict _)

lemma mem_poles (x : Sol σ A) : P.z x ∈ P.L.poles σ ↔ x P.s = 0 := by
  rw [P.apply_s, P.L.mem_poles]

lemma range_restrict :
    Set.range (Sol.restrict A (ι := σ) (B := P.B)) = P.z ⁻¹' U (P.L.poles σ) := by
  rw [Sol.range_restrict_away P.s]
  ext; simp [P.mem_poles]

lemma finite_compl :
    (Set.range (Sol.restrict A (ι := σ) (B := P.B)))ᶜ.Finite := by
  rw [P.range_restrict, ← Set.preimage_compl, U, compl_compl]
  exact (P.L.poles σ).finite_toSet.preimage' fun z _ => P.finite_fiber z

lemma one_mem_poles : 1 ∈ P.L.poles σ := by
  rw [P.L.mem_poles, ← map_one σ, eval₂_at_apply, P.one, map_zero]

lemma neg_one_mem_poles : -1 ∈ P.L.poles σ := by
  rw [P.L.mem_poles, ← map_one σ, ← map_neg, eval₂_at_apply, P.neg_one, map_zero]

lemma two_le_poles : 2 ≤ (P.L.poles σ).card :=
  Finset.one_lt_card.mpr ⟨_,P.one_mem_poles σ,_,P.neg_one_mem_poles σ,by norm_num⟩

end Projection

/-- Shrinking specifications. -/
class Shrinking : Prop where
  projection (k A : Type) [Field k] [CharZero k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (S : Finset (MaximalSpectrum A)) :
    ∃ P : Projection k A, ∀ m ∈ S, P.t ∈ m.asIdeal
  inside (k : Type) {A : Type} [Field k] [CharZero k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (p : Ideal A) [p.IsPrime] (x : A) (hx : x ∉ p) :
    ∃ (L : Line k) (B : Cover L) (_ : Algebra A B) (s : A),
      IsScalarTower k A B ∧ IsLocalization.Away s B ∧ x ∣ s ∧ s ∉ p

lemma Shrinking.rational [Shrinking] [CharZero k] [SmoothCurve k A]
    (S : Finset (Sol (RingHom.id k) A)) :
    ∃ P : Projection k A, ∀ x ∈ S, P.z x = 0 := by
  classical
  let m (x : Sol (RingHom.id k) A) : MaximalSpectrum A :=
    ⟨RingHom.ker x, RingHom.ker_isMaximal_of_surjective x fun a => ⟨_, x.commutes a⟩⟩
  obtain ⟨P,h⟩ := Shrinking.projection k A (S.image m)
  exact ⟨P,fun x hx => h (m x) (Finset.mem_image_of_mem m hx)⟩

open Analytic Topology

/-- Topology specifications. Last conclusion concerns finite deletions. -/
class CurveTopo : Prop where
  chart {k A : Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {σ : k →+* ℂ} (x : Sol σ A) :
    ∃ e : Chart (Sol σ A) ℂ, x ∈ e.source
  loc {k : Type} (A : Type) [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (σ : k →+* ℂ) :
    LocallyPathConnectedSpace (Sol σ A)
  finite {k A : Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {σ : k →+* ℂ} {X : Type} [TopologicalSpace X]
      (f : C(X, Sol σ A)) (hf : IsOpenEmbedding f) (hfin : (Set.range f)ᶜ.Finite) :
    DenseRange f ∧ (ConnectedSpace X ↔ ConnectedSpace (Sol σ A)) ∧
    ∀ x y : X, Function.Surjective (fun p : πpath x y => p.map f)

/-- Connectivity specification. -/
class CurveConn : Prop where
  iff_connected {k : Type} (A : Type) [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (σ : k →+* ℂ) :
    GeoConn k A ↔ ConnectedSpace (Sol σ A)

variable [SmoothCurve k A]

lemma GeoConn.connected [CurveConn] (h : GeoConn k A) (σ : k →+* ℂ) :
    ConnectedSpace (Sol σ A) :=
  (CurveConn.iff_connected A σ).mp h

lemma GeoConn.pathConnected [CurveConn] [CurveTopo] (h : GeoConn k A) (σ : k →+* ℂ) :
    PathConnectedSpace (Sol σ A) := by
  have := CurveTopo.loc A σ
  exact pathConnectedSpace_iff_connectedSpace.mpr (h.connected σ)

namespace Projection
variable [CurveTopo] (P : Projection k A) (σ : k →+* ℂ)

lemma denseRange : DenseRange (Sol.restrict A (B := P.B) (ι := σ)) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).1

lemma connected_iff : ConnectedSpace (Sol σ P.B) ↔ ConnectedSpace (Sol σ A) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).2.1

lemma surjective_path (x y : Sol σ P.B) :
    Function.Surjective (fun p : πpath x y => p.map (Sol.restrictC A)) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).2.2 x y

include σ in
lemma geoConn_iff [CurveConn] : GeoConn k P.B ↔ GeoConn k A := by
  rw [CurveConn.iff_connected _ σ, CurveConn.iff_connected A σ, P.connected_iff]

end Projection

end OAI.NumberTheory.Transcendence.Curves
