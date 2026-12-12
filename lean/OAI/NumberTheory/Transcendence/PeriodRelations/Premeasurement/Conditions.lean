module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Shadow
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti
public import OAI.NumberTheory.Transcendence.Geo.Betti.IntegralGL
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Sys

/-!
# Premeasurement conditions

* `Shape`: indices for cohomology basis and a nonsingular rational
  pairing.
* `Seat`: lattice basis at a point z of the plane for the scene at a
  complex realization of parameters. Gives integral monodromy.
* `Valid`: flag+pairing compatible with monodromy; cusp spanning.
* `Stable`: for rational anchor a realizing z, flag+pairing compatible
  with gauge action. Enables reading a gauge system from the T-part: the
  *shadow*.

As in `One/M/Pre`.

Convention: `U ⊕ F ⊕ T` (right associated) for cohomology basis.
`IsGood` condition references a matrix preserving the flag U ≤ U+T,
acting on F by a similarity (pairing b). Intended reader flags:
E = dual(cohomology/U), H = dual(F), measured V = dual(T).

Code based on e.g. `One/M/WalkBasis`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

open AlgebraicGeometry CategoryTheory Polynomial MumfordTate.M Betti Curves
open Groups Matrix Module

/-- Discrete parameters. -/
structure Shape where
  u : ℕ
  f : ℕ
  t : ℕ
  b : GL (Fin f) ℚ

namespace Shape
variable (P : Shape)
abbrev U := Fin P.u
abbrev F := Fin P.f
abbrev T := Fin P.t
abbrev I := P.U ⊕ P.F ⊕ P.T
abbrev bC : GL P.F ℂ := GeneralLinearGroup.map (algebraMap ℚ ℂ) P.b
end Shape

variable {n r : ℕ} {A : Type} [CommRing A]

namespace Scene
variable (S : Scene n r A) (s : A →+* ℂ)

abbrev coeff (z : ℂ) (R T : Type) [CommRing R] [CommRing T] [Algebra R T] :
    S.B s z R →ₗ[R] S.B s z T :=
  S.cell.castB (point s z) r R T

variable {s}

lemma coeff_tr [StiffGeometry] (R T : Type) [CommRing R] [CommRing T] [Algebra R T]
    {z w : S.plane s} (p : πpath z w) (v) :
    S.coeff s w R T (S.tr s R p v) = S.tr s T p (S.coeff s z R T v) := by
  rw [coeff, Cell.castB_apply, coeff, Cell.castB_apply]
  exact (S.stiff s).postS_tr R _ _ p v

/-- Specialization to a point (ring section). -/
abbrev fiber (a : A) : Cell (SchFT A) := S.cell.bch (Sp.map (evalRingHom a))

variable (s)

/-- Passage to special fiber. -/
def atFiber {z : ℂ} (a : A) (ha : s a = z) (R : Type) [CommRing R] :
    S.B s z R ≃ₗ[R] (S.fiber a).HB (Sp.pt s) R r :=
  (S.cell.isCart_bc _).pullBEquiv R r (ha ▸ point_eval s a)

lemma atFiber_apply {z : ℂ} (a : A) (ha : s a = z) (R : Type) [CommRing R] (v) :
    S.atFiber s a ha R v = (S.cell.bc _).pullB R r (ha ▸ point_eval s a) v := rfl

lemma coeff_atFiber {z : ℂ} (a : A) (ha : s a = z)
    (R T : Type) [CommRing R] [CommRing T] [Algebra R T] (v) :
    (S.fiber a).castB (Sp.pt s) r R T (S.atFiber s a ha R v) =
      S.atFiber s a ha T (S.coeff s z R T v) := by
  rw [Cell.castB_apply, atFiber_apply, coeff, Cell.castB_apply, atFiber_apply]
  exact Cell.Along.postS_pullB ..

end Scene

/-- A seat on a scene. -/
@[ext] structure Seat (S : Scene n r A) (P : Shape) (s : A →+* ℂ) (z : S.plane s) where
  basis : Basis P.I ℚ (S.B s z ℚ)
  integral : IntegralBasis (S.coeff s z ℤ ℚ) basis

namespace Seat

section
variable {M N V W κ : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {f : M →ₗ[ℤ] V} {g : N →ₗ[ℤ] W} {b : Basis κ ℚ V} {c : Basis κ ℚ W}

private lemma transportBasis (h : IntegralBasis f b)
    (u : M → N) (v : V →ₗ[ℤ] W) (hv : ∀ x, g (u x) = v (f x))
    (hu : Submodule.span ℤ (Set.range u) = ⊤) (hc : ∀ i, c i = v (b i)) :
    IntegralBasis g c := h.transport u v hv hu hc

private lemma mapCoords [Finite κ] (h : IntegralBasis f b) (h' : IntegralBasis g c)
    (u : M → N) (v : V →ₗ[ℤ] W) (hv : ∀ x, g (u x) = v (f x))
    (hc : ∀ i, c i = v (b i)) (x : M) :
    h'.coords (u x) = h.coords x := h.coords_map h' u v hv hc x

end

variable {P : Shape}

section

variable {S : Scene n r A} {s : A →+* ℂ} {z w : S.plane s} (D : Seat S P s z)

abbrev coords : S.B s z ℤ →ₗ[ℤ] (P.I → ℤ) := D.integral.coords

def atBasis (a : A) (ha : s a = (z : ℂ)) :
    Basis P.I ℚ ((S.fiber a).HB (Sp.pt s) ℚ r) :=
  D.basis.map (S.atFiber s a ha ℚ)

lemma atBasis_apply (a : A) (ha : s a = (z : ℂ)) (i) :
    D.atBasis a ha i = S.atFiber s a ha ℚ (D.basis i) :=
  D.basis.map_apply ..

lemma integral_atBasis (a : A) (ha : s a = (z : ℂ)) :
    (S.fiber a).IntegralBasis (Sp.pt s) r (D.atBasis a ha) := by
  refine transportBasis D.integral _ ((S.atFiber s a ha ℚ).toLinearMap.restrictScalars ℤ)
    (S.coeff_atFiber s a ha ℤ ℚ) ?_ (D.atBasis_apply a ha)
  rw [(S.atFiber s a ha ℤ).surjective.range_eq, Submodule.span_univ]

lemma coords_atFiber (a : A) (ha : s a = (z : ℂ)) (v) :
    (D.integral_atBasis a ha).coords (S.atFiber s a ha ℤ v) = D.coords v :=
  mapCoords D.integral _ _ ((S.atFiber s a ha ℚ).toLinearMap.restrictScalars ℤ)
    (S.coeff_atFiber s a ha ℤ ℚ) (D.atBasis_apply a ha) v

variable [StiffGeometry]

def tr (p : πpath z w) : Seat S P s w where
  basis := D.basis.map (S.tr s ℚ p)
  integral := by
    refine transportBasis D.integral _ ((S.tr s ℚ p).toLinearMap.restrictScalars ℤ)
      (S.coeff_tr ℤ ℚ p) ?_ (D.basis.map_apply _)
    rw [(S.tr s ℤ p).surjective.range_eq, Submodule.span_univ]

lemma tr_basis_apply (p : πpath z w) (i) :
    (D.tr p).basis i = S.tr s ℚ p (D.basis i) :=
  D.basis.map_apply ..

lemma coords_tr (p : πpath z w) (v) :
    (D.tr p).coords (S.tr s ℤ p v) = D.coords v :=
  mapCoords D.integral _ _ ((S.tr s ℚ p).toLinearMap.restrictScalars ℤ)
    (S.coeff_tr ℤ ℚ p) (D.tr_basis_apply p) v

lemma tr_refl : D.tr (.refl _) = D :=
  Seat.ext (DFunLike.ext _ _ fun i => by rw [tr_basis_apply, Scene.tr_refl]; rfl)

lemma tr_trans {w' : S.plane s} (p : πpath z w) (q : πpath w w') :
    D.tr (p.trans q) = (D.tr p).tr q :=
  Seat.ext (DFunLike.ext _ _ fun i => by
    rw [tr_basis_apply, tr_basis_apply, tr_basis_apply, Scene.tr_trans]
    rfl)

def monQ (p : πpath z z) : GL P.I ℚ :=
  LinearEquiv.toGL D.basis D.basis (S.tr s ℚ p)

lemma monQ_val (p : πpath z z) :
    (D.monQ p).val = LinearMap.toMatrix D.basis D.basis (S.tr s ℚ p).toLinearMap := rfl

lemma tr_toMatrix (p : πpath z z) :
    D.basis.toMatrix (D.tr p).basis = (D.monQ p).val := by
  ext i j
  rw [Basis.toMatrix_apply, tr_basis_apply, monQ_val, LinearMap.toMatrix_apply]
  rfl

lemma exists_mon (p : πpath z z) :
    ∃ M : GL P.I ℤ, GeneralLinearGroup.map (algebraMap ℤ ℚ) M = D.monQ p :=
  D.integral.exists_GL D.integral _ (S.tr s ℤ p).surjective _ (S.coeff_tr ℤ ℚ p)

/-- Integral monodromy. -/
def mon (p : πpath z z) : GL P.I ℤ := (D.exists_mon p).choose

lemma map_mon (p : πpath z z) :
    GeneralLinearGroup.map (algebraMap ℤ ℚ) (D.mon p) = D.monQ p :=
  (D.exists_mon p).choose_spec

lemma mon_val (p : πpath z z) :
    (D.mon p).val.map (algebraMap ℤ ℚ) = (D.monQ p).val :=
  congrArg Units.val (D.map_mon p)

lemma coords_mon (p : πpath z z) (v) :
    D.coords (S.tr s ℤ p v) = (D.mon p).val *ᵥ D.coords v :=
  (D.integral.mulVec_coords D.integral _ (D.mon_val p) (S.coeff_tr ℤ ℚ p v)).symm

lemma eq_mon_iff (p : πpath z z) (M : GL P.I ℤ) :
    M = D.mon p ↔ GeneralLinearGroup.map (algebraMap ℤ ℚ) M = D.monQ p := by
  rw [← D.map_mon p]
  exact ⟨congrArg _, fun h => Units.ext (Matrix.ext fun i j =>
    IsFractionRing.injective ℤ ℚ (congrArg (fun m : GL P.I ℚ => m.val i j) h))⟩

lemma monQ_refl : D.monQ (.refl _) = 1 := by
  rw [monQ, Scene.tr_refl, LinearEquiv.toGL_refl]

lemma monQ_trans (p q : πpath z z) :
    D.monQ (p.trans q) = D.monQ q * D.monQ p := by
  rw [monQ, Scene.tr_trans, LinearEquiv.toGL_trans D.basis D.basis]; rfl

lemma mon_refl : D.mon (.refl _) = 1 := by
  rw [eq_comm, eq_mon_iff, map_one, monQ_refl]

lemma mon_trans (p q : πpath z z) :
    D.mon (p.trans q) = D.mon q * D.mon p := by
  rw [eq_comm, eq_mon_iff, map_mul, map_mon, map_mon, monQ_trans]

lemma mon_symm (p : πpath z z) :
    D.mon p.symm = (D.mon p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← mon_trans, Path.Homotopic.Quotient.trans_symm, mon_refl]

/-- Spanning test on a vector. -/
structure Emits (η : P.I → ℤ) : Prop where
  ne : fpart η ≠ 0
  span : Submodule.span ℚ
    (Set.range (fun p => readVec ((D.monQ p).val *ᵥ (fun i => (η i : ℚ))))) = ⊤

/-- Betti conditions. -/
structure Valid : Prop where
  good (p : πpath z z) : IsGood (D.monQ p).val P.b.val P.b.val 1 1
  emits {v} : S.FromCusp s z v → D.Emits (D.coords v)

lemma Valid.flag {D : Seat S P s z} (h : D.Valid) (p : πpath z z) :
    IsFlag (D.mon p).val := by
  apply IsFlag.of_map (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
  rw [mon_val]
  exact (h.good p).flag

end

/-! ## Gauges over a field -/

variable {k : Type} [Field k] {S : Scene n r k} {s : k →+* ℂ} {z : S.plane s}
variable (D : Seat S P s z) (a : k) (ha : s a = (z : ℂ))

/-- Universal action on cohomology. -/
abbrev universal (a : k) (ha : s a = (z : ℂ)) : GSys s P.I :=
  (S.fiber a).gsys s r (D.atBasis a ha)

/-- Shadow system; dual of T-block. -/
def univ (a : k) (ha : s a = (z : ℂ)) : GSys s P.T :=
  shadowSys (D.universal a ha)

lemma univ_P : (D.univ a ha).P = 1 := shadow_one

lemma univ_T (g : Gauge s) :
    (D.univ a ha).T g = shadow ((D.universal a ha).T g) := rfl

/-- Stability and pairing under gauges at the anchor. -/
def Stable (a : k) (ha : s a = (z : ℂ)) : Prop :=
  ∀ g : Gauge s, IsGood ((D.universal a ha).T g).val P.bC.val P.bC.val
    (g.chi ^ r) (tblock ((D.universal a ha).T g).val)

variable {D a ha}

lemma Stable.casts (h : D.Stable a ha) :
    Casts (D.universal a ha) := ⟨.gl_one, fun g => (h g).flag⟩

lemma Stable.good (h : D.Stable a ha) (g : Gauge s) :
    IsGood ((D.universal a ha).T g).val P.bC.val P.bC.val
      (g.chi ^ r) (glDual ((D.univ a ha).T g)).val := by
  rw [univ_T, (h g).flag.dual_shadow]
  exact h g

end Seat

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement
