module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamLineGeometry
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkShell
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Cube
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Measuring at the origin

Data on our geometry for marking a class near the cusp.

* A `Beacon` is for a cube family over the affine line. It gives a
  shell on the origin fiber of the main term (with boundary mapping into
  the zeroth face), by some closed sets in the total space.
* On such a family over ℚ we also specify what it means to have
  an integral `Model` of this picture, dropping regularity or flatness.
  It's a model over ℤ[s] of the family over ℚ[X], with s going to pX
  for some specified prime p.
* `NcfLine.Fortified`: a beacon has such a model, and there is a
  concomitant integrality condition on the measuring polynomial.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

variable {R S : Type} [CommRing R] [CommRing S]

/-- Points over the origin. -/
def zeroFiber (Y : SFT (Sp R[X])) : Set Y.X := {x | X ∈ (Y.π x).asIdeal}

lemma closed_zeroFiber (Y : SFT (Sp R[X])) : IsClosed (zeroFiber Y) := by
  simpa [PrimeSpectrum.zeroLocus, Set.singleton_subset_iff] using!
    (PrimeSpectrum.isClosed_zeroLocus ({X} : Set R[X])).preimage Y.π.continuous

lemma preimage_zeroFiber {Y Z : SFT (Sp R[X])} (f : Y ⟶ Z) :
    (f.hom : Y.X → Z.X) ⁻¹' zeroFiber Z = zeroFiber Y := by
  ext x
  change X ∈ ((f.hom ≫ Z.π) x).asIdeal ↔ _
  rw [f.over]
  rfl

lemma mapsTo_zeroFiber {Y Z : SFT (Sp R[X])} (f : Y ⟶ Z) :
    Set.MapsTo f.hom (zeroFiber Y) (zeroFiber Z) :=
  (preimage_zeroFiber f).ge

lemma mapsTo_zeroFiber_cart {Y : SFT (Sp R[X])} {Z : SFT (Sp S[X])}
    {f : S[X] →+* R[X]} (a : SFT.Cart (Sp.map f) Y Z) (hf : X ∣ f X) :
    Set.MapsTo a.hom (zeroFiber Y) (zeroFiber Z) := by
  intro x hx
  change X ∈ ((a.hom ≫ Z.π) x).asIdeal
  rw [a.pb.w]
  exact Ideal.mem_of_dvd (Y.π x).asIdeal hf hx

variable {α : Type}

/-- Shell data at the origin of a cube family. -/
@[ext]
structure Beacon (F : Cube α ⥤ SFT (Sp R[X])) (r : ℕ) where
  face : Fin (r+2) → Set (F.obj Cube.empty).X
  closed (i) : IsClosed (face i)
  cover : ∀ x ∈ zeroFiber (F.obj Cube.empty), ∃ i, x ∈ face i
  separated : ∀ x ∈ zeroFiber (F.obj Cube.empty), ∃ i, x ∉ face i
  boundary (i : α) :
    Set.MapsTo (F.map (Cube.stop (.one i))).hom (zeroFiber (F.obj (.one i))) (face 0)

namespace Beacon
variable {F : Cube α ⥤ SFT (Sp R[X])} {r : ℕ}

def shell (b : Beacon F r) {Y : Type} [TopologicalSpace Y]
    (g : C(Y, (F.obj Cube.empty).X)) (hg : ∀ y, g y ∈ zeroFiber (F.obj Cube.empty)) :
    Shell r Y where
  face i := g ⁻¹' b.face i
  closed i := (b.closed i).preimage g.continuous
  cover y := b.cover (g y) (hg y)
  separated y := b.separated (g y) (hg y)

lemma shell_face (b : Beacon F r) {Y : Type} [TopologicalSpace Y]
    (g : C(Y, (F.obj Cube.empty).X)) (hg) (i) :
    (b.shell g hg).face i = g ⁻¹' b.face i := rfl

/-- Pull across a base-change square where the origin maps to the origin. -/
def baseChange (b : Beacon F r) {G : Cube α ⥤ SFT (Sp S[X])}
    {g : R[X] →+* S[X]} (a : SFT.CartNat (Sp.map g) G F) (hg : X ∣ g X) :
    Beacon G r where
  face i := ((a.app Cube.empty).hom : _ → _) ⁻¹' b.face i
  closed i := (b.closed i).preimage (a.app _).hom.continuous
  cover _ hx := b.cover _ (mapsTo_zeroFiber_cart _ hg hx)
  separated _ hx := b.separated _ (mapsTo_zeroFiber_cart _ hg hx)
  boundary i := by
    intro x hx
    change ((G.map (Cube.stop (.one i))).hom ≫ (a.app Cube.empty).hom) x ∈ b.face 0
    rw [a.naturality]
    exact b.boundary i (mapsTo_zeroFiber_cart (a.app _) hg hx)

lemma baseChange_face (b : Beacon F r) {G : Cube α ⥤ SFT (Sp S[X])}
    {g : R[X] →+* S[X]} (a : SFT.CartNat (Sp.map g) G F) (hg : X ∣ g X) (i) :
    (b.baseChange a hg).face i = ((a.app Cube.empty).hom : _ → _) ⁻¹' b.face i := rfl

/-- s ↦ pX. -/
def scale (p : Nat.Primes) : ℤ[X] →+* ℚ[X] :=
  eval₂RingHom (Int.castRingHom _) (C (p.val : ℚ) * X)

@[simp] lemma scale_X (p : Nat.Primes) : scale p X = C (p.val : ℚ) * X := by simp [scale]

@[simp] lemma scale_C (p : Nat.Primes) (n : ℤ) : scale p (C n) = C (n : ℚ) := by simp [scale]

lemma dvd_scale_X (p : Nat.Primes) : X ∣ scale p X := by rw [scale_X]; exact dvd_mul_left ..

/-- Integral model. -/
structure Model {F : Cube α ⥤ SFT (Sp ℚ[X])} (b : Beacon F r) (p : Nat.Primes) where
  G : Cube α ⥤ SFT (Sp ℤ[X])
  projective (a : Cube α) : IsProjective (G.obj a).π
  cart : SFT.CartNat (Sp.map (scale p)) F G
  beacon : Beacon G r
  agrees : beacon.baseChange cart (dvd_scale_X p) = b

def Shape (p : Nat.Primes) (d : ℚ[X]) : Prop :=
  ∃ Q : ℤ[X], Q.coeff 0 = 1 ∧
    d = X * (Q.map (algebraMap ℤ ℚ)).comp (C (p.val : ℚ) * X)

lemma Shape.integral {p : Nat.Primes} {d : ℚ[X]} (h : Shape p d) :
    ∃ Q : ℤ[X], Q.coeff 0 = 1 ∧ d = X * Q.map (algebraMap ℤ ℚ) := by
  obtain ⟨Q, hQ, rfl⟩ := h
  refine ⟨Q.comp (C (p.val : ℤ) * X), ?_, by simp [Polynomial.map_comp]⟩
  simpa [coeff_zero_eq_eval_zero, Polynomial.eval_comp] using hQ

end Beacon

namespace NcfLine

variable {ι : Type} [Fintype ι]

abbrev Beacon (L : NcfLine (Cube α) ι R) (r : ℕ) :=
  M.Beacon (SFT.baseChangeDiag L.F L.aff.inc) r

/-- The line is ready to be marked, including for the prime p. -/
def Fortified (L : NcfLine (Cube α) ι ℚ) (p : Nat.Primes) {r : ℕ} (b : L.Beacon r) : Prop :=
  M.Beacon.Shape p L.d ∧ Nonempty (b.Model p)

end NcfLine
end OAI.NumberTheory.Transcendence.MumfordTate.M
