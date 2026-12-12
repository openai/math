module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import OAI.NumberTheory.Transcendence.PeriodBounds.EtalePackets.AffineChart
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PrescribedLifts
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-!
# Packets on varieties

Backing for `ReturnBounds.Packets` (both manuscripts), to apply directly
to arbitrary T as in the text.

Part of EtalePackets (sheet backing; *Arithmetic estimates* §§2,4; *p-adic Schanuel* §6). This adapts earlier OpenAI proofs using Lean and Mathlib.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.EtalePackets

open AlgebraicGeometry CategoryTheory

namespace Nest

variable {σ E F : Type} [Fintype σ]
  [Field E] [NumberField E] [Field F]
  (N : Nest σ E) {T : Scheme.{0}} (f : T ⟶ N.Y)
  (D : Set (σ → F)) (H r : ℝ) (e : ℕ)

/-- Packet conclusion, simultaneously on all embeddings
and even for **all** sets covering the disk at that embedding.
In particular:
* images of sections, no matter their analyticity (and e.g.
  with F the p-adic complex field and analytic sections
  just restricted to F-points);
* sheets in the complex case, by `ComplexSheets`.

You can stay inside any prescribed dense open in T.
Additionally, can avoid the zero locus in the affine base of a
nonzero polynomial and all its conjugates. We let the polynomial
be given over *any* algebraically closed field P (so in particular
can use Qbar). Avoidance explicitly for the point and all its
conjugates. Thus packets work on sheets *restricted* to this dense
open (because all conjugates already land over the open).
-/
def DenseSmallLifts : Prop :=
  0 < e ∧
  ∀ U : T.Opens, Dense (U : Set T) →
    ∀ (P : Type) [Field P] [CharZero P] [IsAlgClosed P]
      (p : MvPolynomial σ P), p ≠ 0 →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L)
      (_ : Algebra E L) (t : T.pt L) (a : σ → L),
      IsClosedImmersion t.hom ∧ t.support ∈ U ∧
      (f ≫ N.proj).pt t = Sp.pt (algebraMap E L) ∧
      f.pt t = N.mkPt (algebraMap E L) a ∧
      (∀ τ : L →+* F, ∀ ψ : P →+* F, MvPolynomial.eval₂ ψ (τ ∘ a) p ≠ 0) ∧
      (∀ τ : L →+* F, f.pt (t.map τ) =
        N.mkPt (τ.comp (algebraMap E L)) (τ ∘ a)) ∧
      1 + Arith.affineHeight a ≤ H ∧
      ∀ (φ : E →+* F) (S : Set (T.pt F)), N.Covers f φ D S →
        r / (e : ℝ) ≤
          (({τ : L →+* F | τ.comp (algebraMap E L) = φ ∧ t.map τ ∈ S}).ncard : ℝ) /
            Module.finrank E L

end Nest

def EtalePacketTransfer : Prop :=
  ∀ (σ F : Type) [Fintype σ] [Field F] [CharZero F] [IsAlgClosed F]
    (D : Set (σ → F)) (H r : ℝ),
    ReturnBounds.Packets D H r →
    ∀ (E : Type) [Field E] [NumberField E] (N : Nest σ E)
      [ConnectedSpace N.Y] [Smooth N.proj] [QuasiCompact N.proj]
      (T : Scheme.{0}),
      -- remark on prescribed lifts
      (∀ [AlgebraicGeometry.IsIntegral T] (f : T ⟶ N.Y)
        [LocallyOfFiniteType (f ≫ N.proj)] [QuasiCompact (f ≫ N.proj)]
        [IsDominant f],
        0 < f.residueDegree (genericPoint T) →
        N.DenseSmallLifts f D H r (f.residueDegree (genericPoint T))) ∧
      -- finite étale case
      (∀ [ConnectedSpace T] (V : Scheme.{0}) (j : V ⟶ N.Y) [IsOpenImmersion j]
        (f : T ⟶ V) [IsFinite f] [Etale f] (e : ℕ), (∀ v, f.finrank v = e) →
        N.DenseSmallLifts (f ≫ j) D H r e)

/-- On a smooth integral affine: positive sheetDegree ⇒ dominant
generically finite with this degree. -/
def PlaneSpan : Prop :=
  ∀ (σ E : Type) [Fintype σ] [Field E] (N : Nest σ E)
    [AlgebraicGeometry.IsIntegral N.Y]
    (R : Type) [CommRing R] [IsDomain R] [Algebra E R]
    [Algebra.Smooth E R] (coord : σ → R),
    0 < ReturnBounds.sheetDegree E coord →
    let f := Sp.map (MvPolynomial.aeval (R := E) coord).toRingHom ≫ N.inc
    AlgebraicGeometry.IsIntegral (Sp R) ∧ Smooth (f ≫ N.proj) ∧ IsDominant f ∧
      f.residueDegree (genericPoint (Sp R)) = ReturnBounds.sheetDegree E coord ∧
      f ≫ N.proj = Sp.map (algebraMap E R) ∧
      ∀ (F : Type) [Field F] [Algebra E F] (φ : R →ₐ[E] F),
        f.pt (Sp.pt φ.toRingHom) = N.mkPt (algebraMap E F) (φ ∘ coord)

end OAI.NumberTheory.Transcendence.PeriodBounds.EtalePackets
