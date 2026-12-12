module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Support
public import OAI.NumberTheory.Transcendence.Geo.PD.Probe

/-! # Test patches mapping to the probe (product of projective lines) -/

@[expose] public section
noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.SFT

variable {k : Type} [Field k]

abbrev probeSupport (S : Scheme.{0}) (a : ℕ) :=
  (probeZero S a).hom.ker.support

/-- Probe test. A patch as before, with in addition a map to the product
of projective lines, such that the origin pulls back to the supported locus
(with its reduced structure). -/
structure ProbeTest (X : SchFT k) (a : ℕ) (Z : Closeds X.X)
    extends X.CycleTest a Z where
  v : U ⟶ probe (Sp k) a
  cart : IsPullback (U.redImm toCycleTest.W) (toBase _) v (probeZero _ a)
  vle : v.preclosed (probeSupport _ a) ≤ toCycleTest.W

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry

/-- Betti cohomology with support in codimension ≥ a vanishes in degrees <2a,
and injects into the product over probe test patches in degree 2a. -/
class ProbeDetect : Prop where
  below {k : Type} [Field k] {X : SchFT k} [Smooth X.π]
      {a : ℕ} {Z : Closeds X.X} (hz : X.CodimGE a Z)
      (τ : k →+* ℂ) (R : Type) [CommRing R] {i : ℤ} (hi : i < 2*a) :
      Subsingleton (X.suppH (Sp.pt τ) R Z i)
  ext {k : Type} [Field k] {X : SchFT k} [Smooth X.π]
      {a : ℕ} {Z : Closeds X.X} (hz : X.CodimGE a Z)
      {τ : k →+* ℂ} {R : Type} [CommRing R]
      {x y : X.suppH (Sp.pt τ) R Z (2*a)}
      (h : ∀ t : X.ProbeTest a Z, t.u.pullSupp le_rfl x = t.u.pullSupp le_rfl y) :
      x = y
  covers {k : Type} [Field k] [CharZero k] {X : SchFT k} [Smooth X.π]
      {a : ℕ} {Z : Closeds X.X} (hz : X.CodimGE a Z)
      {x : X.X} (hx : x ∈ Z) (ha : Order.coheight x = a) :
      ∃ t : X.ProbeTest a Z, t.x = x

end OAI.NumberTheory.Transcendence
