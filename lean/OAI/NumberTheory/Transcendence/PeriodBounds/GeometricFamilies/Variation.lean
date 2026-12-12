module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Panels
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.PolarizedVariations

/-!
# Geometric variation packet

Towards *Arithmetic estimates* §8.
`GriffithsVariation`: properties of geometric realizations (marked, as in `Face`).
Includes holomorphy and Griffiths transversality of the Hodge flag
(not needing a de Rham frame as input) and algebraic filtered
connection compatibility in frames (`Sound`). Also variation
along disks, over ℂ.

Cf. CohomologyFiberLaws plans for further properties.
Uses/adapts this project throughout.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open AlgebraicGeometry MarkedSystems Module Groups
open scoped unitInterval

class GriffithsVariation : Prop where
  sound {p : ℕ} [Fact p.Prime]
    {H : Hall} {X : Cell (SchFT H.A)} {i : ℤ} (hX : Compatible X)
    {n : Type} [DecidableEq n] [Fintype n]
    {m : Marking H n X i} {d : Basis n H.A (X.HN i)}
    {P : Panel p H n} : m.DefinesPeriodFrame d P → P.Sound

  horizontal {p : ℕ} [Fact p.Prime]
    {H : Hall} {X : Cell (SchFT H.A)} {i : ℤ} (hX : Compatible X)
    {n : Type} [DecidableEq n] [Fintype n]
    {m : Marking H n X i}
    {R : HodgeSystem p H n} : m.DefinesRail R → R.Horizontal

  disks {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    {X : Cell (SchFT A)} {i : ℤ} (hX : Compatible X)
    {n : Type} [DecidableEq n] [Fintype n]
    {U : Set ℂ} (o : IsOpen U)
    (f : C(U, (Sp A).pt ℂ))
    (g : ℂ → A →+* ℂ) (hg : ∀ t : U, Sp.pt (g t) = f t)
    (base : ∀ t ∈ U, (g t).comp (algebraMap ℂ A) = .id _)
    (hol : ∀ a, AnalyticOnNhd ℂ (fun t => g t a) U)
    (b : ∀ t, Basis n ℚ (X.HB (f t) ℚ i))
    (flat : ∀ (a : C(I, U)) (j : n),
      ∃ z, ∀ t, X.evB ℚ i (f.comp a) t rfl z = b (a t) j)
    (M : ℂ → MHS n) (hM : ∀ t : U, FitsMHS _ (b t) (M t))
    {x : ℂ} (hx : x ∈ U) :
    OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal (fun y => (M y).F) x

variable {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]

lemma GriffithsVariation.geo_sound [GriffithsVariation] (P : Panel p H n) (h : P.Geo) : P.Sound := by
  obtain ⟨_, _, _, _, hX, hm⟩ := h
  exact GriffithsVariation.sound hX.compatible hm

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
