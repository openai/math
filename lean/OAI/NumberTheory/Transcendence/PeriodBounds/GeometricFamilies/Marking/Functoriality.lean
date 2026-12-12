module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.BettiCoordinates
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Expresses

/-!
# Availability and functoriality of markings

Comparison in families in *Arithmetic estimates* §8.

Comparison systems carry actual integral lattices and indexing by all
marked points; étale transport through to p-adic matrices and integral
lattices. Even for conjugate embeddings one can use a common fiber and its
geometric étale cohomology to compute these matrices.

Uses/adapts earlier work throughout, particularly OAI.NumberTheory.Transcendence.PeriodSystems markings
and Decks and Et Fare formulas.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Matrix Module
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open MarkedSystems OAI.NumberTheory.Transcendence.IteratedPeriods

section
variable {H J : Hall} {X : Cell (SchFT H.A)} {Y : Cell (SchFT J.A)} {n : Type} {i : ℤ}

/-- Coordinates exhibit the cohomology lattice at every marked point. -/
def Marking.Lattice (m : Marking H n X i) : Prop :=
  ∀ s, X.IntegralBasis _ i (m.b s)

/-- The second marking is pulled back from the first. -/
def Marking.PullsTo (m : Marking H n X i) (l : Marking J n Y i)
    (f : Pass J H) (u : Cell.Along Y X (Sp.map f.ψ)) : Prop :=
  ∀ (s : J.Mark) (j : n),
    u.pullB ℚ i (f.seatOfEq (f.loc_lift s).symm) (m.b (f.lift s) j) = l.b s j
end

/-- Universal cover Betti markings and their arithmetic representations. -/
class BettiMarkingLaws : Prop where
  solid {A : Type} [CommRing A] {X : Cell (SchFT A)} (hX : Compatible X) : Etale.BettiStiff X
  sound (H : Hall) {X : Cell (SchFT H.A)} (hX : Etale.BettiStiff X) : Etale.CompatibleCohomology X

  marking {H : Hall} {n : Type} {X : Cell (SchFT H.A)} {i : ℤ}
      (hX : Etale.BettiStiff X) (s : H.Mark) (b : Basis n ℚ (X.HB (H.seat (H.loc s)) ℚ i)) :
    ∃! m : Marking H n X i, m.b s = b

  move {H : Hall} {n : Type} {X : Cell (SchFT H.A)} {i : ℤ}
      (hX : Etale.BettiStiff X) (m : Marking H n X i) {s t : H.Mark}
      (q : Path.Homotopic.Quotient s t) (j : n) :
    hX.tr ℚ i (q.map (H.seat.comp H.loc)) (m.b s j) = m.b t j

  pull {H J : Hall} {n : Type} {X : Cell (SchFT H.A)} {Y : Cell (SchFT J.A)} {i : ℤ}
      (m : Marking H n X i) (f : Pass J H) (u : Cell.Along Y X (Sp.map f.ψ)) (hu : u.IsCart) :
    ∃ l : Marking J n Y i, m.PullsTo l f u

  lattice (H : Hall) {X : Cell (SchFT H.A)} (hX : Etale.BettiStiff X) (i : ℤ) :
    ∃ (d : ℕ) (m : Marking H (Fin d) X i), m.Lattice
  lattice_same {H : Hall} {n : Type} {X : Cell (SchFT H.A)} {i : ℤ}
      (hX : Etale.BettiStiff X) (m : Marking H n X i) :
    ∃ l : Marking H n X i, l.Lattice
  integral_basis {H : Hall} {n : Type} {X : Cell (SchFT H.A)} {i : ℤ}
      (hX : Etale.BettiStiff X) (m : Marking H n X i) (s : H.Mark) :
    X.IntegralBasis _ i (m.b s) → m.Lattice

  rod (p : ℕ) [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
      {X : Cell (SchFT H.A)} {i : ℤ}
      (hX : Etale.BettiStiff X) (m : Marking H n X i) :
    ∃! R : ArithmeticSystem p H n, m.DefinesArithmeticTransport R
  integral {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
      {X : Cell (SchFT H.A)} {i : ℤ} {m : Marking H n X i}
      {R : ArithmeticSystem p H n} (h : m.DefinesArithmeticTransport R) (hl : m.Lattice) :
    R.Integral ∧ R.BettiIntegral

  basis (p : ℕ) [Fact p.Prime] {H : Hall} {n : Type}
      {X : Cell (SchFT H.A)} {i : ℤ} (m : Marking H n X i)
      (s : H.Mark) (l : X.Leg (H.port (H.loc s))) :
    ∃ b : Basis n ℚ_[p] (l.cell.ET p i), ⇑b = m.et p s l ∧
      (m.Lattice → IntegralBasis (l.cell.etTower p i).toRat b)

  conj {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
      {X : Cell (SchFT H.A)} {i : ℤ} {m : Marking H n X i}
      {R : ArithmeticSystem p H n} (h : m.DefinesArithmeticTransport R)
      {K : Type} [Field K] [IsAlgClosed K] {f : H.A →+* K} {Y : Cell (SchFT K)}
      {u : Cell.Along Y X (Sp.map f)} (hu : u.IsCart)
      (s t : H.Mark) (σ : ℂ →+* ℂ) (c : ∀ a, σ (H.loc s a) = H.loc t a)
      {x y : K →+* ℂ} (hx : (Sp.map f).pt (Sp.pt x) = H.seat (H.loc s))
      (hy : (Sp.map f).pt (Sp.pt y) = H.seat (H.loc t)) (xy : ∀ a, σ (x a) = y a) :
    Expresses (R.tr s t (H.via σ c)).val
      (u.etLift p i hx ∘ m.b s) (u.etLift p i hy ∘ m.b t)

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
