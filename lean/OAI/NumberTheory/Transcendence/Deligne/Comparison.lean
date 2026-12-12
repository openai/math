module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Weight
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Hodge
public import OAI.NumberTheory.Transcendence.Geo.Log.LogHol
public import OAI.NumberTheory.Transcendence.Lefschetz.CoeffB
public import OAI.NumberTheory.Transcendence.Groups.Hodge.OpposedDefs

/-!
# Deligne identification statement

All formulas are on
actual singular Betti cohomology of the cell (including the case
of a pair), with the period map from de Rham to Betti.

Our construction is intrinsic (using valuation descent), but the
results are computed by the usual recipe via smooth resolutions,
independently of choices. Here we state a general such theorem
(any cell in good pairs giving cohomological descent, e.g. from a
simplicial resolution).
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.Deligne

open Geo Cell

attribute [local implicit_reducible] SnPair.openF

variable {K : Type} [Field K]
variable (X : Cell (SchFT K)) (s : K →+* ℂ) (n : ℤ)

/-- Mixed Hodge structure. -/
structure MixedHodge : Prop where
  finite : Module.Finite ℚ (X.HB (Sp.pt s) ℚ n)
  complexification :
    IsBC (algebraMap ℚ ℂ) (X.coeffB (Sp.pt s) n (algebraMap ℚ ℂ))
  rational (w : ℤ) :
    (X.W s ℚ n w).spanMap (X.coeffB (Sp.pt s) n (algebraMap ℚ ℂ)) = X.W s ℂ n w
  opposed : Groups.IsOpposed (X.W s ℂ n) (X.F s n)
    (fun p => (X.F s n p).comap (X.coeffB (Sp.pt s) n (starRingEnd ℂ)))

/-- Identification for cells of smooth schemes. Thus the period map
comes from mapping algebraic to holomorphic forms to compute complex
cohomology (Poincaré lemma). -/
structure UsualDeRham : Prop where
  algebraic : Bijective (X.fromN n)
  poincare : Bijective ((X.cohNat (toHol s)).H n)
  periods (x : (X.coh (N K)).H n) (y : X.HB (Sp.pt s) ℂ n) :
    X.period s n (X.fromN n x) = y ↔
      (X.cohNat (NtoHol s)).H n x =
        (X.cohNat (toHol s)).H n (X.betSh (SFT.anFunctor (Sp.pt s)) ℂ n y)

variable (A : Cell (SNC K))
local notation "U" => SnPair.openF (Sp K)

/-- Candidate analytic Hodge filtration for the cell A: singular Betti class,
transported via constants into holomorphic de Rham on the interiors,
is represented on the compactification by the stupid-≥p logarithmic complex. -/
def UsualF (p : ℤ) (y : A.snCell.HB (Sp.pt s) ℂ n) : Prop :=
  ∃ z : (A.coh (LogHolF s p)).H n,
    (A.cohAlong U (LogHolOpen s)).H n ((A.cohNat (LogHolinc s p)).H n z) =
      (A.snCell.cohNat (toHol s)).H n
        (A.snCell.betSh (SFT.anFunctor (Sp.pt s)) ℂ n y)

/-- Candidate rational weight filtration for the cell A: transport the
singular class via constant sheaves on the interiors to the compactifications;
require a representative satisfying the convolution bound with respect to
truncation of Rj_*. Over a vertex of degree d the bound is τ ≤ w-n+d. -/
def UsualW (w : ℤ) (y : A.snCell.HB (Sp.pt s) ℚ n) : Prop :=
  let j := (anSites s).preMap (snOpen _)
  let B := ((anSites s).pre U).constants ℚ
  let R := j.Rpush B
  let C := A.coh R.Rsections
  let η := (A.cohMapIso U (anGod s ℚ)).hom.H n
    (A.snCell.betSh (SFT.anFunctor (Sp.pt s)) ℚ n y)
  ∃ t : C.E n,
    C.Cycle t ∧ C.cl t = (A.cohNat (j.leray B)).H n η ∧
    ∀ i q, t.val i q ∈ Set.range
      ((((R.obj (A.X i)).truncLE (w-n+A.deg i)).ι.rg).f q)

/-- Logarithmic calculations (algebraic and analytic) compute de Rham. -/
structure UsualLog : Prop where
  algebraic : Bijective ((A.cohAlong U (LogOpen K)).H n)
  analytic : Bijective ((A.cohAlong U (LogHolOpen s)).H n)

/-- Resolution hypothesis in a given degree (rational cohomological descent).
No condition on the shape. -/
def Resolves (f : A.snCell ⟶ X) : Prop :=
  Bijective (pullB (Sp.pt s) ℚ n f)

/-- Comparison by resolution. So de Rham, including the comparison map,
can be computed via f using `UsualDeRham` and `UsualLog` for A.
Both the algebraic and analytic logarithmic complexes give the
corresponding Hodge filtration. -/
structure ComputedBy (f : A.snCell ⟶ X) : Prop where
  deRham : Bijective (pullD n f)
  complex : Bijective (pullB (Sp.pt s) ℂ n f)
  filtration (p : ℤ) (x : X.HD n) :
    x ∈ X.FD n p ↔ ∃ z : (A.coh (LogF K p)).H n,
      pullD n f x = A.snCell.fromN n
        ((A.cohAlong U (LogOpen K)).H n ((A.cohNat (Loginc K p)).H n z))
  hodge (p : ℤ) (y : X.HB (Sp.pt s) ℂ n) :
    y ∈ X.F s n p ↔ UsualF s n A p (pullB (Sp.pt s) ℂ n f y)
  weight (w : ℤ) (y : X.HB (Sp.pt s) ℚ n) :
    y ∈ X.W s ℚ n w ↔ UsualW s n A w (pullB (Sp.pt s) ℚ n f y)

/-- Deligne identification theorem over K at a complex embedding s. -/
structure ActualTheory (s : K →+* ℂ) : Prop where
  betti (X : Cell (SchFT K)) (R : Type) [AddCommGroup R] (n : ℤ) :
    X.Zigs (SFT.anFunctor (Sp.pt s)) R n
  leray (A : Cell (SNC K)) :
    (A.cohNat (((anSites s).preMap (snOpen _)).leray
      (((anSites s).pre U).constants ℚ))).Qiso
  comparison (X : Cell (SchFT K)) (n : ℤ) : IsBC s (X.period s n)
  natural {X Y : Cell (SchFT K)} (f : X ⟶ Y) (n : ℤ) (x) :
    X.period s n (pullD n f x) = pullB (Sp.pt s) ℂ n f (Y.period s n x)
  filtered (X : Cell (SchFT K)) (n p : ℤ) :
    (X.FD n p).spanMap (X.period s n) = X.F s n p
  mixed (X : Cell (SchFT K)) (n : ℤ) : MixedHodge X s n
  smooth (X : Cell (SchFT K)) (n : ℤ) :
    (∀ i, Smooth (X.X i).π) → UsualDeRham X s n
  basis (A : Cell (SNC K)) (n : ℤ) : UsualLog s n A
  resolution (X : Cell (SchFT K)) (n : ℤ) :
    ∃ (A : Cell (SNC K)) (f : A.snCell ⟶ X), Resolves X s n A f
  computes (X : Cell (SchFT K)) (n : ℤ) (A : Cell (SNC K)) (f : A.snCell ⟶ X) :
    Resolves X s n A f → ComputedBy X s n A f

def Actual : Prop :=
  ∀ (K : Type) [Field K] (s : K →+* ℂ), ActualTheory s

end OAI.NumberTheory.Transcendence.Deligne
