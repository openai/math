module

public import OAI.NumberTheory.Langlands.LatticeModifications.Traj.Bracket
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.DetectorAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Negative

/-!
# Antagonistic probe in a detector row

Paper 4 `rates:negative`. The detector theorem expressed in polarization units;
we may choose any positive probe duration. Lower bound holds through
the whole short horizon, upper bound at the target at arbitrarily short times.

Proof in Antiphon.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Traj Compression EN ArithmeticIntersections.Meters Filter
open scoped Topology

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  {H : Geo finiteKit} {M : Lab finiteKit}

/-- A short frame: sane trajectory, one pair of rungs known to contain it,
and duration of validity. -/
structure Entry (p : Nat.Primes) (ι : Type) [Fintype ι] [DecidableEq ι] where
  T : Traj p ι
  E : Env p ι
  D : ℝ

namespace Entry

structure Ready (u : Entry p ι) (K A : ℝ) : Prop where
  sane : u.T.Sane
  thick : u.E.Thick K
  vol : u.E.dest.J0.vol ≤ A * u.E.dest.J.vol
  pos : 0 < u.D
  bounds : u.E.Bounds u.T u.D

abbrev play (u : Entry p ι) (P : PhysicalModel p H) (z : Msg ι Unit M) (t : ℝ) :
    State H M :=
  played P z u.T.Λ u.T.M t

abbrev Sep (u v : Entry p ι) (K A σ : ℝ) : Prop :=
  Separated u.E.dest.J0 v.E.dest.J A (100*K) σ

end Entry

structure Replies (P : PhysicalModel p H) (w : ℝ) (z : Msg ι Unit M)
    (K A σ γ ε C : ℝ) (u : Entry p ι) (h : ℝ) (f : Thorn H M) (b : ℝ) : Prop where
  bias : |b + z.disp H w| ≤ C
  energy : f.energy 0 ≤ h^2 * w * (z.disp H w + C)
  target : ∀ᶠ t in 𝓝[>] (0 : ℝ), f.pulse 0 (u.play P z t) ≤ t*h*w*b
  lower (v : Entry p ι) (hv : v.Ready K A) (t : ℝ) (ht : t ∈ Set.Ioc 0 v.D) :
    t*h*w*(b-ε) ≤ f.pulse 0 (v.play P z t)
  gap (v : Entry p ι) (hv : v.Ready K A) (hs : u.Sep v K A σ)
    (t : ℝ) (ht : t ∈ Set.Ioc 0 v.D) :
    t*h*w*(b+γ) ≤ f.pulse 0 (v.play P z t)

def Antiphon (d : ℕ) (A γ ε C : ℝ) (m : Micro) : Prop :=
  ∀ {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι],
  Nat.card ι ≤ d →
  ∀ {H : Geo finiteKit} {P : PhysicalModel p H} {w : ℝ},
  Player P w →
  ∀ {M : Lab finiteKit} {z : Msg ι Unit M} {K σ : ℝ},
  RipeAt m K z → z.smooth = none → (z.σ = fun _ => σ) →
  ∀ (u : Entry p ι), u.Ready K A →
  ∀ h : ℝ, 0 < h →
  ∃ f b, Replies P w z K A σ γ ε C u h f b

class AntiphonAPI : Prop where
  exists_reply (d : ℕ) (A : ℝ) (ha : 1 ≤ A) :
    ∃ γ > (0:ℝ), ∀ ε > (0:ℝ), ∃ C > (0:ℝ),
      ∀ᶠ m in comap Micro.M atTop, Antiphon d A γ ε C m

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
