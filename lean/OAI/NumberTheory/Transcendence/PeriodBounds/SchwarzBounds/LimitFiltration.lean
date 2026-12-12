module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskLimits
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.PolarizationTwist

/-!
# The limiting filtration at the shore

Local nilpotent-orbit assertions for *Arithmetic estimates* 17798–17810, 20784 etc.
(cf. the manuscript's credits to Schmid, Deligne etc.; we use
results/methods of the earlier Lean project).

A `IsPolarizedPeriodDisk` is a polarized integral variation in coordinates,
on a punctured disk covered by a half-plane. (Weaker hypotheses on
the pairing; see Atlas.) For unipotent monodromy, an MHS in the
tangential marking satisfies `Limit` if its weights are given by
monodromy and its filtration is obtained by extending the untwisted
Hodge filtration holomorphically (`HasLimitHodgeFiltration`, on unpowered disk).
In particular this pins exactly which local MHS to use. Convention:
`T` carries the flag from z to z+1.

`Tide`: existence and uniqueness, with properties of the monodromy
log and joint holomorphic extension in families.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open Filter Matrix OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy OAI.NumberTheory.Transcendence.MumfordTate.Spec Topology
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS (Horizontal)
open scoped Matrix.Norms.Operator

variable {n : Type} [DecidableEq n] [Fintype n]

/-- The limiting mixed Hodge structure, specified by weights
centered at w and holomorphic extension after untwisting. -/
structure Limit (w : ℤ) (T : Mat n) (f : ℂ → Filtration n) (M : Groups.MHS n) : Prop where
  unip : IsNilpotent (T - 1)
  weight (j) : M.W j = mw (logarithm T) (j - w)
  extend : HasLimitHodgeFiltration (logarithm T) (fun _ => ⊤) f 1 M.F

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A family as a germ in parameters. -/
def Surf (B : Pairing n) (w : ℤ) (T : Mat n) (r : ℝ)
    (f : X → ℂ → Filtration n) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, IsPolarizedPeriodDisk B w T r (f y) ∧
    ∀ z : ℂ, r < z.im → Horizontal (fun a : X × ℂ => f a.1 a.2) (y,z)

/-- Joint extension at the shore. Expressed in a holomorphic gauge
starting at the identity. The second formula holds on a product. -/
def Beach (T : Mat n) (f : X → ℂ → Filtration n) (x : X) (M : X → Groups.MHS n) :
    Prop :=
  Horizontal (fun y => (M y).F) x ∧
  ∃ g : X × ℂ → Mat n, AnalyticAt ℂ g (x,0) ∧ g (x,0) = 1 ∧
    (∀ᶠ y in 𝓝 x, (M y).F = push (g (y,0)) (M x).F) ∧
    (∀ᶠ a in 𝓝 x ×ˢ comap Complex.im atTop,
      f a.1 a.2 =
        push (NormedSpace.exp (a.2 • logarithm T) * g (a.1, qCover 1 a.2)) (M x).F)

/-- Properties of M = log T on the limit: nilpotent rational
matrix of type (-1,-1), relation to T. -/
structure Low (T : Mat n) (M : Groups.MHS n) : Prop where
  nil : IsNilpotent (logarithm T)
  rat : Groups.IsRationalPoint ℚ (logarithm T)
  exp : NormedSpace.exp (logarithm T) = T
  lowers : Lowers (logarithm T) M.F
  weight (j) : (M.W j).map (logarithm T).mulVecLin ≤ M.W (j - 2)

class Tide : Prop where
  quasi {n : Type} [DecidableEq n] [Fintype n] {B : Pairing n} {w T r f} :
    IsPolarizedPeriodDisk B w T r f → IsQuasiUnipotent T
  exists_limit {n : Type} [DecidableEq n] [Fintype n] {B : Pairing n} {w T r f} :
    IsPolarizedPeriodDisk B w T r f → IsNilpotent (T - 1) → ∃ M, Limit w T f M
  unique {n : Type} [DecidableEq n] [Fintype n] {w : ℤ} {T : Mat n} {f M M'} :
    Limit w T f M → Limit w T f M' → M = M'
  low {n : Type} [DecidableEq n] [Fintype n] {B : Pairing n} {w T r f M} :
    IsPolarizedPeriodDisk B w T r f → Limit w T f M → Low T M
  beach {n : Type} [DecidableEq n] [Fintype n] {B : Pairing n}
      {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
      {x : X} {w T r f} {M : X → Groups.MHS n} :
    Surf B w T r f x → (∀ᶠ y in 𝓝 x, Limit w T (f y) (M y)) → Beach T f x M

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
