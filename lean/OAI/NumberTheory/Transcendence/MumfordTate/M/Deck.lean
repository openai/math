module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Skeleton
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PPeriod

/-!
# Realization rules for measurement

We will use only rules for ℚ and qbar, with their frame-compatibility
(fixed comparison tables).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Matrix Groups Deep Arith.Local Betti

local notation "s₀" => algebraMap ℚ ℂ
local notation "s'" => algebraMap qbar ℂ

structure Deck (pp : PP) (geo : GeoPred) (t : Sys ⊥ Unit) where
  rat : FrameRule ⊥ (RI ⊥)
  alg : FrameRule qbar (RI qbar)
  natural : rat.Natural
  natural' : alg.Natural
  geometric : geo ⊥ = rat.Geometric
  tate : RSys.Reads (rat.reader s₀) (GSys.tate s₀) t
  tate' : RSys.Reads (alg.reader s') (GSys.tate s') (t.base bot_le)
  base {X : Cell (AlgebraicGeometry.SchFT ℚ)} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
    (r : X.Frames s₀ i n) :
    alg.obj r = (rat.obj r).base bot_le
  et {X : Cell (AlgebraicGeometry.SchFT ℚ)} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
    (r : X.Frames s₀ i n) (ℓ : Nat.Primes) (σ : GK ⊥) :
    (rat.obj r).rho ℓ σ = GeneralLinearGroup.map (stdEmb ℓ) (X.etTrans ℓ σ.val r.b r.b)
  pad {X : Cell (AlgebraicGeometry.SchFT qbar)} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
    (r : X.Frames s' i n) (q : Nat.Primes) (ι) :
    (alg.obj r).pp q ι = r.pPeriodC pp q ι

/-- Measurement for any such rules. -/
def SkeletonReady : Prop :=
  ∀ [StiffGeometry] {pp : PP} [pp.Basic] {geo : GeoPred} {t : Sys ⊥ Unit},
    Deck pp geo t → Skeleton pp geo t

end OAI.NumberTheory.Transcendence.MumfordTate.M
