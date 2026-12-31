module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Cafe
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainVolume

/-!
# Calibrated tours

The regularity-law proof (`Hotel.cafe`) for trajectories transported
to heats in an actual plate contains enough information to predict the
volume profile, rather than just assert its existence and positivity.
This file introduces that credential.

Volume at a subface is the product of the canvas volumes at the limiting
palette, pulled back with a factor from the pixel rate exchange (per slot).
For convenience we state this as an exact calibration law for any continuous
presentation of this prediction on the subface; no uniqueness off the
subface is intended.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander

open Supply Vacuum Filter Costume Emission
open scoped Ac Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}
  {I J : Type} {U : UFrame I} {V : UFrame J}

/-- A continuous presentation of the volume profile on the subface. -/
structure ForecastVolume (t : Terrain l y) (f g : Face) (u : ℝ) (vol : (Col → ℝ) → ℝ) : Prop where
  continuous : Continuous vol
  predicts {z} : g.supports z → vol z =
    ∏ j ∈ g.slots, t.volume f j (restrict z j) / u

/-- Exact thermal ration over all tours into the plate. -/
structure Plate.Register (P : Plate l E s) (q : Fuel) : Prop where
  full {I J : Type} {U : UFrame I} {V : UFrame J}
      {T : Theme I} {x : Yearly E T} {v : ∀ i, (x i).View}
      {d : Deck U} {A : T.Patch} {m : T.Records} {f g : Face}
      {r : I → Schedule S.clock} {u}
      {y} {t : J → Terrain l y} {t'} {e : J → ℝ}
      {b : U.Branch V} {k : T.Cable (s.theme J)} {vol} :
    (∀ i, (x i).Ready) → d.Under f → A.OK d m → A.Fueled U q r →
    Entertains x v b (P.actors J) (P.views e) k → k.Passage b d A (P.film.patch t) →
    (∀ᶠ j in V.f, 1 ≤ e j) →
    Schedule.Briefing r b (fun j => (t j).sched) f u →
    (∀ᶠ j in V.f, Terrain.Fits f (t j)) →
    Terrain.Fits f t' → Terrain.Climate V f t t' → Terrain.Season.After f b t d.epoch →
    g.Nonempty → d.Covers g → ForecastVolume t' f g u vol →
    Positive U m.kit g m.scale ((x.years v).machine m).book
      (fun i => ((x.years v).lamp m i).cost) vol ∧
      ∀ z, g.White z → 0 < vol (fun i => z i)

end OAI.NumberTheory.Langlands.LatticeModifications.Lander
