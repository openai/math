module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Vapor
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Reader consequences

At **any** good station. To use `quotes`, give a pledge:
the acceleration comparison at this grid, gathering the box line,
velocity and direction components as stated. For dyadic norm bounds
use `Climbs` (doesn't ask even for grid comparisons).

Also documents reading by actual deformations: whenever a fast
probe in this sense is given, it's powered. So whenever fuels are
certified by actual deformations, so is the pairing fee. And pairing-
fee issuance still works using our wider methods when the qualification
isn't available literally.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open DG Calibration

structure VaporPriceAPI : Prop where
  bound {D : TriCat.{0}} {P : Price D} {χ : D → ℝ} {B : ℝ} :
    Rise P χ B → Bound P χ B
  thrift {D : TriCat.{0}} {ι : Type} {L : Lab ι}
    {P : L.Chart D} {χ : D → ℝ} {m k : ℕ} :
    P.Bench k → Climbs P m χ → Thrift P m χ

variable {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)]
variable {s : Format} {b : Base (U.ranked (fun _ => H)).cat} {x : Station b s}
variable {K : BUP U C} {d : ∀ i, Device H s (C i).triCat}
local notation "bank" => stepBank U (fun _ => H)

/-- Powering, for a given throttle and good credentials. -/
structure Throttle.Accepted (a : Throttle x K d) : Prop where
  powered {χ ψ} :
    (∀ i, Spark (d i).action (d i).price (ψ i)) →
    a.read χ ψ → Powered bank x χ
  fast {χ} : a.Fast χ → Powered bank x χ
  explicit {V χ B} :
    (∀ i, Rekindling (d i).action (d i).price (V i)) →
    0 < B → a.Gets V χ B →
    ∃ p q, a.FastPlus p ∧ a.FastPlus q ∧ χ = (100 * B) • (p - q)

variable (H U)

class VaporAPI : Prop where
  ready
    {s : Format}
    {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    {K : BUP U C} {d : ∀ i, Device H s (C i).triCat} :
    (∀ i, (d i).engine.Good) →
    K.MatchesNow (fun i => (d i).price) →
    Device.Ready d U ∧ Nonempty (K.Gather (devicePlan U d) (fun i => (d i).engine.box))

  accepted
    {s : Format} {b : Base (U.ranked (fun _ => H)).cat} {x : Station b s}
    {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    {K : BUP U C} {d : ∀ i, Device H s (C i).triCat}
    {a : Throttle x K d} :
    Current H → (∀ i, (d i).engine.Good) →
    x.Good → a.Good → a.Accepted

  quotes
    {s : Format} {b : Base (U.ranked (fun _ => H)).cat} {x : Station b s}
    {χ B} :
    x.Good → 0 < B → Pledge x χ B →
    Quotes bank x χ (100 * B)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Calibration

variable {C D : TriCat.{0}} {go : AF C.ac D.ac} {χ : D → ℝ}

theorem Rise.comap {P : Price C} {Q : Price D} {B}
    (r : Rise Q χ B) (d : P.Display Q go.untri) :
    Rise P (χ ∘ go.untri.obj) B := by
  obtain ⟨I, U, ci, E, h, K, q, a, ψ, cost, recv⟩ := r
  exact ⟨I, U, ci, E, h, K, q,
    ⟨go.seq a.acc, a.matchPrice, d.trans a.display⟩, ψ, cost, fun _ => recv _⟩

theorem Climbs.comap {ι : Type} {L : Lab ι} {P : L.Chart C} {Q : L.Chart D} {m}
    (r : Climbs Q m χ)
    (d : ∀ z ∈ L.tube, (P.price z).Display (Q.price z) go.untri) :
    Climbs P m (χ ∘ go.untri.obj) := by
  obtain ⟨S, k, B, pos, h⟩ := r
  refine ⟨S, k, B, pos, h.mono ?_⟩
  rintro n ⟨w, wS, wz, t⟩
  exact ⟨w, wS, wz, t.comap (d _ wz)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
