module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Hum.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funds
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareBase
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Width receipts and entering a larger face

Residual budget *and* ribbon. Means we can both move by
an itinerary, and use the salary for acceleration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cryos

open Emission Supply PIT DG Lab

set_option autoImplicit false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] {S : Theme I}
  {K : Ac.{0}} [Tensor K]
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

/-- Budget at the given height shape, with decay on rescaling.
Used at a salary endpoint; the input budget number should be uniform
even over the different widths. -/
structure Icicle (U : UFrame I) (x : Years K S) (j : TFun N K)
    (c : Seal.Mode) (F : Face) (m : S.Records)
    (q : (x.venue U c F m).C.Obj → ℂ)
    (n : ℕ) (y : F → ℝ) (r : ℝ) : Prop where
  charge : IsCharge (C := (x.venue U c F m).C.triCat) q
  ribbon (h : x.Hum j) : q ∈ (h.rail U c F m).ribbon
  budget (t : ℝ) : 0 < t →
    (x.venue U c F m).Funds (t • ic y) (r / t ^ n) q


variable {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
  {c : Seal.Mode} {F G : Face} {m : S.Records}
  {q : (x.venue U c G m).C.Obj → ℂ} {j : TFun N K}
  {n : ℕ} {y : F → ℝ} {z : G → ℝ} {r : ℝ}

/-- Enter a larger face, pulling the width receipts. -/
lemma Icicle.enter [DayLaw] [BookLaw] [SealLaw] [CanvasLaw] [CastLaw]
    (sub : F ⊆ G) (slot : F.slots = G.slots)
    (src : x.Grown U p s F m) (tgt : x.Grown U p s G m)
    (hy : F.cone.Pos y) (hz : G.cone.Pos z)
    (quiet : (x.venue U c G m).P.Quiet (ic (z - (F.route G).vec y)))
    (ride : (bareDepot K c).Gate U x p s F G m →
      ∀ h : x.Hum j, (h.rail U c F m).Ride (h.rail U c G m)
        ((bareDepot K c).enter U x F G m))
    (ice : Icicle U x j c G m q n z r) :
    Icicle U x j c F m (((bareDepot K c).enter U x F G m).pull q) n y r := by
  have bench := tgt.bench c
  have diff : ic (z - (F.route G).vec y) = ic z - F.route G (ic y) := by
    rw [map_sub, Route.formula, Face.route_zero, zero_add, Route.lin_ic]
  rw [diff] at quiet
  have gate : (bareDepot K c).Gate U x p s F G m :=
    ⟨sub, slot, src, tgt,
      quiet.admits (y := ic y) bench (F.safe_route G) (by simpa [mem_tube])⟩
  refine ⟨ice.charge.pull _, fun h ↦ (ride gate h).pull (ice.ribbon h), fun t ht ↦ ?_⟩
  have pass := gate.admission.points.toPassport
  have hut : t • ic y ∈ F.cone.tube := by
    rw [mem_tube, map_smul, im_ic]
    exact hy.smul ht
  have k := quiet.real_smul t
  rw [smul_sub, show t • F.route G (ic y) = F.route G (t • ic y) by
    rw [Route.formula, Route.formula _ (t • _), Face.route_zero, zero_add, zero_add]
    exact (map_smul ((F.route G).lin.restrictScalars ℝ) _ _).symm] at k
  have redeems := k.redeems bench (pass.safe.maps_closed (F.cone.tube_subset_ctube hut))
    (by rw [mem_tube, map_smul, im_ic]; exact hz.smul ht)
  simpa only [mul_one] using! (ice.budget t ht).pull_quotes
    (redeems.quotes.mp (pass.open_quotes hut))

end OAI.NumberTheory.Langlands.LatticeModifications.Cryos
