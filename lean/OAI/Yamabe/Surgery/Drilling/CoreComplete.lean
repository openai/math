module
public import OAI.Yamabe.PairedFillings.Compatibility
public import OAI.Yamabe.Localization.CapReplacementDef
import OAI.Yamabe.Localization.SeamTube
import OAI.Yamabe.Localization.CapReplacement
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.TorusCap.DiskBundle.Space
import OAI.Yamabe.Manifolds.FiniteProducts

/-!
Transfer the terminal geometry on the old filling to the exterior. Gluing
the exterior to the new cap preserves regularity and the pointwise bounds.
-/

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Filter Topology Set
open Yamabe.Localization Yamabe.Manifolds Yamabe.TorusCap
open scoped Yamabe.NormedInstances

namespace Yamabe.Surgery.Drilling.CoreGeometry

noncomputable section

section Glue

venues A EA
venues B EB
venues X EX
venues Y EY

/-- Piecewise choice in the raw geometry data. -/
private def diagonal (p : X → HybridGeometry X) : HybridGeometry X where
  g x := (p x).g x
  σ x := (p x).σ x
  kahlerData x := (p x).kahlerData x

omit [FiniteDimensional ℝ EA] [MeasurableSpace A] [T2Space A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [BorelSpace A] [Unparameterized A] [FiniteDimensional ℝ EX] [MeasurableSpace X]
    [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
private theorem match_diagonal {f : A → X} {k : X → A} {a : A}
    {b : HybridGeometry A} {p : X → HybridGeometry X}
    (h : LocalInverseAt ⊤ f k a)
    (hp : p (f a) = b.pull k) :
    b.MatchesAt (diagonal p) f a := by
  have e : b.MatchesAt (p (f a)) f a := by
    rw [hp]
    apply (HybridGeometry.MatchesUnderLinearMap.cancel_right (HybridGeometry.matches_pull k b (f a))).mpr
    have ec : diff k (f a) ∘L diff f a = ContinuousLinearMap.id ℝ EA :=
      ContinuousLinearMap.ext ((h.of_le le_top).diff_left)
    rw [ec, h.eq]
    exact HybridGeometry.MatchesUnderLinearMap.refl _ _
  exact ⟨e.g, e.σ, e.almostKahler⟩

/-- Agreement of a tube's geometry with model geometry. This relation
uses within derivatives to also handle the one-sided tubes. -/
private def TubeMatch (t : Tube X Y) (bY : HybridGeometry (ℝ × Y)) (bX : HybridGeometry X) : Prop :=
  ∀ z ∈ t.domain, bY.MatchesUnderLinearMap bX z (t z) (diffWithin t.embedding t.domain z)

variable {g : Glue A B X Y} {bY : HybridGeometry (ℝ × Y)} {bA : HybridGeometry A} {bB : HybridGeometry B}

omit [FiniteDimensional ℝ EA] [MeasurableSpace A] [T2Space A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [BorelSpace A] [Unparameterized A] [FiniteDimensional ℝ EB] [MeasurableSpace B]
    [T2Space B] [SecondCountableTopology B] [LocallyCompactSpace B] [BorelSpace B] [Unparameterized B]
    [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ EY] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
/-- Glue the raw geometries. On the whole tube we pull the tube model; off
the tube pull via the inverse of the left/right inclusion. Even though this
is just a pointwise choice, compatibility lets us characterize the result
on each full side, as needed to get regularity across this division. -/
private theorem merge (good : g.Regular) (hl : TubeMatch g.leftTube bY bA)
    (hr : TubeMatch g.rightTube bY bB) :
    ∃ bX, bA.Matches bX g.left ∧ bB.Matches bX g.right ∧
      ∀ z ∈ g.tube.domain, bY.MatchesAt bX g.tube.embedding z := by
  classical
  let p : X → HybridGeometry X := fun x =>
    if x ∈ g.tube.range then bY.pull g.tube.inv
    else if x ∈ range g.left then bA.pull g.leftInv
    else bB.pull g.rightInv
  have tube : ∀ z ∈ g.tube.domain, bY.MatchesAt (diagonal p) g.tube.embedding z := by
    intro z hz
    refine match_diagonal (good.tube.localInverseAt ?_) ?_
    · rwa [g.isOpen_dom.interior_eq]
    · simp only [p, ite_eq_left (g.tube.mapsTo hz)]
  refine ⟨diagonal p, ?_, ?_, tube⟩
  · intro a
    by_cases ha : a ∈ g.leftTube.range
    · obtain ⟨z,hz,rfl⟩ := ha
      apply (HybridGeometry.MatchesUnderLinearMap.cancel_left (hl z hz) (good.regular_leftTube.invertible hz)).mpr
      rw [good.diff_left_tube hz, g.left_emb hz]
      exact tube z (g.leftTube_dom.mp hz).1
    · have hseam := mt (fun h => g.leftTube.seam_subset h) ha
      apply match_diagonal (good.localInverseAt_left hseam)
      simp only [p, ite_eq_right (g.left_mem_tube.not.mpr ha), ite_eq_left (mem_range_self a)]
  · intro b
    by_cases hb : b ∈ g.rightTube.range
    · obtain ⟨z,hz,rfl⟩ := hb
      apply (HybridGeometry.MatchesUnderLinearMap.cancel_left (hr z hz) (good.regular_rightTube.invertible hz)).mpr
      rw [good.diff_right_tube hz, g.right_emb hz]
      exact tube z (g.rightTube_dom.mp hz).1
    · have hseam := mt (fun h => g.rightTube.seam_subset h) hb
      apply match_diagonal (good.localInverseAt_right hseam)
      simp only [p, ite_eq_right (g.right_mem_tube.not.mpr hb),
        ite_eq_right (g.right_mem_left.not.mpr hseam)]

/-- Local conditions to transfer by matching geometries. -/
private abbrev RegularWithBoundAt (K C : ℝ) (o : Orientation X) (b : HybridGeometry X) (x : X) :
    Prop :=
  b.RegularAt o x ∧ b.BoundAt K C x

variable {K C : ℝ}

omit [MeasurableSpace A] [T2Space A] [SecondCountableTopology A] [LocallyCompactSpace A]
    [BorelSpace A] [Unparameterized A] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
private theorem regularWithBoundAt_iff {b : HybridGeometry A} {c : HybridGeometry X}
    {o : Orientation A} {p : Orientation X}
    {f : A → X} {a} (hf : LocalDiffeomorphismAt ⊤ f a)
    (hmatch : ∀ᶠ z in 𝓝 a, b.MatchesAt c f z)
    (hpos : ∀ᶠ z in 𝓝 a, (o z).Pos (p (f z)) (diff f z)) :
    RegularWithBoundAt K C o b a ↔ RegularWithBoundAt K C p c (f a) :=
  HybridGeometry.carry_iff hf hmatch hpos

include EA EB in
omit [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA] [Model A EA]
    [MeasurableSpace A] [T2Space A] [SecondCountableTopology A] [LocallyCompactSpace A]
    [BorelSpace A] [Unparameterized A] [RegularModel A ⊤] [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [FiniteDimensional ℝ EB] [Model B EB] [MeasurableSpace B] [T2Space B] [SecondCountableTopology
    B] [LocallyCompactSpace B] [BorelSpace B] [Unparameterized B] [RegularModel B ⊤] EA EB [MeasurableSpace X]
    [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] in
private theorem regularWithBoundAt_tube_iff {bX : HybridGeometry X} {oX : Orientation X}
    {oY : Orientation Y}
    (good : g.Regular) (hpos : g.tube.Oriented oX oY)
    (htube : ∀ z ∈ g.tube.domain, bY.MatchesAt bX g.tube.embedding z)
    {z} (hz : z ∈ g.tube.domain) :
    RegularWithBoundAt K C (Orientation.real.prod oY) bY z ↔ RegularWithBoundAt K C oX bX (g.tube z) := by
  have hn := g.isOpen_dom.eventually_mem hz
  apply regularWithBoundAt_iff (good.localDiffeomorphismAt_tube hz) (hn.mono htube)
  filter_upwards [hn] with w hw
  rw [← diffWithin_of_mem _ (g.isOpen_dom.mem_nhds hw)]
  exact hpos w hw

omit [MeasurableSpace A] [T2Space A] [SecondCountableTopology A] [LocallyCompactSpace A]
    [BorelSpace A] [Unparameterized A] [MeasurableSpace B] [T2Space B] [SecondCountableTopology B]
    [LocallyCompactSpace B] [BorelSpace B] [Unparameterized B] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [MeasurableSpace
    Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
private theorem regularWithBoundAt_merged
    {bX : HybridGeometry X} {oA : Orientation A} {oB : Orientation B} {oX : Orientation X} {oY : Orientation Y}
    (good : g.Regular) (pla : oA.PreservesOrientation oX g.left) (prb : oB.PreservesOrientation oX g.right)
    (pt : g.tube.Oriented oX oY)
    (hl : bA.Matches bX g.left) (hr : bB.Matches bX g.right)
    (htube : ∀ z ∈ g.tube.domain, bY.MatchesAt bX g.tube.embedding z)
    (fl : ∀ a, RegularWithBoundAt K C oA bA a)
    (fr : ∀ b, RegularWithBoundAt K C oB bB b)
    (ft : ∀ y, RegularWithBoundAt K C (Orientation.real.prod oY) bY (0,y)) :
    ∀ x, RegularWithBoundAt K C oX bX x := by
  refine g.induction _ (fun a ha => ?_) (fun b hb => ?_) (fun y => ?_)
  · exact (regularWithBoundAt_iff (good.localDiffeomorphismAt_left ha) (Eventually.of_forall hl)
      (Eventually.of_forall (fun a => pla a (mem_univ _)))).mp (fl a)
  · exact (regularWithBoundAt_iff (good.localDiffeomorphismAt_right hb) (Eventually.of_forall hr)
      (Eventually.of_forall (fun b => prb b (mem_univ _)))).mp (fr b)
  · exact (regularWithBoundAt_tube_iff good pt htube (g.tube.centralSlice_domain y)).mp (ft y)

end Glue

end

end Yamabe.Surgery.Drilling.CoreGeometry

namespace Yamabe.Surgery.Drilling

open CoreGeometry

/-- The local core data extend over a compatible filling. -/
public theorem extend_to_filling (s : PairedFillings) (ok : s.Compatible)
    (L : InitialCapMatching s) {B C : ℝ} (hc : 0 ≤ C) (h : (L.b₂ 1).Bound B C) :
    ∃ bE bₙ, TerminalCapMatching s (L.b₂ 1) bE bₙ ∧ bE.Bound B C ∧ bₙ.Bound B C := by
  -- Restrict to common exterior.
  let bE : HybridGeometry s.exterior := (L.b₂ 1).pull (s.glue .old).left
  have me : bE.Matches (L.b₂ 1) (s.glue .old).left := HybridGeometry.matches_pull _ _
  have old : (L.b₂ 1).Regular (s.orientation .old) := L.good.good _
  have eg : bE.Regular s.exteriorOrientation := old.transfer (ok.glue _).smooth_left (ok.left _) me
  have eb : bE.Bound B C := h.transfer old (ok.glue _).smooth_left (ok.glue _).invertible_left me

  -- Replace the cap, matching the fixed cylinder.
  have ml : TubeMatch (s.glue .new).leftTube hexBase bE := by
    rw [ok.left_collar .new, ← ok.left_collar .old]
    exact HybridGeometry.matchesTube_left (ok.glue _) L.tube me
  have mr : TubeMatch (s.glue .new).rightTube hexBase (drumBase (s.slope .new)) := by
    rw [ok.right_collar]
    exact matches_tube_drumBase _
  obtain ⟨bₙ,mlₙ,mrₙ,mtₙ⟩ := merge (ok.glue .new) ml mr
  -- Regularity follows on each of the three opens.
  have fresh : ∀ x, RegularWithBoundAt B C (s.orientation .new) bₙ x := by
    exact regularWithBoundAt_merged (ok.glue _) (ok.left _) (ok.right _) (ok.positive_filling_collar _)
      mlₙ mrₙ mtₙ (fun x => ⟨eg x, eb x⟩)
      (fun x => ⟨good_drumBase _ x, bound_drumBase _ B hc x⟩)
      (fun y => ⟨regular_hexBase _, bound_hexBase B hc _⟩)
  exact ⟨bE,bₙ,
    ⟨eg, fun x => (fresh x).1, me, mlₙ, mrₙ, mtₙ⟩,
    eb, fun x => (fresh x).2⟩

end Yamabe.Surgery.Drilling

end OAI
