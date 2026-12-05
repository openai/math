module

public import OAI.Yamabe.Clutching.RelativeCharge
public import OAI.Yamabe.Manifolds.Tube.Covers
import OAI.Yamabe.Clutching.Charge
import OAI.Yamabe.Manifolds.Tube.Basic
import OAI.Yamabe.Manifolds.Tube.Boundary
import OAI.Yamabe.Manifolds.Density.NullImages
import OAI.Yamabe.Manifolds.Orientation.IntegralLinearity
import OAI.Yamabe.Manifolds.Orientation.Integral
import OAI.Yamabe.Manifolds.Bundle.ConnectionExistence
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

/-!
# Relative charge and gluing
-/

noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Clutching.MarkedFillings

open Yamabe.Manifolds Yamabe.Monopole Set
open scoped Yamabe.NormedInstances

venues E EE
venues Y EY

variable {t : Tube E Y} {s : FramedBundle E Y SpinGaugeGroup} {n : ℕ∞}

/-! ## Connection in seam frame -/

omit [MeasurableSpace E] [T2Space E] [SecondCountableTopology E] [LocallyCompactSpace E]
    [BorelSpace E] [Unparameterized E] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
private theorem goodAdj (hs : s.Compatible t) : s.bundle.adjointGaugeBundle.Regular ⊤ :=
  hs.regular_bundle.push SpinGaugeGroup.adj

private def frame (s : FramedBundle E Y SpinGaugeGroup) (y : Y) : AdjointGaugeGroup :=
  SpinGaugeGroup.adj (s.frame (0, y))

omit [MeasurableSpace E] [T2Space E] [SecondCountableTopology E] [LocallyCompactSpace E]
    [BorelSpace E] [Unparameterized E] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
private theorem frame_smooth (hs : s.Compatible t) :
    (s.bundle.adjointGaugeBundle.pull t.centralSlice).SmoothFrame ⊤ (frame s) := by
  have so : SmoothOn ⊤ (fun y : Y => ((0:ℝ), y)) univ :=
    smoothOn_const.prodMk smoothOn_id
  exact (Bundle.smoothFrameOn_univ.mp (hs.smooth_frame.pull so (fun y _ => t.centralSlice_domain y))).push SpinGaugeGroup.adj

omit [FiniteDimensional ℝ EE] [MeasurableSpace E] [T2Space E] [SecondCountableTopology E]
    [LocallyCompactSpace E] [BorelSpace E] [Unparameterized E] [FiniteDimensional ℝ EY] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
private theorem pull_csm {P : Bundle E AdjointGaugeGroup} {j : Y → E}
    {A : Connection E AdjointGaugeGroup}
    (hP : P.Regular ⊤) (hj : Smooth ⊤ j) (hA : P.SmoothConnection n A) :
    (P.pull j).SmoothConnection n (Connection.pull j A) :=
  hA.pull (hj.of_le le_top) (hP.of_le le_top)

omit [FiniteDimensional ℝ EE] [MeasurableSpace E] [T2Space E] [SecondCountableTopology E]
    [LocallyCompactSpace E] [BorelSpace E] [Unparameterized E] [FiniteDimensional ℝ EY] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
public theorem seamConn_csm {A : Connection E AdjointGaugeGroup}
    (ht : t.Regular) (hs : s.Compatible t) (hA : s.bundle.adjointGaugeBundle.SmoothConnection n A) :
    (1 : Bundle Y AdjointGaugeGroup).SmoothConnection n (seamConn t s A) :=
  (pull_csm (goodAdj hs) ht.smooth_centralSlice hA).gauge
    (((goodAdj hs).pull ht.smooth_centralSlice).of_le le_top) Bundle.regular_one
    ((frame_smooth hs).smoothBundleMap.inv.of_le le_top)

venues D ED
venues X EX

section Side

/-! Pull a connection along a seam-compatible inclusion, via an
isomorphism compatible with the framings. The seam connection agrees
strictly in these frames. -/

variable {T : Tube X Y} {S : FramedBundle X Y SpinGaugeGroup} {j : E → X} {u : E → SpinGaugeGroup}

private def toSide (s : FramedBundle E Y SpinGaugeGroup) (S : FramedBundle X Y SpinGaugeGroup)
    (j : E → X) (u : E → SpinGaugeGroup) (A : Connection X AdjointGaugeGroup) : Connection E AdjointGaugeGroup :=
  (S.bundle.adjointGaugeBundle.pull j).gauge s.bundle.adjointGaugeBundle (SpinGaugeGroup.adj ∘ u) (Connection.pull j A)

omit [MeasurableSpace E] [T2Space E] [SecondCountableTopology E] [LocallyCompactSpace E]
    [BorelSpace E] [Unparameterized E] [TopologicalSpace Y] [Space Y] [MeasurableSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [TopologicalSpace
    X] [Space X] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace
    X] [BorelSpace X] [Unparameterized X] in
private theorem gaugeAdjSm
    (hu : (S.bundle.pull j).SmoothBundleMap s.bundle ⊤ u) :
    (S.bundle.adjointGaugeBundle.pull j).SmoothBundleMap s.bundle.adjointGaugeBundle ⊤ (SpinGaugeGroup.adj ∘ u) :=
  hu.push SpinGaugeGroup.adj

omit [FiniteDimensional ℝ EE] [MeasurableSpace E] [T2Space E] [SecondCountableTopology E]
    [LocallyCompactSpace E] [BorelSpace E] [Unparameterized E] [MeasurableSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y]
    [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
private theorem toSide_sm
    (hs : s.Compatible t) (hS : S.Compatible T) (hj : Smooth ⊤ j)
    (hu : (S.bundle.pull j).SmoothBundleMap s.bundle ⊤ u)
    {A : Connection X AdjointGaugeGroup} (hA : S.bundle.adjointGaugeBundle.SmoothConnection n A) :
    s.bundle.adjointGaugeBundle.SmoothConnection n (toSide s S j u A) :=
  (pull_csm (goodAdj hS) hj hA).gauge
    (((goodAdj hS).pull hj).of_le le_top) ((goodAdj hs).of_le le_top)
    ((gaugeAdjSm hu).of_le le_top)

omit [FiniteDimensional ℝ EE] [FiniteDimensional ℝ EY] [FiniteDimensional ℝ EX] [MeasurableSpace
    E] [T2Space E] [SecondCountableTopology E] [LocallyCompactSpace E] [BorelSpace E] [Unparameterized E]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
private theorem seamConn_toSide
    (hs : s.Compatible t) (hS : S.Compatible T) (ht : t.Regular) (hj : Smooth ⊤ j)
    (hjT : j ∘ t.centralSlice = T.centralSlice)
    (hu : (S.bundle.pull j).SmoothBundleMap s.bundle ⊤ u)
    (hf : ∀ z ∈ t.domain, u (t.embedding z) * S.frame z = s.frame z)
    (A : Connection X AdjointGaugeGroup) :
    seamConn t s (toSide s S j u A) = seamConn T S A := by
  let v := (SpinGaugeGroup.adj ∘ u) ∘ t.centralSlice
  let P := S.bundle.adjointGaugeBundle.pull (j ∘ t.centralSlice)
  let Q := s.bundle.adjointGaugeBundle.pull t.centralSlice
  have hP : P.Regular ⊤ := ((goodAdj hS).pull hj).pull ht.smooth_centralSlice
  have hQ : Q.Regular ⊤ := (goodAdj hs).pull ht.smooth_centralSlice
  have hv : P.SmoothBundleMap Q ⊤ v := (gaugeAdjSm hu).pull ht.smooth_centralSlice
  have hframe : P.SmoothFrame ⊤ (frame S) := by
    unfold P
    rw [hjT]
    exact frame_smooth hS
  have e : frame s = v * frame S := by
    funext y
    unfold frame
    rw [← hf _ (t.centralSlice_domain y), map_mul]
    rfl
  -- Pull commutes with gauge.
  have pull : Connection.pull t.centralSlice (toSide s S j u A) =
      P.gauge Q v (Connection.pull (j ∘ t.centralSlice) A) := by
    rw [Connection.pull_comp (hj.of_le le_top) (ht.smooth_centralSlice.of_le le_top)]
    exact (Bundle.gauge_pull (ht.smooth_centralSlice.of_le le_top)
      ((gaugeAdjSm hu).of_le le_top) _).symm
  calc
    _ = Q.potential (frame s) (Connection.pull t.centralSlice (toSide s S j u A)) := rfl
    _ = P.potential (frame S) (Connection.pull (j ∘ t.centralSlice) A) := by
      rw [e, pull]
      funext y
      exact Bundle.potentialWithin_gaugeWithin (mem_univ _) uniqueDiffOnLeaves_univ
        (hP.of_le le_top).regularWithin (hQ.of_le le_top).regularWithin
        (hv.of_le le_top).smoothBundleMapWithin (hframe.of_le le_top).smoothFrameWithin _
    _ = _ := by
      unfold P
      rw [hjT]
      rfl

end Side

/-! ## Independence of connection -/

private theorem coeff_ne : -8 * Real.pi ^ 2 ≠ 0 :=
  mul_ne_zero (by norm_num) (pow_ne_zero _ Real.pi_ne_zero)

private theorem one_le_two : (1 : ℕ∞) ≤ 2 := by decide

variable [CompactSpace E] [CompactSpace Y] [Boundaryless Y]
variable {o : Orientation E} {p : Orientation Y}

private theorem transgression {A B : Connection E AdjointGaugeGroup}
    (dimE : Module.finrank ℝ EE = 4) (dimY : Module.finrank ℝ EY = 3)
    (ht : t.Regular) (hc : t.Covers)
    (ho : o.Regular) (hp : p.Regular) (pos : t.Oriented o p)
    (hs : s.Compatible t) (hA : s.bundle.adjointGaugeBundle.SmoothConnection 2 A) (hB : s.bundle.adjointGaugeBundle.SmoothConnection 2 B) (i : Node) :
    o.integralForm univ (chernWeil s.bundle.adjointGaugeBundle A i) - o.integralForm univ (chernWeil s.bundle.adjointGaugeBundle B i) =
      t.side.boundarySign * p.integralForm univ (chernSimons 1 (seamConn t s B) (seamConn t s A) i) := by
  have h := goodAdj hs
  rw [intF_chernWeil_boundary dimE dimY ho hp ht hc pos h hB hA i]
  have e : chernSimons 1 (seamConn t s B) (seamConn t s A) i =
      chernSimons (s.bundle.adjointGaugeBundle.pull t.centralSlice) (Connection.pull t.centralSlice B) (Connection.pull t.centralSlice A) i :=
    chernSimons_pot (h.pull ht.smooth_centralSlice) ((frame_smooth hs).of_le le_top)
      ((pull_csm h ht.smooth_centralSlice hB).of_le one_le_two)
      ((pull_csm h ht.smooth_centralSlice hA).of_le one_le_two) i
  rw [e]

private theorem arith {k b a₀ a c₀ c d : ℝ}
    (hk : k ≠ 0) (hd : a - a₀ = b * d) (hc : c₀ + d = c) :
    k * ((a₀ - b * c₀) / k) = a - b * c := by
  rw [mul_div_cancel₀ _ hk, ← hc, mul_add, ← hd]
  abel

/-- Relative charge formula using any C² connection.

Independence follows by transgression, Stokes applied to tube,
triangle law for integrated Chern-Simons on closed seam, and
simultaneous gauge invariance of Chern-Simons. -/
public theorem relativeCharge_formula {A : Connection E AdjointGaugeGroup}
    (dimE : Module.finrank ℝ EE = 4) (dimY : Module.finrank ℝ EY = 3)
    (ht : t.Regular) (hc : t.Covers)
    (ho : o.Regular) (hp : p.Regular) (pos : t.Oriented o p)
    (hs : s.Compatible t) (hA : s.bundle.adjointGaugeBundle.SmoothConnection 2 A) (i : Node) :
    -8 * Real.pi ^ 2 * relativeCharge t o p s i =
      o.integralForm univ (chernWeil s.bundle.adjointGaugeBundle A i) -
        t.side.boundarySign * p.integralForm univ (chernSimons 1 0 (seamConn t s A) i) := by
  have hB : s.bundle.adjointGaugeBundle.SmoothConnection 2 s.bundle.adjointGaugeBundle.defaultConn :=
    (goodAdj hs).smoothConnection_defaultConn.of_le le_top
  rw [relativeCharge_def]
  refine arith coeff_ne (transgression dimE dimY ht hc ho hp pos hs hA hB i) ?_
  exact intF_chernSimons_triangle dimY hp Bundle.regular_one Bundle.smoothConnection_one_zero
    ((seamConn_csm ht hs hB).of_le one_le_two)
    ((seamConn_csm ht hs hA).of_le one_le_two) i

/-! ## Additivity -/

variable [CompactSpace D] [CompactSpace X] [Boundaryless X]
variable {oe : Orientation E} {od : Orientation D} {ox : Orientation X}

omit [CompactSpace X] [Boundaryless X] in
private theorem relativeCharge_toSide {T : Tube X Y} {S : FramedBundle X Y SpinGaugeGroup}
    {j : E → X} {u : E → SpinGaugeGroup}
    (dimE : Module.finrank ℝ EE = 4) (dimX : Module.finrank ℝ EX = 4)
    (dimY : Module.finrank ℝ EY = 3)
    (ht : t.Regular) (hc : t.Covers)
    (hoe : oe.Regular) (hp : p.Regular)
    (pos : t.Oriented oe p) (posj : oe.PreservesOrientation ox j)
    (hs : s.Compatible t) (hS : S.Compatible T) (hj : Smooth ⊤ j) (inj : Function.Injective j)
    (hjT : j ∘ t.centralSlice = T.centralSlice)
    (hu : (S.bundle.pull j).SmoothBundleMap s.bundle ⊤ u)
    (hf : ∀ z ∈ t.domain, u (t.embedding z) * S.frame z = s.frame z)
    {A : Connection X AdjointGaugeGroup} (hA : S.bundle.adjointGaugeBundle.SmoothConnection 2 A) (i : Node) :
    -8 * Real.pi ^ 2 * relativeCharge t oe p s i =
      ox.integralForm (range j) (chernWeil S.bundle.adjointGaugeBundle A i) -
        t.side.boundarySign * p.integralForm univ (chernSimons 1 0 (seamConn T S A) i) := by
  rw [relativeCharge_formula dimE dimY ht hc hoe hp pos hs (toSide_sm hs hS hj hu hA)]
  rw [seamConn_toSide hs hS ht hj hjT hu hf]
  have ec : chernWeil s.bundle.adjointGaugeBundle (toSide s S j u A) i = pullForm j (chernWeil S.bundle.adjointGaugeBundle A i) := by
    have h := goodAdj hS
    exact (chernWeil_gauge (h.pull hj) (goodAdj hs)
      ((gaugeAdjSm hu).of_le le_top)
      ((pull_csm h hj hA).of_le one_le_two) i).trans
      (chernWeil_pull (hj.of_le le_top) h (hA.of_le one_le_two) i)
  rw [ec, posj.integralForm_range dimE dimX (hj.of_le le_top) inj]

variable {g : Glue E D X Y}

omit [MeasurableSpace E] [T2Space E] [SecondCountableTopology E] [LocallyCompactSpace E]
    [BorelSpace E] [Unparameterized E] [MeasurableSpace D] [T2Space D] [SecondCountableTopology D]
    [LocallyCompactSpace D] [BorelSpace D] [Unparameterized D] [CompactSpace E] [CompactSpace Y] [Boundaryless Y]
    [CompactSpace D] [CompactSpace X] [Boundaryless X] in
private theorem intF_split
    (dimX : Module.finrank ℝ EX = 4) (dimY : Module.finrank ℝ EY = 3)
    (hg : g.Regular) {ω : Form X ℝ 4} (hω : ox.IntegrableForm univ ω) :
    ox.integralForm univ ω = ox.integralForm (range g.left) ω + ox.integralForm (range g.right) ω := by
  rw [← g.cover]
  refine Orientation.integralForm_union₀ ?_ hg.closed_right.measurableSet.nullMeasurableSet
    (hω.mono (subset_univ _)) (hω.mono (subset_univ _))
  change Density.referenceMeasure X 4 (range g.left ∩ range g.right) = 0
  rw [g.inter, Tube.seam, ← image_univ]
  exact Density.ref_image_of_lt dimX (by rw [dimY, dimX]; decide)
    ((hg.tube.smooth_centralSlice.of_le le_top).smoothOn)

private theorem cancel_boundary {a b c : ℝ} :
    a + b = (a - 1 * c) + (b - -1 * c) := by
  rw [one_mul, neg_one_mul]
  abel

/-- Closed charge equals sum of relative charges. In applications,
the cap term is zero.

Use any smooth closed connection, pull and gauge to both sides of
fill witness. The seam connections in frame match, so boundary terms
cancel; the bulk terms add via change of variables (seam null). -/
public theorem Fits.add_charge
    {Q : BundleGluing E D X Y SO4}
    {cap : FramedBundle D Y SpinGaugeGroup} {B : Bundle X SpinGaugeGroup} {v : D → SpinGaugeGroup}
    (h : Fits g Q cap s B v)
    (dimE : Module.finrank ℝ EE = 4) (dimD : Module.finrank ℝ ED = 4)
    (dimX : Module.finrank ℝ EX = 4) (dimY : Module.finrank ℝ EY = 3)
    (hg : g.Regular)
    (hoe : oe.Regular) (hod : od.Regular) (ho : ox.Regular) (hp : p.Regular)
    (pos : g.Oriented oe od ox p) :
    charge ox B.adjointGaugeBundle = relativeCharge g.leftTube oe p s + relativeCharge g.rightTube od p cap := by
  obtain ⟨P, hw, rfl, rfl, rfl, -⟩ := h
  have hh := hw.compatible
  have hB := goodAdj hh.whole
  have hA : P.whole.bundle.adjointGaugeBundle.SmoothConnection 2 P.whole.bundle.adjointGaugeBundle.defaultConn :=
    hB.smoothConnection_defaultConn.of_le le_top
  funext i
  apply mul_left_cancel₀ coeff_ne
  rw [charge_formula dimX ho hB hA, Pi.add_apply, mul_add]
  rw [intF_split dimX dimY hg (intable_chernWeil dimX ho hB (hA.of_le one_le_two) i)]
  rw [relativeCharge_toSide dimE dimX dimY hg.regular_leftTube hg.covers_left hoe hp pos.leftTube pos.left
      hh.left hh.whole hg.smooth_left g.left_inj (funext g.left_mid) hh.regular_left_map hh.left_frame hA,
    relativeCharge_toSide dimD dimX dimY hg.regular_rightTube hg.covers_right hod hp pos.rightTube pos.right
      hh.right hh.whole hg.smooth_right g.right_inj (funext g.right_mid) hh.regular_right_map hh.right_frame hA,
    g.leftTube_side, g.rightTube_side]
  exact cancel_boundary

end Yamabe.Clutching.MarkedFillings

end
end OAI
