module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.Comparison
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.PresentationLattice
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.OriginComponent
import OAI.NumberTheory.Transcendence.Schanuel.CAT.LimitGeometry
import OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.ExpressionPresentations
import OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.PriceComparison
import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.DistanceComparison

/-!
# Construction of the metric comparison

Local lattice presentations determine points of the metric ultralimit.
Permitted maps preserve the bounded-strip hypotheses needed for distance
comparison.
-/

noncomputable section

open OAI.Analysis

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation ThermalPrice MetricComparison ShiftedLattice Circuit Pairing CAT Filter Topology

private theorem finish {ι : Type*} {l : Filter ι} {a : Bool} {x y : ι → ℝ} {c : ℝ}
    (h : ∀ ε, 0 < ε → ∀ᶠ i in l, Favor a (x i) (y i) ε)
    (k : Tendsto y l (𝓝 c)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, c ≤ x i + ε) ∧
      (a = false → Tendsto x l (𝓝 c)) := by
  constructor
  · intro ε hε
    filter_upwards [h _ (half_pos hε),
      k.eventually (le_mem_nhds (sub_lt_self c (half_pos hε)))] with i hi ki
    linarith only [hi.1,ki]
  · intro ha
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h _ (half_pos hε), Metric.tendsto_nhds.mp k _ (half_pos hε)] with i hi ki
    rw [Real.dist_eq,abs_lt] at ki ⊢
    constructor <;> linarith only [hi.1,hi.2 ha,ki.1,ki.2]

private theorem dist_eq_of_call_eq {X : Type*} [Lattice X] [Book X]
    [MetricSpace X] [Priced X] {x y z w : X}
    (h : ∀ t, call x y t = call z w t) (k : ∀ t, call y x t = call w z t) :
    dist x y = dist z w := by
  rw [← callDist_eq, ← callDist_eq]
  simp only [callDist, tail, funext h, funext k]

section

variable {p : ℕ} [Fact p.Prime]
variable [HasFullValueGroup] {u : LocalPriceExtension p} {j : CalibrationProblem p} {f : SelectedScales j.plan} {w : Waist j.plan}
  {s : ArchimedeanPhases j f w} {d : PairedEvaluations u s} {a : Bool} {X : Rack}
variable [ValuedLatticeLaws]

-- Specialize Cloud's instance to ease lookup at our explicit environment.
private theorem origin_instance {ι : Type} (W : ValuedEnvironment ι) (R : Reg ι) :
    IsOrigin (originₚ W R) := inferInstance

local instance (d : PairedEvaluations u s) (i : f.I) (R : Reg ℕ) : IsOrigin (originₚ (localEnvironment d i) R) :=
  origin_instance ..

private theorem cat_instance {ι : Type} (W : ValuedEnvironment ι) (R : Reg ι) :
    CAT.Space (ValuedOriginComponent W R) := inferInstance

local instance (d : PairedEvaluations u s) (i : f.I) (R : Reg ℕ) : CAT.Space (ValuedOriginComponent (localEnvironment d i) R) :=
  cat_instance ..

variable [Sound] [HasCellAction]

private def ray (s : ArchimedeanPhases j f w) (g : PairedOperator f X) (x : Expr f w X) (i : f.I) :
    Cell (f.env i ()) (X.post j.plan (f.n i)) :=
  run (g.arch i) (x.sample i () (s.θ i))

private abbrev o (d : PairedEvaluations u s) (X : Rack) (i : f.I) := valuedComponentOrigin (localEnvironment d i) (X (f.n i))

open Classical in
private def localRay (d : PairedEvaluations u s) (g : PairedOperator f X) (x : Expr f w X) (i : f.I) :
    ValuedOriginComponent (localEnvironment d i) (X (f.n i)) :=
  if h : Same (originₚ ..) (moveP g (localPresentation d x) i)
  then ⟨_,h⟩ else o d X i

variable {g h g' h' : PairedOperator f X}

omit [HasFullValueGroup] [ValuedLatticeLaws] in
private lemma ray_val (s : ArchimedeanPhases j f w) (x : Expr f w X) (i) :
    (ray s g x i).val = moveA g (archimedeanPresentation s x) i :=
  runVal ..

private lemma localRay_val (hg : (d.scope a).ok g) (x : Expr f w X) :
    ∀ᶠ i in f.V, (localRay d g x i).val = moveP g (localPresentation d x) i := by
  obtain ⟨_,h⟩ := stripP (localPresentation_strip d x) hg
  filter_upwards [h] with i hi
  rw [localRay, dite_eq_left (hi.symm.same (originₚ ..))]

private lemma bounded (hg : (d.scope a).ok g) (x : Expr f w X) :
    ∃ R, ∀ᶠ i in f.V, Strip (localRay d g x i) (o d X i) R := by
  obtain ⟨R,h⟩ := stripP (localPresentation_strip d x) hg
  refine ⟨R,?_⟩
  filter_upwards [h,localRay_val hg x] with i hi e
  rw [← e] at hi
  exact hi

private lemma favor_call (hs : j.plan.Sized X)
    (hg : (d.scope a).ok g) (hh : (d.scope a).ok h) (x y : Expr f w X)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, Favor a (call (ray s g x i) (ray s h y i) t)
      (call (localRay d g x i) (localRay d h y i) t) ε := by
  filter_upwards [localRay_val hg x, localRay_val hh y,
    tilt_call hs (archimedeanPresentation_strip s x) (localPresentation_strip d x) (archimedeanPresentation_strip s y) (localPresentation_strip d y)
      (presentations_compatible d x) (presentations_compatible d y) hg hh t hε] with i ex ey hi
  apply Tilt.favor
  rw [Cell.liftH_call (ray s g x i), Component.liftH_call, ray_val, ray_val, ex, ey]
  exact hi

private lemma favor_dist (hs : j.plan.Sized X)
    (hg : (d.scope a).ok g) (hh : (d.scope a).ok h) (x y : Expr f w X)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f.V, Favor a (expressionDistance () s.θ g x h y i)
      (dist (localRay d g x i) (localRay d h y i)) ε := by
  change ∀ᶠ i in f.V, Favor a (dist (ray s g x i) (ray s h y i)) _ _
  unfold Favor
  rw [eventually_and]
  constructor
  · obtain ⟨_,u⟩ := bounded hg x
    obtain ⟨_,v⟩ := bounded hh y
    exact EventuallyCallLE.eventually_dist_le_add
      (fun t _ hp => (favor_call hs hg hh x y t hp).mono fun _ hi => hi.1)
      (fun t _ hp => (favor_call hs hh hg y x t hp).mono fun _ hi => hi.1)
      ((u.and v).mono fun _ i => i.1.trans i.2.symm) hε
  · rw [eventually_imp_distrib_left]
    intro ha
    obtain ⟨R,u⟩ := stripA (archimedeanPresentation_strip s x) hg
    obtain ⟨S,v⟩ := stripA (archimedeanPresentation_strip s y) hh
    refine EventuallyCallLE.eventually_dist_le_add
      (fun t _ hp => (favor_call hs hg hh x y t hp).mono fun _ hi => hi.2 ha)
      (fun t _ hp => (favor_call hs hh hg y x t hp).mono fun _ hi => hi.2 ha)
      (M := R+S) ?_ hε
    filter_upwards [u,v] with i ui vi
    rw [← ray_val] at ui vi
    exact ui.trans vi.symm

private lemma same_call (hg : (d.scope a).ok g) (hh : (d.scope a).ok h)
    (hg' : (d.scope a).ok g') (hh' : (d.scope a).ok h') (x y : Expr f w X)
    (e : (g⁻¹*h).EventuallyEqLocal (g'⁻¹*h')) :
    ∀ᶠ i in f.V, ∀ t,
      call (localRay d g x i) (localRay d h y i) t =
      call (localRay d g' x i) (localRay d h' y i) t := by
  filter_upwards [localRay_val hg x, localRay_val hh y,
    localRay_val hg' x, localRay_val hh' y,
    moveP_same e (localPresentation d y)] with i u v u' v' eq t
  apply (liftH_inj (H := OAI.Analysis.RealGerm cloud)).mp
  rw [Component.liftH_call, Component.liftH_call, u,v,u',v', relativeP, relativeP, eq]

private lemma same_dist (hg : (d.scope a).ok g) (hh : (d.scope a).ok h)
    (hg' : (d.scope a).ok g') (hh' : (d.scope a).ok h') (x y : Expr f w X)
    (e : (g⁻¹*h).EventuallyEqLocal (g'⁻¹*h')) :
    ∀ᶠ i in f.V,
      dist (localRay d g x i) (localRay d h y i) =
      dist (localRay d g' x i) (localRay d h' y i) := by
  have r : (g⁻¹*h)⁻¹.EventuallyEqLocal ((g'⁻¹*h')⁻¹) :=
    e.mono fun _ hi => hi.mono fun _ hb => congrArg Inv.inv hb
  simp only [mul_inv_rev, inv_inv] at r
  filter_upwards [same_call hg hh hg' hh' x y e, same_call hh hg hh' hg' y x r]
    with i hi ki
  exact dist_eq_of_call_eq hi ki

open Classical in
private def pt (d : PairedEvaluations u s) (g : PairedOperator f X) (x : Expr f w X) : UL f.V (o d X) :=
  if h : UL.Near f.V (localRay d g x) (o d X) then h.pt else UL.base ..

private lemma reaches (hg : (d.scope a).ok g) (x : Expr f w X) :
    UL.Lim (localRay d g x) (pt d g x) := by
  obtain ⟨R,h⟩ := bounded hg x
  have k : UL.Near f.V (localRay d g x) (o d X) :=
    ⟨R,h.mono fun _ hi => hi.dist_le⟩
  rw [pt,dite_eq_left k]
  exact k.lim_pt

private def mirror (d : PairedEvaluations u s) (hs : j.plan.Sized X) : ExpressionReflection d.permit w () s.θ X where
  Y := UL f.V (o d X)
  pt := pt d
  contract {_ _ x y} hg hh _ _ :=
    (finish (favor_dist hs hg hh x y) ((reaches hg x).dist (reaches hh y))).1
  detect {_ _ x y} hg hh _ _ :=
    (finish (favor_dist hs hg.1 hh.1 x y) ((reaches hg.1 x).dist (reaches hh.1 y))).2 rfl
  equivariant {_ _ _ _ x y} hg hh hg' hh' _ _ e :=
    tendsto_nhds_unique
      (((reaches hg x).dist (reaches hh y)).congr' (same_dist hg hh hg' hh' x y e))
      ((reaches hg' x).dist (reaches hh' y))

end

public theorem HasExpressionDistanceComparison.of_valuedLatticeTheory :
    ValuedLatticeTheory → HasExpressionDistanceComparison := by
  intro service ν p hp u j f w s d sound wires X hs
  exact ⟨mirror d hs⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry
