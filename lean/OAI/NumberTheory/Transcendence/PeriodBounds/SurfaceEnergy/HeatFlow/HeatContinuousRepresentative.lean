module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatLiftEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatOpenComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatExitComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatSubcaloricComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatMinimizingMovements

/-!
# Continuous representative
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u
variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
  {X : Type u} [MetricSpace X]

section
variable {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} {f : k.Plane → X} {F : ℝ → k.Plane → X}

lemma HeatTrace.last (h : HeatTrace g B ρ f F) (z : F 0 = f)
    {G} (hG : Test g B ρ G) {t} (ht : 0 ≤ t) :
    d₂ g p (F t) G ^ 2 + 2 * t * price g B ρ (F t) ≤
      d₂ g p f G ^ 2 + 2 * t * price g B ρ G := by
  have a := h.evi hG le_rfl ht
  rw [z] at a
  have l := intervalIntegral.integral_mono_on ht intervalIntegrable_const
    (h.integral le_rfl ht) (fun s hs => h.antitone hs.1 ht hs.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at l
  linarith

lemma HeatPath.substitute [IsSurface S] [BorelSpace S] [Window.{u}] (hc : Coast g p)
    (h : HeatPath g B ρ f F)
    {G : ℝ → k.Plane → X} (he : ∀ t ≥ 0, Square g ρ (G t) ∧ d₂ g p (F t) (G t) = 0) :
    HeatPath g B ρ f G := by
  refine ⟨fun t ht => (he t ht).1,fun T _ ha => (h.tendsto T ha).mono ?_⟩
  intro τ hτ x hx t ht n hn
  apply (d₂_triangle hc (hx.square n) (h.square ht.1) (he t ht.1).1).trans_lt
  rw [(he t ht.1).2,add_zero]
  exact hτ hx t ht n hn

end

structure Wreath (g : ConformalMetric S) (B : Form X) (ρ : deck p →* (X ≃ᵢ X)) (f) (F) : Prop
    extends HeatPath g B ρ f F where
  zero : F 0 = f
  cont : ∀ t ≥ 0, Continuous (F t)

variable [IsSurface S] [BorelSpace S] [WSpace X] [Space X]
  [Harbor]
  {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)

lemma Ready.buoy (hr : Ready g B ρ) : Buoy g p :=
  ⟨hr.coast,hr.fleet.toModel,hr.fits⟩

namespace Basin
variable [Keel] (m : Face k)
  [CompleteSpace X] [DiskSpace X] [PureSpace X]

omit [Harbor] [CompleteSpace X] [DiskSpace X] [PureSpace X] in
lemma Shared.stands {F : ℝ → k.Plane → X} (h : Shared F) :
    Stands m univ F := by
  cases h with
  | const hb a => exact .const m hb a _
  | flow h b hb =>
    obtain ⟨hr,hf,hF,a,ha⟩ := h
    rename_i F
    -- As in HeatPath.shift
    obtain ⟨c,hc,eq,w⟩ := shift_sheet m.c a ha
    change Warm _ _ (fun t => b ∘ F t ∘ a ∘ m.c)
    rw [←eq]
    exact .lift b hb hr hf hF c (hc ▸ coordinateImage_source) (fun _ hz =>
      ((weight_sq m.c m.fits (coordinateImage_source hz)).symm.trans (w (coordinateImage_source hz))))

variable [QuotientMetricLaws] [Window.{u}] [Comparison.{u}] [Variational.{u}] [Relaxation.{u}]

lemma sums
    {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
    {f} (hf : Test g B ρ f) {F} (h : HeatPath g B ρ f F)
    (z : X) :
    Tally m (fun t x => dist (F t x) z ^ 2) := by
  have sketch := (h.stands m hr hf univ).sketch isOpen_univ (.const m hr.valid z _)
  obtain ⟨v,hv,_⟩ := recover hf.finite
  obtain ⟨d,hd⟩ := (hv 0).span
  have y := (Relaxation.facts hr).test (hv 0)
  have b := hr.buoy
  refine Tally.sketchMono sketch
    (((b.tally m y.toSquare (fun _ ht => h.square ht) ?_).add
      (Tally.veil m (b.vine d) (b.veil hd) z)).mul (show (0:ℝ) ≤ 2 by norm_num))
      (fun t x => Tally.tri ..)
  intro T
  have e := (Variational.facts hr hf).trace h
  have pos : 0 ≤ price g B ρ (v 0) := ENNReal.toReal_nonneg
  refine ⟨d₂ g p (F 0) (v 0) ^ 2 + 2 * (|T| * price g B ρ (v 0)),
    by positivity, fun t ht => ?_⟩
  have l := e.evi y le_rfl ht.1
  rw [sub_zero] at l
  have n : 0 ≤ ∫ r in 0..t, price g B ρ (F r) :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ => ENNReal.toReal_nonneg
  linarith only [l,n,mul_le_mul_of_nonneg_right (ht.2.trans (le_abs_self _)) pos]

omit [CompleteSpace X] [DiskSpace X] [PureSpace X] in
lemma Shared.tally {F : ℝ → k.Plane → X} (h : Shared F) (z : X) :
    Tally m (fun t x => dist (F t x) z ^ 2) := by
  cases h with
  | const hb a =>
    exact Tally.pointwise m continuous_const (fun q =>
      ⟨0,le_rfl,_,sq_nonneg _,fun x =>
        le_mul_of_one_le_right (sq_nonneg _) (radialWeight_one q le_rfl x)⟩)
  | flow h b hb =>
    obtain ⟨hr,hf,hF,a,ha⟩ := h
    obtain ⟨z,rfl⟩ := b.surjective z
    simp only [b.dist_eq]
    exact (sums m hr hf hF z).comp a ha

lemma shared_billow {F G : ℝ → k.Plane → X} (hf : Shared F) (hg : Shared G) :
    GlobalSubsolution m (fun t x => dist (F t x) (G t x) ^ 2) := by
  have sk := (hf.stands m).sketch isOpen_univ (hg.stands m)
  have : Nonempty k.Plane := by cases k <;> simp [Kind.Plane] <;> infer_instance
  inhabit k.Plane
  let z := F 0 default
  refine ⟨sk,fun _ _ _ => sq_nonneg _,(Tally.sketchMono sk
    (((hf.tally m z).add (hg.tally m z)).mul (show (0:ℝ) ≤ 2 by norm_num)) (fun t x => ?_)).bound⟩
  rw [dist_comm (G t x)]
  exact Tally.tri ..

end Basin

open Basin
variable [CompleteSpace X] [DiskSpace X] [PureSpace X]
  [Keel] [QuotientMetricLaws] [Window.{u}] [Comparison.{u}] [Variational.{u}] [Relaxation.{u}]
  {f} (hf : Admissible g ρ f) {F : ℝ → k.Plane → X}

include hr hf

-- Keeping old argument position for downstream calls.
lemma HeatPath.ribbon (h : HeatPath g B ρ f F) (_ : F 0 = f)
    (m : Face k) : DigitBand m F := by
  have hb : WMap (IsometryEquiv.refl X) :=
    ⟨continuous_id, fun _ _ h => congrArg wCenter (ContinuousMap.ext h)⟩
  have sh (a : k.Plane ≃ᵢ k.Plane) (ha : Hol a) : Shared (fun t x => F t (a x)) :=
    .flow (.pull hr ((Relaxation.facts hr).test hf) h a ha) _ hb
  have h0 : Shared F := sh (.refl _) contMDiff_id
  exact ⟨fun z => shared_billow m h0 (.const hr.valid z),
    fun a ha => shared_billow m h0 (sh a ha)⟩

lemma wreath : ∃ F, Wreath g B ρ f F := by
  have bp := hr.buoy
  have t := (Relaxation.facts hr).test hf
  have facts := Variational.facts hr t
  obtain ⟨d,hd⟩ := hf.span
  obtain ⟨F,h,z⟩ : ∃ F, HeatPath g B ρ f F ∧ F 0 = f := by
    obtain ⟨F,h⟩ := facts.exists_limit
    refine ⟨fun u => if u = 0 then f else F u,h.substitute bp.coast (fun u hu => ?_),by simp⟩
    split
    · subst u; exact ⟨t.toSquare,(facts.trace h).start⟩
    · exact ⟨h.square hu,d₂_self ..⟩
  obtain ⟨v,hv⟩ := stride
  obtain ⟨m⟩ := Face.exists_face k
  have w := bp.vine d
  have one (u : ℝ) : ∃ l, Continuous l ∧ Square g ρ l ∧ (0 ≤ u → d₂ g p (F u) l = 0) := by
    by_cases hu : 0 ≤ u
    · obtain ⟨l,r,e⟩ := (h.ribbon hr hf z m).space hv w (z ▸ bp.veil hd)
        (right_mem_Icc.mpr hu) (bp.readable m ((facts.trace h).test hu))
      have c := (r.veil w).lip.continuous
      obtain ⟨q,y⟩ := bp.equivariant m (h.square hu).eqv c e
      have a := adm_square bp.cont (bp.adm (spatialEstimate_pos hv.1 _ _) q (r.veil w))
      exact ⟨l,c,a,fun _ => (d₂_comm ..).trans ((d₂_eq_zero bp.coast a (h.square hu)).mpr y)⟩
    · exact ⟨f,hf.continuous bp.cont,t.toSquare,fun w => (hu w).elim⟩
  choose G C q e using one
  have j := h.substitute bp.coast (fun u hu => ⟨q u,e u hu⟩)
  exact ⟨G,j,bp.unique (q 0) t.toSquare (C 0) (hf.continuous bp.cont) (facts.trace j).start,
    fun u _ => C u⟩

lemma Wreath.adm (h : Wreath g B ρ f F) {t} (ht : 0 ≤ t) :
    Admissible g ρ (F t) := by
  obtain ⟨v,hv⟩ := stride
  obtain ⟨m⟩ := Face.exists_face k
  obtain ⟨d,hd⟩ := hf.span
  have w := hr.buoy.vine d
  exact hr.buoy.adm (spatialEstimate_pos hv.1 _ _) (h.square ht).eqv
    (((h.ribbon hr hf h.zero m).reach hv w (h.zero ▸ hr.buoy.veil hd)
      (right_mem_Icc.mpr ht) (h.cont t ht)).veil w)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
