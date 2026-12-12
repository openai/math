module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.UnitaryCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitDensity
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Adapters
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Realify
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatDepthIntegrability
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.SquaredSpeed

/-!
# Cabin

Applying the local orbit meter.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open SurfaceEnergy Filter SurfaceMetric MeasureTheory
open scoped Topology Matrix.Norms.Frobenius ContDiff

/-- The spares box of assembly inputs. -/
class Cabin : Prop where
  pad : StateLaws
  pricing : StateCosts
  harbor : Heat.Harbor
  motor : Engine.{0,1}

theorem Cabin.of_prerequisites [p : StateLaws] [b : StateCosts] [c : Heat.Harbor]
    [e : Engine.{0,1}] :
    Cabin := ⟨p,b,c,e⟩

namespace Cabin
attribute [scoped instance] pad pricing harbor motor
end Cabin

open scoped Cabin
variable [Digit] {A : Arena} {t : Therm}

section Tariff
variable {ι : Type} [Finite ι]
variable [Cabin]

lemma appraisal {B : Form (StateSpace A t ι)} (h : StateSpace.IsTariff B) : Appraisal B where
  valid := h.valid
  symmetry := h.symmetry
  limit hp hg _ _ hf := h.tendsto (.shore _ (Heat.Harbor.coast hp hg)) hf

variable [A.FlagInterpolation] [A.Fold] [A.Spry]

lemma tariff : Appraisal (StateSpace.tariff A t ι) := appraisal StateSpace.isTariff_tariff

lemma Appraisal.price {B : Form (StateSpace A t ι)} (hB : Appraisal B)
    {k : Kind} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    {p : k.Plane → S} {g : ConformalMetric S} (hp : Fleet k p) (hg : Fits k p g)
    {ρ : deck p → Matrix ι ι ℤ} {f : k.Plane → StateSpace A t ι} (hf : StateSpace.House g ρ f) :
    B.J p f = StateSpace.price p f :=
  tendsto_nhds_unique (hB.limit hp hg hf) (tariff.limit hp hg hf)
end Tariff

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "F" => Matrix ι ι ℂ
local notation "Y" => ComplexState A t ι

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Tune (S : Set F) (pr : F →L[ℝ] E)
    (x : Y) (B : Form Y) (D : Dial E) : Prop where
  speed (g : ℝ → F) (v : F) (h0 : g 0 = 1) (hv : HasDerivAt g v 0)
      (h : ∀ᶠ r in 𝓝 (0 : ℝ), g r ∈ S) :
    Tendsto (fun r => sway x (g r) ^ 2 / r ^ 2) (𝓝[≠] 0) (𝓝 (D.p (pr v) (pr v)))
  test {s : Set ℂ} (hs : IsOpen s) (f : ℂ → Y) (L : ℂ → ℂ →L[ℝ] F)
    (h : ∀ z ∈ s, ∃ (i : Y → Y) (g : ℂ → F),
      Isometry i ∧ B.MapsTo B i ∧ g z = 1 ∧ HasStrictFDerivAt g (L z) z ∧
        ∀ᶠ w in 𝓝 z, g w ∈ S ∧ i (f w) = x.wire (g w)) :
    LocallyLipschitzOn s f ∧
      ∀ᵐ z ∂volume.restrict s, D.At B f z (pr.comp (L z))

abbrev GeneralLinearOrbit (x : Y) := Tune general glCoord x
abbrev SpecialUnitaryOrbit (x : ComplexState A t Bool) := Tune special suCoord x

variable [Cabin] [A.FlagInterpolation] [A.Fold]

lemma Appraisal.action {B : Form Y} (hB : Appraisal B) {g : F} (hg : g.det ≠ 0) :
    B.MapsTo B (StateSpace.wire g) := by
  rw [show (StateSpace.wire g : Y → Y) = StateSpace.label g⁻¹.transpose from funext fun _ => StateSpace.wire_eq_label _ _]
  exact hB.symmetry _ (realify_det_ne (by simp [Matrix.det_nonsing_inv,hg]))

variable [A.Spry]

lemma Play.orbit {B : Form Y} (hB : Appraisal B)
    {x : Y} (hx : OrbitLip x) :
    ∃ D, FormulaGL B StateSpace.wire x D :=
  Play.dial (x := x) (R := StateSpace.wire) {
    iso := fun _ g => ⟨StateSpace.isometry_wire g,hB.action g⟩
    one := StateSpace.wire_one
    mul := fun _ _ => StateSpace.wire_mul
    lip := by
      have := orbit_local.mp hx vet_one
      rw [nhdsWithin_eq_nhds.mpr] at this
      · exact this
      · exact vet_thick vet_one
  } hB.valid

lemma tuneGL {B : Form Y} (hB : Appraisal B)
    {x : Y} (hx : OrbitLip x) :
    ∃ D, GeneralLinearOrbit x B D := by
  obtain ⟨D,M⟩ := Play.orbit hB hx
  refine ⟨D, fun g v h0 d _ => M.velocity d h0, fun hs f L h => ?_⟩
  refine M.test hs f L fun z hz => ?_
  obtain ⟨i,g,hi,bi,h0,d,t⟩ := h z hz
  exact ⟨i,g,hi,bi,h0,d,t.mono fun w hw => hw.2⟩

lemma tuneSU {B : Form (ComplexState A t Bool)} (hB : Appraisal B)
    {x : ComplexState A t Bool} (hx : SULip x) :
    ∃ D, SpecialUnitaryOrbit x B D := by
  let f := fun v => x.wire (CyclicCoordinates.play v)
  have u : Tendsto CyclicCoordinates.play (𝓝 0) (𝓝 1) :=
    CyclicCoordinates.play_zero ▸ CyclicCoordinates.play_deriv.continuousAt
  have t : Tendsto (fun p : SUPlane × SUPlane => CyclicCoordinates.play p.1 * CyclicCoordinates.play p.2)
      (𝓝 (0,0)) (𝓝 1) := by
    simpa using! (u.comp (continuousAt_fst (p := ((0,0) : SUPlane × SUPlane))).tendsto).mul
      (u.comp continuousAt_snd.tendsto)
  let W : Wheel B 0 f := {
    lip := by
      obtain ⟨K,s,hs,hl⟩ := su_local.mp hx special_one
      obtain ⟨M,p,hp,hm⟩ := (CyclicCoordinates.play_smooth.of_le le_top).exists_lipschitzOnWith
      exact ⟨_, p ∩ CyclicCoordinates.play ⁻¹' s, inter_mem hp
        ((tendsto_nhdsWithin_iff.mpr ⟨u,CyclicCoordinates.play_valid⟩) hs),
        hl.comp (hm.mono Set.inter_subset_left) (fun _ h => h.2)⟩
    join := fun p => suCoord (CyclicCoordinates.play p.1 * CyclicCoordinates.play p.2)
    smooth := by
      have h := CyclicCoordinates.play_smooth.of_le (show 1 ≤ ω from le_top)
      exact suCoord.contDiff.contDiffAt.comp _
        ((h.comp (f := Prod.fst) (0,0) contDiffAt_fst).mul
          (h.comp (f := Prod.snd) (0,0) contDiffAt_snd))
    unit := by simp [CyclicCoordinates.play_zero, CyclicCoordinates.read_play]
    move := fun v => StateSpace.wire (CyclicCoordinates.play v)
    iso := CyclicCoordinates.play_valid.mono fun v h =>
      ⟨StateSpace.isometry_wire (special_det h),hB.action (special_det h)⟩
    acts := by
      filter_upwards [continuousAt_fst.eventually CyclicCoordinates.play_valid,
        continuousAt_snd.eventually CyclicCoordinates.play_valid,t.eventually CyclicCoordinates.play_read]
        with p h k e
      dsimp [f]
      rw [e (special_mul h k), StateSpace.wire_mul (special_det h) (special_det k)]
  }
  obtain ⟨D,M⟩ := Engine.dial hB.valid W
  have e : f 0 = x := by simp [f, CyclicCoordinates.play_zero, StateSpace.wire_one]
  refine ⟨D, fun g v h0 d ok => ?_, fun hs p L h => ?_⟩
  · have := M.speed (suCoord ∘ g) _ (suCoord.hasFDerivAt.comp_hasDerivAt _ d)
      (by simp [h0, CyclicCoordinates.read_one])
    rw [e] at this
    apply this.congr'
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [d.continuousAt.eventually (h0.symm ▸ CyclicCoordinates.play_read), ok] with z eq gz
    simp only [f,Function.comp_apply,sway, eq gz]
  · refine M.test hs p _ fun z hz => ?_
    obtain ⟨i,g,hi,bi,h0,d,k⟩ := h z hz
    refine ⟨i, suCoord ∘ g, hi, bi, by simp [h0,CyclicCoordinates.read_one],
      suCoord.hasStrictFDerivAt.comp _ d, ?_⟩
    have e : ∀ᶠ g' in 𝓝 (g z), g' ∈ special → CyclicCoordinates.play (suCoord g') = g' :=
      h0.symm ▸ CyclicCoordinates.play_read
    filter_upwards [d.continuousAt.eventually e,k] with w a b
    simpa [f,a b.1] using b.2

section
omit [A.Spry]
variable {B : Form (ComplexState A t ι)}
  {S : Set (Matrix ι ι ℂ)} {pr : Matrix ι ι ℂ →L[ℝ] E}
  {x : ComplexState A t ι} {D : Dial E}

lemma Tune.formula (h : Tune S pr x B D) (hB : Appraisal B)
    (ds : ∀ g ∈ S, g.det ≠ 0) (zip : ∀ g ∈ S, ∀ k ∈ S, g⁻¹ * k ∈ S) :
    Formula S pr x B D := by
  have aux {s : Set ℂ} (hs : IsOpen s) (g : ℂ → F) (hg : ContDiffOn ℝ 1 g s)
      (hm : Set.MapsTo g s S) :=
    h.test hs (fun w => x.wire (g w)) (left g) fun z hz => by
      have hd := ds _ (hm hz)
      have hi : (g z)⁻¹.det ≠ 0 := by simp [Matrix.det_nonsing_inv,hd]
      refine ⟨_, _, StateSpace.isometry_wire hi, hB.action hi,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
        left_deriv (hg.contDiffAt (hs.mem_nhds hz)), ?_⟩
      filter_upwards [hs.eventually_mem hz] with w hw
      exact ⟨zip _ (hm hz) _ (hm hw),(StateSpace.wire_mul hi (ds _ (hm hw)) x).symm⟩
  refine ⟨fun hs g hg hm => ?_, h.speed, aux⟩
  filter_upwards [(aux hs g (hg.of_le (by simp)) hm).2] with z hz
  exact hz.cost

lemma GeneralLinearOrbit.asFormula {D : Dial F} (h : GeneralLinearOrbit x B D) (hB : Appraisal B) :
    Formula general glCoord x B D := by
  apply h.formula hB (fun _ => id)
  simp +contextual [general, Matrix.det_mul, Matrix.det_nonsing_inv]

lemma SpecialUnitaryOrbit.asFormula {x : ComplexState A t Bool} {B : Form (ComplexState A t Bool)} {D : Dial SUPlane}
    (h : SpecialUnitaryOrbit x B D) (hB : Appraisal B) :
    Formula special suCoord x B D :=
  h.formula hB (fun _ => special_det) (fun _ g _ => special_mul (special_inv g))

section Formula

omit [Cabin] [A.FlagInterpolation] [A.Fold]

lemma Formula.rate (M : Formula S pr x B D) {g : ℝ → F} {v}
    (h0 : g 0 = 1) (d : HasDerivAt g v 0) (ok : ∀ᶠ t in 𝓝 0, g t ∈ S) :
    Tendsto (fun t => sway x (g t) / |t|) (𝓝[≠] 0) (𝓝 √(D.p (pr v) (pr v))) :=
  (squaredSpeed (D.nonneg _) (M.velocity _ _ h0 d ok)).1

lemma Formula.square_le (M : Formula S pr x B D) {g : ℝ → F} {v} {C : ℝ}
    (h0 : g 0 = 1) (d : HasDerivAt g v 0) (ok : ∀ᶠ t in 𝓝 0, g t ∈ S)
    (h : Tilt (𝓝[≠] 0) (sway x ∘ g) abs C) :
    D.p (pr v) (pr v) ≤ C ^ 2 :=
  (Real.sqrt_le_iff.mp (rate_le_of_tilt (M.rate h0 d ok) h)).2

end Formula

end

lemma formulas : Formulas (A := A) (t := t) where
  appraisal hB := appraisal hB
  canonical _ := tariff
  price hB := fun hp hg _ _ hf => hB.price hp hg hf
  gl hx hB := (tuneGL hB hx).imp fun _ h => h.asFormula hB
  su hx hB := (tuneSU hB hx).imp fun _ h => h.asFormula hB
  suLip_iff := su_local
  suCap_of := SUCap.of_orbit
  arc_of := edge_arc
  orbit_iff hx _ := by
    refine ⟨fun h => ⟨h.1, fun g v h0 d ok => ?_⟩, Infinitesimal.orbit⟩
    obtain ⟨D,M⟩ := tuneGL tariff hx
    have q := (M.asFormula tariff).rate h0 d ok
    exact ⟨_,rate_le_of_tilt q (orbit_tilt_path h h0 d),q⟩
  suCap_iff hx _ := by
    refine ⟨fun h => ⟨h.1, fun g v h0 d ok => ?_⟩, Infinitesimal.suCap⟩
    obtain ⟨D,M⟩ := tuneSU tariff hx
    have q := (M.asFormula tariff).rate h0 d ok
    exact ⟨_,rate_le_of_tilt q (h.tilt_path h0 d ok),q⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
