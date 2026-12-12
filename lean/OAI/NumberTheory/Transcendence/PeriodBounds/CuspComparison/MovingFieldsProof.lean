module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.MovingFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CutoffTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SurfaceMeasures
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.CostBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.EnergyLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.BundleGrade
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Trivialization
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ChordRegularity
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.DilationCost
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.BlendProof
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.EnergyRules
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MeasureComparison


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT
open Filter Set MeasureTheory
open scoped unitInterval NNReal ENNReal Topology

variable {X : Type 1} [MetricSpace X] [Space X] [CompleteSpace X]
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]

variable [WSpace X] [DiskSpace X] [PureSpace X] [Nonempty X]

private lemma slew [CompactSpace S] [FieldRecovery.SurfaceCosts.{1}] [FieldRecovery.ExistenceOfSamples.{1}]
    (f : S → X) (hf : Hold f) (v : Ray X) (t : ℝ≥0) :
    Slide f v t := by
  let frac (T : ℝ≥0) : I := Set.projIcc 0 1 zero_le_one ((t : ℝ) / T)
  have chord (T) : LipschitzWith 1 (roll v t T) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul]
    exact (dist_chord_le ..).trans (by
      rw [dist_self, mul_zero, add_zero]
      exact mul_le_of_le_one_left dist_nonneg (sub_le_self _ (frac T).2.1))
  have contraction : LipschitzWith 1 (v.flow t) :=
    .of_dist_le_mul fun x y => by simpa using v.dist_flow_le t x y
  have uniform (K : Set X) (hc : IsCompact K) :
      TendstoUniformlyOn (roll v t) (v.flow t) atTop K := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    obtain ⟨C,hC⟩ := hc.bddAbove_image (f := fun x => dist (v 0) x) (by fun_prop)
    have van : Tendsto (fun T : ℝ≥0 => (t : ℝ) / T * C) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop (a := (t:ℝ)) (NNReal.tendsto_coe_atTop.mpr tendsto_id)).mul_const C
    filter_upwards [van.eventually (gt_mem_nhds hε), eventually_gt_atTop t] with T hs ht x hx
    have p : 0 < (T:ℝ) := NNReal.coe_pos.mpr (lt_of_le_of_lt t.2 ht)
    have eq : (frac T : ℝ) = (t : ℝ) / T := by
      simp [frac, Set.projIcc_of_mem _ (show (t:ℝ) / T ∈ unitInterval from
        ⟨by positivity,(div_le_one p).mpr (by exact_mod_cast ht.le)⟩)]
    rw [dist_comm]
    refine (Flow.chord_dist v x T t (frac T) (by rw [eq]; field_simp)).trans_lt ?_
    exact (mul_le_mul_of_nonneg_left (hC (mem_image_of_mem _ hx)) (frac T).2.1).trans_lt
      (by rw [eq]; exact hs)
  have field : TendstoUniformly (fun T => roll v t T ∘ f) (v.flow t ∘ f) atTop := by
    intro V hV
    filter_upwards [uniform (range f) (isCompact_range hf.continuous) V hV] with T h x
    exact h (f x) (mem_range_self _)
  refine ⟨chord, contraction, uniform, field, hf.thenLocal contraction.locallyLipschitz, ?_⟩
  let g : C(S,X) := ⟨_,contraction.continuous.comp hf.continuous⟩
  let h (T) : C(S,X) := ⟨_,(chord T).continuous.comp hf.continuous⟩
  have lim : Tendsto h atTop (𝓝 g) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr field
  change g ∈ {k : C(S,X) | cost k ≤ cost f}
  refine (FieldRecovery.ExistenceOfSamples.lsc.isClosed_preimage _).mem_of_tendsto lim (Eventually.of_forall fun T => ?_)
  refine (FieldRecovery.SurfaceCosts.temper.convex hf (.frozen (v T)) (frac T)).trans ?_
  rw [FieldRecovery.SurfaceCosts.temper.const, mul_zero, add_zero]
  exact mul_le_of_le_one_left bot_le
    (ENNReal.ofReal_le_one.mpr (sub_le_self _ (frac T).2.1))

section
variable {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] {p : U → S}
variable {r : Roof p} {ρ : deck p →* (X ≃ᵢ X)}

omit [WSpace X] [DiskSpace X] [PureSpace X] [Nonempty X] [IsSurface S] in
private lemma loaf_equivariant (l : CompactifiedDeckAction r ρ) (f : r.cap.X → X) (γ : deck r.b) (z) :
    l.symmetrize f (l.onRoof γ z) = l.onTarget γ (l.symmetrize f z) := by
  unfold CompactifiedDeckAction.symmetrize
  rw [isometry_av (l.onTarget γ).isometry]
  conv_rhs => rw [← av_equiv (Equiv.mulRight γ)]
  congr 1
  funext δ
  change l.tr _ _ _ = l.onTarget γ (l.tr f (δ * γ) z)
  simp [CompactifiedDeckAction.tr, mul_inv_rev]

omit [WSpace X] [DiskSpace X] [PureSpace X] [Nonempty X] [IsSurface S] in
private lemma loaf_rubber (l : CompactifiedDeckAction r ρ)
    (F f : r.cap.X → X) (d : ℝ) (hf : ∀ z, dist (F z) (f z) ≤ d)
    (x : U) (y : X) (C : ℝ)
    (bound : ∀ γ : deck p, dist (F (r.cap.ι (r.q (γ.val x)))) (ρ γ y) ≤ C) :
    dist (l.symmetrize f (r.cap.ι (r.q x))) y ≤ C + d := by
  let := Fintype.ofFinite (deck r.b)
  rw [← av_const (K := deck r.b) y]
  refine (dist_av ..).trans (Finset.expect_le Finset.univ_nonempty fun γ _ => ?_)
  obtain ⟨a,rfl⟩ := r.ψ_surj γ
  rw [← (l.onTarget (r.ψ a)).dist_eq]
  simp [CompactifiedDeckAction.tr, CompactifiedDeckAction.ext_ι, ← r.q_equiv, l.lift]
  rw [add_comm]
  exact (dist_triangle _ (F _) _).trans (add_le_add ((dist_comm ..).trans_le (hf _)) (bound a))

omit [IsSurface S] in
private lemma loaf_tr [FieldRecovery.Arch.{1,1}] [FieldRecovery.Course.{1}] (hw : ∀ γ, WMap (ρ γ)) (l : CompactifiedDeckAction r ρ)
    (f : r.cap.X → X) (hf : Lip f) (γ : deck r.b) :
    Lip (l.tr f γ) ∧ cost (l.tr f γ) = cost f := by
  have h := hf.comp_hol (l.hol γ)
  have iso := (l.onTarget (γ⁻¹)).isometry
  have w : WMap (l.onTarget (γ⁻¹)) := by
    obtain ⟨δ,hd⟩ := r.ψ_surj (γ⁻¹)
    rw [← hd,l.lift]
    exact hw δ
  refine ⟨h.thenLocal iso.lipschitzWith.locallyLipschitz, ?_⟩
  refine (FieldRecovery.Arch.post h.hold (fun _ => _) (IsLocallyConstant.const _) (fun _ => iso)
    (fun _ => w)).trans ?_
  rw [FieldRecovery.Course.pull (d := 1) (l.hol γ) _ hf.hold, Nat.cast_one, one_mul]
  refine .of_forall fun x => ?_
  obtain ⟨y,rfl⟩ := (l.onRoof γ).surjective x
  rw [show _ ⁻¹' {_} = {y} from Set.ext fun _ => (l.onRoof γ).injective.eq_iff]
  simp

end

-- Finite-group form of the Jensen step for symmetrization. Here
-- at sampling level, closely adapting ~12 lines from
-- StateSpace.Beta.BlendProof.average_gentle (`av_mem_pi` and `dist_av`
-- applications), itself adapting D.Lowering as noted there.
-- Cf. FieldRecovery.CostBounds.cost_convex on drip usage. Avoids passing to
-- triangulation (cf. MeshCosts.FieldJensen on Jensen for random fields).
private lemma thresh [CompactSpace S] [FieldRecovery.Stock] [FieldRecovery.ExistenceOfSamples.{1}] [Charge.{1}]
    {G : Type} [Fintype G] [Nonempty G]
    (f : G → S → X) (c : ℝ≥0∞) (hf : ∀ i, Lip (f i)) (bound : ∀ i, cost (f i) ≤ c) :
    let F := fun z => av (fun i => f i z)
    Lip F ∧ cost F ≤ c := by
  intro F
  let := FieldRecovery.reference S
  have t := FieldRecovery.tame S
  have hF : Lip F := by
    choose l hl using fun i => t.lip_iff.mp (hf i)
    obtain ⟨L,h⟩ := Finite.exists_le l
    refine t.lip_iff.mpr ⟨L,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    exact (dist_av ..).trans (Finset.expect_le Finset.univ_nonempty
      fun j _ => ((hl j).weaken (h j)).dist_le_mul x y)
  refine ⟨hF,?_⟩
  by_contra! bad
  obtain ⟨c',lo,hi⟩ := exists_between bad
  have e (a : ℝ) : ENNReal.ofReal a ≤ c' ↔ a ≤ c'.toReal := ENNReal.ofReal_le_iff_le_toReal (ne_top_of_lt hi)
  obtain ⟨A,_,_⟩ := FieldRecovery.drips t.tape
  obtain ⟨d,u,v⟩ := ((eventually_all.mpr fun i => (FieldRecovery.drip_tendsto t (hf i).hold A).eventually
    (gt_mem_nhds ((bound i).trans_lt lo))).and
    ((FieldRecovery.drip_tendsto t hF.hold A).eventually (lt_mem_nhds hi))).exists
  refine not_le.mpr v ((e _).mpr ?_)
  have p := Charge.for_fee d.legal X
  exact av_mem_pi (s := {y | fee d.P y ≤ c'.toReal}) (f := fun j => sample d.P (f j))
    (isClosed_le p.continuous continuous_const)
    (fun a ha b hb t => by
      refine (p.convex ..).trans ?_
      change fee d.P a ≤ _ at ha
      change fee d.P b ≤ _ at hb
      have h₁ := sub_nonneg.mpr t.2.2
      have h₂ := t.2.1
      linear_combination (1 - (t : ℝ)) * ha + (t : ℝ) * hb)
    (fun j => (e _).mp (u j).le)

public theorem CoverTransportLaws.of_prerequisites [Hoist] [FieldRecovery.ExistenceOfSamples.{1}] [FieldRecovery.Spray.{1}] [FieldRecovery.SurfaceCosts.{1}]
    [MeshCosts.Wash.{1}] [MeshCosts.Tablet.{1}] [Expo.FinitePricing] [Charge.{1}] [FieldRecovery.Stock]
    [FieldRecovery.Course.{1}] [FieldRecovery.Arch.{1,1}] [Beach.{1}] [GridBounds.{1}] :
    CoverTransportLaws where
  slide := slew
  massless B hB f hf _ h := by
    have := ((MeshCosts.Wash.bills hB.toLocal).hasPasteId hf).1.tints.nullSingleton
      Function.surjective_id
    exact h.measure_zero _
  pylon hc r ρ hw hk := {
    close F hF d ε hd he := by
      obtain ⟨u,l,v,c,_⟩ := FieldRecovery.Spray.recover (FieldRecovery.Crew.bot _) hF
      have ok : ∀ᶠ n in atTop, cost (u n) ≤ cost F + ENNReal.ofReal ε := by
        by_cases h : cost F = ∞
        · simp [h]
        exact c.eventually (ge_mem_nhds (ENNReal.lt_add_right h (by positivity)))
      obtain ⟨n,p,a⟩ := ((Metric.tendstoUniformly_iff.mp v d hd).and ok).exists
      exact ⟨_,l n,fun z => (p z).le,a⟩
    lifts := by
      obtain ⟨a,hal,ha⟩ := Hoist.bar r
      exact ⟨⟨a, hal, ha, r.ψ.liftOfSurjective r.ψ_surj ⟨ρ,hk⟩, by simp⟩⟩
    rubber := loaf_rubber
    split l f hf := by
      intro G h
      have t := loaf_tr hw l f hf
      let := Fintype.ofFinite (deck r.b)
      obtain ⟨g,ok⟩ := thresh (l.tr f) _ (fun i => (t i).1) (fun i => (t i).2.le)
      refine ⟨t,g,ok,loaf_equivariant l f, ?_⟩
      have e : Equivariant ρ h := by
        intro γ x
        simpa only [h, G, Function.comp_apply, CompactifiedDeckAction.ext_ι, l.lift, r.q_equiv] using
          loaf_equivariant l f (r.ψ γ) (r.cap.ι (r.q x))
      have fin : Finite ρ.range := by
        have sub : Set.range ρ ⊆ Set.range l.onTarget := by
          rintro _ ⟨γ,rfl⟩; exact ⟨_,l.lift γ⟩
        exact ((Set.finite_range _).subset sub).to_subtype
      obtain ⟨B,hB,b⟩ := Expo.invariant _ fin hw
      obtain ⟨a,k⟩ := Beach.reaches hc hB b e r G g (fun _ => rfl)
      have m : (Expo.shore _ hc).Tame ρ h := ⟨fin, hw, e, a.span⟩
      refine ⟨m, k.trans ?_⟩
      have := (GridBounds.solvent hc a).bill B hB.toLocal b
      rw [(Expo.FinitePricing.schedule _ _).eq m hB b]
      exact congrArg (_ * ·) (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp
