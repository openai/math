module

public import OAI.Yamabe.Uhlenbeck.AugmentedDefs
public import OAI.Yamabe.Monopole.Pullback
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Monopole.ConfigurationJoin
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Monopole.EquationLocal
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Monopole.OperatorNaturality
import OAI.Yamabe.Monopole.EquationPullback
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Monopole.EquationRegular
import OAI.Yamabe.Manifolds.Bundle.LocalAgreement
import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.LaplacianLinearity
import OAI.Yamabe.Manifolds.LaplacianLocality
import OAI.Yamabe.Manifolds.LaplacianPullback
import OAI.Yamabe.Manifolds.LaplacianParallel
import OAI.Yamabe.Manifolds.LaplacianRegularity
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Bundle.NonlinearMaps

namespace OAI

/-!
Regularity and transformations of the augmented monopole equation.
-/

public section
noncomputable section

set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

namespace Yamabe.Uhlenbeck
open Monopole Manifolds Set

open scoped Topology
open Filter

namespace AugmentedEquation

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [RegularModel Y ⊤]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

variable {ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)}

section

variable {q : AugmentedEquation X W} {B B' : Bundle X SpinGaugeGroup} {P : Bundle X SO4}
  {z z' : Configuration X} {y y' : X → W} {s s' : Set X}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem RegularBackgroundOn.mono (hq : q.RegularBackgroundOn P ρ s) (hs' : IsOpen s')
    (hs : s' ⊆ s) : q.RegularBackgroundOn P ρ s' := by
  have hsolder := hq.equation.solder.mono hs
  refine ⟨⟨hsolder, ?_, hq.equation.prescription.mono hs⟩, hq.add.mono hs⟩
  intro x hx
  rw [Bundle.smoothConnectionWithin_of_mem_nhds (hs'.mem_nhds hx),
      ← Bundle.smoothConnectionWithin_of_mem_nhds (mem_of_superset (hs'.mem_nhds hx) hs)]
  exact hq.equation.alpha x (hs hx)

omit [FiniteDimensional ℝ E] in
theorem Solves.mono (hz : q.Solves B ρ z y s) (hs' : IsOpen s') (hs : s' ⊆ s) :
    q.Solves B ρ z y s' := by
  refine ⟨hz.b.mono hs, ?_, hz.aux.mono hs, fun x hx => hz.zero x (hs hx)⟩
  intro x hx
  rw [Bundle.smoothConfigWithin_iff_smoothConfigAt (hs'.mem_nhds hx)]
  exact hz.conf.smoothConfigAt (mem_of_superset (hs'.mem_nhds hx) hs)

omit [FiniteDimensional ℝ W] in
private theorem smoothMetricOn_of_regularBackground (hs : IsOpen s) (hB : B.RegularOn ⊤ s)
    (hq : q.RegularBackgroundOn B.rotationBundle ρ s) :
    q.metric.SmoothMetricOn ⊤ s :=
  hq.equation.metric (fun x hx => (hB x hx).rotationBundle) (uniqueDiffOnLeaves_of_isOpen hs)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
private theorem smoothCoupledConnectionOn (hs : IsOpen s) (hB : B.RegularOn ⊤ s)
    (hq : q.RegularBackgroundOn B.rotationBundle ρ s) (hz : B.SmoothConfigOn ⊤ z s) :
    B.SmoothConnectionOn ⊤ (q.conn z.A) s :=
  fun x hx =>
    (hq.equation.alpha x hx).joinConn (hz.A x hx) hx (uniqueDiffOnLeaves_of_isOpen hs) ((hB x hx).of_le le_top)

omit [FiniteDimensional ℝ E] in
private theorem smoothAssociatedConnectionOn (hs : IsOpen s) (hB : B.RegularOn ⊤ s)
    (hq : q.RegularBackgroundOn B.rotationBundle ρ s) (hz : B.SmoothConfigOn ⊤ z s) :
    (B.push ρ).SmoothConnectionOn ⊤ (Connection.push ρ (q.conn z.A)) s :=
  fun x hx =>
    (smoothCoupledConnectionOn hs hB hq hz x hx).push ρ hx (uniqueDiffOnLeaves_of_isOpen hs) ((hB x hx).of_le le_top)

omit [FiniteDimensional ℝ W] in
private theorem vw_prod {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {σ : SpinGaugeGroup →G (V ≃L[ℝ] V)} {v : X → V} {x : X}
    (hv : (B.push σ).SmoothSectionWithin ⊤ v s x) (hy : (B.push ρ).SmoothSectionWithin ⊤ y s x) :
    (B.push (σ.prodGL ρ)).SmoothSectionWithin ⊤ (fun x => (v x, y x)) s x := by
  rw [show B.push (σ.prodGL ρ) = (B.push σ).sum (B.push ρ) from rfl]
  exact hv.prodMk hy

/-- Residual smoothness. -/
theorem vo_res (hs : IsOpen s) (hB : B.RegularOn ⊤ s)
    (hq : q.RegularBackgroundOn B.rotationBundle ρ s)
    (hz : B.SmoothConfigOn ⊤ z s) (hy : (B.push ρ).SmoothSectionOn ⊤ y s) :
    (B.push (target ρ)).SmoothSectionOn ⊤ (q.res B ρ z y) s := by
  intro x hx
  have hu := uniqueDiffOnLeaves_of_isOpen hs
  have ho : B.equationTarget.SmoothSectionWithin ⊤ (q.toEquation.operator B z) s x :=
    (hq.equation.vw_operatorWithin (n := ⊤) hx hu hB (hz x hx)).congr_of_mem
      (fun t ht => (Equation.operatorWithin_eq_operator (hs.mem_nhds ht)).symm) hx
  have hl : (B.push ρ).SmoothSectionWithin ⊤ ((B.push ρ).laplacian q.metric
      (Connection.push ρ (q.conn z.A)) y) s x := by
    have hg := smoothMetricOn_of_regularBackground hs hB hq
    have hc := smoothAssociatedConnectionOn hs hB hq hz
    exact ((hy x hx).laplacian (n := ⊤) hu hx ((hB x hx).push ρ) (hg x hx)
      (hc x hx)).congr_of_mem (fun t ht => (Bundle.laplacianWithin_of_mem (hs.mem_nhds ht)).symm) hx

  rw [Bundle.equationTarget_eq_push] at ho
  have hv := hz.v x hx
  unfold Bundle.positiveSpinors at hv
  have hv' := vw_prod hv (hy x hx)
  have ha := (hq.add.smooth_comb x hx).apply hv'
  exact (vw_prod ho hl).sub ha

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] in
/-- Frame changes preserve validity. -/
theorem RegularBackgroundOn.frame (hq : q.RegularBackgroundOn P ρ s) (hs : IsOpen s)
    {Q : Bundle X SO4}
    (hP : P.RegularOn ⊤ s) (hQ : Q.RegularOn ⊤ s)
    {u : X → SO4} (hu : P.SmoothBundleMapOn Q ⊤ u s) : (q.frame P Q ρ u).RegularBackgroundOn Q ρ s := by
  exact ⟨hq.equation.frame hs hP hQ hu, hq.add.rotate hu⟩

/-- Change of frame and gauge. -/
theorem Solves.frame (hz : q.Solves B ρ z y s) (hs : IsOpen s)
    (hq : q.RegularBackgroundOn B.rotationBundle ρ s) (hB' : B'.RegularOn ⊤ s)
    {k : X → SpinGaugeGroup} (hk : B.SmoothBundleMapOn B' ⊤ k s) :
    (q.frame B.rotationBundle B'.rotationBundle ρ (SpinGaugeGroup.rot ∘ k)).Solves B' ρ
      (B.act B' k z) (fun x ↦ ρ (k x) (y x)) s := by
  refine ⟨hB', hz.conf.act hs hz.b hB' hk, ?_, ?_⟩
  · exact fun x hx => ((hk x hx).push ρ).cle_apply (hz.aux x hx)
  intro x hx
  have hn := hs.mem_nhds hx
  have hb := (hz.b x hx).regularAt hn
  have hb' := (hB' x hx).regularAt hn
  have ha := hk.smoothBundleMapAt hn
  let q' := q.frame B.rotationBundle B'.rotationBundle ρ (SpinGaugeGroup.rot ∘ k)

  -- Transform both sides separately.
  have eg : q'.metric = q.metric := Equation.metric_frameW
  have h := hz.zero x hx
  rw [res, sub_eq_zero] at h ⊢
  refine Eq.trans ?_ ((congrArg (target ρ (k x)) h).trans ?_)
  · change (_, (B'.push ρ).laplacian q'.metric _ _ _) = _
    rw [eg]
    refine Prod.ext ?_ ?_
    · exact Equation.operator_frame_apply (hq.equation.prescription.eqv x hx) (hb.of_le le_top) (hb'.of_le le_top)
        (ha.of_le le_top) (((hz.conf x hx).of_le le_top).smoothConfigAt hn)

    -- The coupled connection is gauge-covariant here.
    have ec : q'.conn (B.act B' k z).A =ᶠ[𝓝 x] B.gaugeWithin B' k (q.conn z.A) univ := by
      filter_upwards [hn] with t ht
      exact (Bundle.gaugeWithin_joinConn (mem_univ t) uniqueDiffOnLeaves_univ
        ((hk.smoothBundleMapAt (hs.mem_nhds ht)).of_le le_top) q.rotationConnection z.A).symm
    have ec' : Connection.push ρ (q'.conn (B.act B' k z).A) =ᶠ[𝓝 x]
        Connection.push ρ (B.gaugeWithin B' k (q.conn z.A) univ) := by
      filter_upwards [ec] with t ht
      unfold Connection.push
      rw [ht]

    refine (Bundle.laplacian_congr .rfl ec' .rfl).trans ?_
    refine Bundle.laplacianWithin_gaugeWithin uniqueDiffOnLeaves_univ (mem_univ x) (hb.of_le le_top)
      (hb'.of_le le_top) ?_ (ha.of_le le_top) ((hz.aux.smoothSectionAt hn).of_le le_top)
    exact (Bundle.smoothConnectionWithin_of_mem_nhds hn).mp ((smoothCoupledConnectionOn hs hz.b hq hz.conf x hx).of_le le_top)
  · exact ((hq.add.eqv x hx).rotate_apply (k x) (z.v x, y x)).symm

/-- Pure gauge change (the equation itself does not transform). -/
theorem Solves.act (hz : q.Solves B ρ z y s) (hs : IsOpen s)
    (hq : q.RegularBackgroundOn B.rotationBundle ρ s) (hB' : B'.RegularOn ⊤ s)
    (hrot : B'.rotationBundle = B.rotationBundle)
    {k : X → SpinGaugeGroup} (hk : B.SmoothBundleMapOn B' ⊤ k s) (hv : ∀ x, SpinGaugeGroup.rot (k x) = 1) :
    q.Solves B' ρ (B.act B' k z) (fun x ↦ ρ (k x) (y x)) s := by
  have e : q.frame B.rotationBundle B'.rotationBundle ρ (SpinGaugeGroup.rot ∘ k) = q := by
    rw [hrot, show SpinGaugeGroup.rot ∘ k = 1 from funext hv]
    exact ext (Equation.frame_one _ _) (funext fun _ => Prescription.rotate_one _ _ _)
  exact e ▸ hz.frame hs hq hB' hk

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] in
private theorem lap_agron
    {L L' : VectorBundle X W} {g : Riemannian X} {A A' : VectorConnection X W}
    (hs : IsOpen s) (h : L.AgreesOn L' s) (hA : EqOn A A' s)
    (hy : EqOn y y' s) {x : X} (hx : x ∈ s) :
    L.laplacian g A y x = L'.laplacian g A' y' x := by
  rw [← Bundle.laplacianWithin_of_mem (hs.mem_nhds hx), ← Bundle.laplacianWithin_of_mem (hs.mem_nhds hx)]
  trans L'.laplacianWithin g A y s x
  · unfold Bundle.laplacianWithin Bundle.covariantDivergenceWithin Bundle.derivativeOneFormWithin
    refine congrArg _ ((Bundle.AgreesWithin.hom .rfl (h x hx)).covariantDerivativeWithin_congr rfl ?_)
    rw [insert_eq_of_mem hx]
    exact eventually_mem_nhdsWithin.mono fun t ht => (h t ht).covariantDerivativeWithin
  · exact Bundle.laplacianWithin_congr hx .rfl
      (eventually_mem_nhdsWithin.mono fun _ ht => hA ht)
      (eventually_mem_nhdsWithin.mono fun _ ht => hy ht)

omit [FiniteDimensional ℝ E] in
/-- Transfer to data agreeing on the open set. -/
theorem Solves.congr (hz : q.Solves B ρ z y s) (hs : IsOpen s)
    (_hq : q.RegularBackgroundOn B.rotationBundle ρ s)
    (_hrot : B'.rotationBundle = B.rotationBundle)
    (hfr : ∀ x ∈ s, EqOn (B'.frame x) (B.frame x) s)
    (hz' : EqOn z' z s) (hy' : EqOn y' y s) :
    q.Solves B' ρ z' y' s := by
  have hag : B.AgreesOn B' s := by
    rw [Bundle.agreesOn_iff]
    intro x hx
    exact eventually_mem_nhdsWithin.mono fun _ ht => (hfr x hx ht).symm
  refine ⟨hag.regularOn hz.b, ?_, ?_, ?_⟩
  · have hc := hz.conf.congr hz'
    exact .mk ((hag.push SpinGaugeGroup.adj).smoothConnectionOn hc.A) ((hag.push SpinGaugeGroup.pos).smoothSectionOn hc.v)
  · exact (hag.push ρ).smoothSectionOn (hz.aux.congr fun _ hx => hy' hx)
  intro x hx
  rw [← hz.zero x hx]
  unfold res
  refine congrArg₂ _ (Prod.ext ?_ ?_) (congrArg _ (Prod.ext (congrArg Prod.snd (hz' hx)) (hy' hx)))
  · dsimp only
    rw [← Equation.operatorWithin_eq_operator (hs.mem_nhds hx), ← Equation.operatorWithin_eq_operator (hs.mem_nhds hx),
        ← (hag x hx).opW hx]
    exact Equation.operatorWithin_congr hx .rfl rfl rfl rfl (eventually_mem_nhdsWithin.mono fun _ ht => hz' ht)
  · refine lap_agron hs (hag.symm.push ρ) ?_ hy' hx
    intro t ht
    simp only [Connection.push, Equation.conn, joinConn, Configuration.A, hz' ht]

/-- An equation holding on a dense set holds everywhere. -/
theorem solves_of_dense (hs : IsOpen s)
    (hB : B.RegularOn ⊤ s) (hq : q.RegularBackgroundOn B.rotationBundle ρ s)
    (hz : B.SmoothConfigOn ⊤ z s) (hy : (B.push ρ).SmoothSectionOn ⊤ y s)
    (hd : s ⊆ closure s') (h : ∀ x ∈ s', q.res B ρ z y x = 0) :
    q.Solves B ρ z y s := by
  refine ⟨hB, hz, hy, fun x hx => ?_⟩
  have hc := ((vo_res hs hB hq hz hy).smoothSectionAt (hs.mem_nhds hx)).smoothAt.continuousAt
  apply ((B.push (target ρ)).frame x x).symm.injective
  rw [map_zero]
  apply tendsto_nhds_unique_of_frequently_eq hc tendsto_const_nhds
  exact (mem_closure_iff_frequently.mp (hd hx)).mono fun t ht => by rw [h t ht, map_zero]

end

section

variable {q : Equation X} {s : Set X} {z : Configuration X}
  {B : Bundle X SpinGaugeGroup}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem goodOn_plain (_hs : IsOpen s) {P : Bundle X SO4} (_hP : P.RegularOn ⊤ s)
    (hq : q.RegularBackgroundOn P s) :
    (plain q).RegularBackgroundOn P (SmoothGroupHom.trivialGL _ _) s := by
  exact ⟨hq, Prescription.SmoothEquivariantOn.zero⟩

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem solves_plain (_hs : IsOpen s) (hB : B.RegularOn ⊤ s)
    (_hq : q.RegularBackgroundOn B.rotationBundle s) (hz : B.SmoothConfigOn ⊤ z s)
    (h : ∀ x ∈ s, q.operator B z x = 0) :
    (plain q).Solves B (SmoothGroupHom.trivialGL _ _) z 0 s := by
  refine ⟨hB, hz, Bundle.smoothSectionOn_zero, fun x hx => ?_⟩
  rw [res, plain, sub_eq_zero]
  exact Prod.ext (h x hx) Bundle.laplacianWithin_zero

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem Solves.zero_plain {y : X → ℝ}
    (hz : (plain q).Solves B (SmoothGroupHom.trivialGL _ _) z y s) :
    ∀ x ∈ s, q.operator B z x = 0 := by
  intro x hx
  have he := hz.zero x hx
  rw [res, sub_eq_zero] at he
  exact congrArg Prod.fst he

end

section

variable {q : AugmentedEquation Y W} {P : Bundle Y SO4}
  {B : Bundle Y SpinGaugeGroup} {z : Configuration Y} {y : Y → W}
  {f : X → Y} {s : Set X} {t : Set Y}

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ F] in
theorem RegularBackgroundOn.pull (hq : q.RegularBackgroundOn P ρ t) (hs : IsOpen s)
    (ht : IsOpen t)
    (hP : P.RegularOn ⊤ t) (hf : SmoothOn ⊤ f s) (hm : MapsTo f s t)
    (hd : ∀ x ∈ s, (Manifolds.diff f x).IsInvertible) :
    (q.pull f).RegularBackgroundOn (P.pull f) ρ s := by
  exact ⟨hq.equation.pull hs ht hf hm hd hP, hq.add.comp hf hm⟩

theorem res_pull (hs : IsOpen s) (ht : IsOpen t)
    (hB : B.RegularOn ⊤ t) (hq : q.RegularBackgroundOn B.rotationBundle ρ t)
    (hz : B.SmoothConfigOn ⊤ z t) (hy : (B.push ρ).SmoothSectionOn ⊤ y t)
    (hf : SmoothOn ⊤ f s) (hm : MapsTo f s t)
    (hd : ∀ x ∈ s, (Manifolds.diff f x).IsInvertible)
    {x : X} (hx : x ∈ s) :
    (q.pull f).res (B.pull f) ρ (z.pull f) (y ∘ f) x =
      q.res B ρ z y (f x) := by
  have hsx := hs.mem_nhds hx
  have hy₀ := hm hx
  have ht₀ := ht.mem_nhds hy₀
  have hb := (hB _ hy₀).regularAt ht₀
  have hf₂ : SmoothAt 2 f x := (hf.smoothAt hsx).of_le le_top

  unfold res
  refine congrArg₂ (· - ·) (congrArg₂ Prod.mk ?_ ?_) rfl
  · exact Equation.operator_pull_apply hf₂ (hd x hx) (hb.of_le le_top)
      (((hz _ hy₀).of_le le_top).smoothConfigAt ht₀)

  have ep : (q.pull f).conn (z.pull f).A = Connection.pullWithin f univ (q.conn z.A) :=
    Equation.conn_pullW
  have eg : (q.pull f).metric = Riemannian.pullWithin f univ q.metric := Equation.metric_pullW
  have hg := (smoothMetricOn_of_regularBackground ht hB hq _ hy₀).smoothFiberMetricAt ht₀
  rw [ep, eg, ← Connection.pullWithin_push, show (B.pull f).push ρ = (B.push ρ).pull f from rfl]
  refine Bundle.laplacianWithin_pull uniqueDiffOnLeaves_univ (mem_univ x) uniqueDiffOnLeaves_univ hf₂ (Eventually.of_forall fun _ => trivial)
    (hg.of_le le_top) ?_ ((hb.push ρ).of_le le_top) ?_ ((hy.smoothSectionAt ht₀).of_le le_top)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hsx] with t ht'
    exact IsGramIso.of_pull _ (hd t ht')
  · exact (Bundle.smoothConnectionWithin_of_mem_nhds ht₀).mp ((smoothAssociatedConnectionOn ht hB hq hz _ hy₀).of_le le_top)

theorem Solves.pull (hz : q.Solves B ρ z y t)
    (hs : IsOpen s) (ht : IsOpen t) (hq : q.RegularBackgroundOn B.rotationBundle ρ t)
    (hf : SmoothOn ⊤ f s) (hm : MapsTo f s t)
    (hd : ∀ x ∈ s, (Manifolds.diff f x).IsInvertible) :
    (q.pull f).Solves (B.pull f) ρ (z.pull f) (y ∘ f) s := by
  refine ⟨hz.b.pull hf hm, hz.conf.pull hs ht hf hm (hz.b.of_le le_top), ?_, ?_⟩
  · rw [show (B.pull f).push ρ = (B.push ρ).pull f from rfl]
    exact hz.aux.pull hf hm
  intro x hx
  exact (res_pull hs ht hz.b hq hz.conf hz.aux hf hm hd hx).trans (hz.zero _ (hm hx))

end

section

variable {L : Type} [TopologicalSpace L] {q : AugmentedEquation (Param L × X) W}
  {s : Set (Param L × X)} {B : Bundle (Param L × X) SpinGaugeGroup}
  {z : Configuration (Param L × X)} {y : Param L × X → W}

omit [FiniteDimensional ℝ E] in
private theorem diff_slice (p : Param L) (x : X) :
    diffWithin (Prod.mk p) univ x = .id ℝ E :=
  (diffWithin_paramMk (fun _ => p) id _ _).trans (diff_id _)

omit [FiniteDimensional ℝ E] in
private theorem config_slice (p : Param L) :
    z.pull (Prod.mk p) = z ∘ Prod.mk p := by
  funext x
  refine Prod.ext ?_ rfl
  change z.A (p, x) ∘L diffWithin (Prod.mk p) univ x = _
  rw [diff_slice]; rfl

omit [FiniteDimensional ℝ E] in
private theorem inv_slice {p : Param L} :
    ∀ x ∈ Prod.mk p ⁻¹' s, (Manifolds.diff (Prod.mk p) x).IsInvertible := by
  intro x hx
  rw [Manifolds.diff, diff_slice]
  exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩

private theorem so_slice {p : Param L} : SmoothOn ⊤ (Prod.mk p) (Prod.mk p ⁻¹' s) :=
  smoothOn_const.prodMk smoothOn_id

omit [Space X] in
private theorem open_slice (hs : IsOpen s) {p : Param L} : IsOpen (Prod.mk p ⁻¹' s) :=
  hs.preimage (continuous_const.prodMk continuous_id)

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [FiniteDimensional ℝ
    E] in
theorem pull_slice (q : AugmentedEquation (Param L × X) W) (p : Param L) :
    q.pull (Prod.mk p) = q.slice p := by
  refine ext (Equation.ext ?_ ?_ rfl) rfl
  · funext x
    change q.toEquation.solderForm (p, x) ∘L diffWithin (Prod.mk p) univ x = _
    rw [diff_slice]; rfl
  · funext x
    change q.toEquation.rotationConnection (p, x) ∘L diffWithin (Prod.mk p) univ x = _
    rw [diff_slice]; rfl

omit [FiniteDimensional ℝ W] in
theorem RegularBackgroundOn.slice {P : Bundle (Param L × X) SO4}
    (hq : q.RegularBackgroundOn P ρ s) (hs : IsOpen s) (hP : P.RegularOn ⊤ s)
    (p : Param L) :
    (q.slice p).RegularBackgroundOn (P.pull (Prod.mk p)) ρ ((Prod.mk p) ⁻¹' s) := by
  rw [← pull_slice]
  exact hq.pull (open_slice hs) hs hP so_slice (mapsTo_preimage _ _) inv_slice

theorem res_slice (hs : IsOpen s)
    (hB : B.RegularOn ⊤ s) (hq : q.RegularBackgroundOn B.rotationBundle ρ s)
    (hz : B.SmoothConfigOn ⊤ z s) (hy : (B.push ρ).SmoothSectionOn ⊤ y s)
    {p : Param L} {x : X} (hx : (p,x) ∈ s) :
    (q.slice p).res (B.pull (Prod.mk p)) ρ (z ∘ (Prod.mk p)) (y ∘ (Prod.mk p)) x =
      q.res B ρ z y (p,x) := by
  rw [← pull_slice, ← config_slice]
  exact res_pull (open_slice hs) hs hB hq hz hy so_slice (mapsTo_preimage _ _) inv_slice hx

theorem Solves.slice (hz : q.Solves B ρ z y s)
    (hs : IsOpen s) (hq : q.RegularBackgroundOn B.rotationBundle ρ s) (p : Param L) :
    (q.slice p).Solves (B.pull (Prod.mk p)) ρ (z ∘ (Prod.mk p)) (y ∘ (Prod.mk p)) ((Prod.mk p) ⁻¹' s) := by
  rw [← pull_slice, ← config_slice]
  exact hz.pull (open_slice hs) hs hq so_slice (mapsTo_preimage _ _) inv_slice

end

end AugmentedEquation
end Yamabe.Uhlenbeck

end

end

end OAI
