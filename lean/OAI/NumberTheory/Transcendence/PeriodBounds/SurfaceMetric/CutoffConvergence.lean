module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.RadialCutoffProof
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.WeightedArea
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatLocalDensities

/-!
# Cost convergence on the cutoff approximants

§C.10 of *Arithmetic estimates*. Main step of passage between open surfaces (with
finite-depth-energy fields) and compactifications. Convergence
needn't assume equivariance of the approximants. Work on the finite
unramified cover with cost densities. The approximant measure
there is bounded uniformly by the upstairs lift of twice the
polynomial measure from the uniform local Lipschitz bound
(in downstairs units). Thus tight. On every compact set this
measure eventually agrees with the cost measure of the original
field (MeshCosts locality, via Heat). Account for the cap punctures
and the degree to read off the result.

Including adaptations (a few lines) from PeriodBounds.SurfaceEnergy.CoverCosts.EnergyComparison,
PeriodBounds.SurfaceEnergy.CoverCosts.CompactSurfaces, PeriodBounds.HodgeBounds.HoleCost.DepositProof.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped ENNReal

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT

universe u

private theorem tight_mass {T : Type} [MeasurableSpace T]
    {μ : ℕ → Measure T} {ν d : Measure T} [IsFiniteMeasure d]
    (hb : ∀ n, μ n ≤ d) {K : ℕ → Set T} (hm : Monotone K) (hs : ∀ k, MeasurableSet (K k))
    (he : ⋃ k, K k = univ) (ha : ∀ k, ∀ᶠ n in atTop, μ n (K k) = ν (K k)) :
    Tendsto (fun n => μ n univ) atTop (𝓝 (ν univ)) := by
  have h := tendsto_measure_iUnion_atTop (μ := ν) hm
  rw [he] at h
  apply tendsto_order.mpr
  constructor
  · intro a hlt
    obtain ⟨k,hk⟩ := (h.eventually (lt_mem_nhds hlt)).exists
    filter_upwards [ha k] with n hn
    exact lt_of_lt_of_le hk (hn.symm.trans_le (measure_mono (subset_univ _)))
  · intro a hlt
    have g := tendsto_measure_iInter_atTop (μ := d)
      (fun k => (hs k).compl.nullMeasurableSet)
      (fun _ _ h => compl_subset_compl.mpr (hm h)) ⟨0, measure_ne_top _ _⟩
    rw [← compl_iUnion, he, compl_univ, measure_empty] at g
    obtain ⟨k,hk⟩ := ((h.add g).eventually (gt_mem_nhds ((add_zero _).trans_lt hlt))).exists
    filter_upwards [ha k] with n hn
    rw [← measure_add_measure_compl (hs k), hn]
    exact lt_of_le_of_lt (add_le_add le_rfl (hb n _)) hk

-- Same move as CoverCosts.GlassProof mass scaling line, now for
-- arbitrary dye (both cost and dominating) and degree only a.e.
variable {U S : Type}
    [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {p : U → S}

private theorem loaded [T1Space S]
    {T : Type}
    [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    [T1Space T] {q : U → T} {b : T → S} {D : Dye U} {μ : Measure S}
    (hq : IsLocalHomeomorph q) (hs : Function.Surjective q)
    (hb : IsLocalHomeomorph b) (he : p = b ∘ q)
    (h : D.LocalMeasureDensity p μ)
    {m : ℕ} (hm : ∀ᵐ x ∂μ, (b ⁻¹' {x}).encard = m) :
    ∃ ν : Measure T, D.LocalMeasureDensity q ν ∧ ν univ = m * μ univ := by
  have k := h.lift hq hb he
  refine ⟨_, k, ?_⟩
  simpa [Measure.map_apply hb.continuous.measurable MeasurableSet.univ] using
    congrArg (fun ν => ν univ) (k.map_degree h hq hs hb he hm)

variable [ChartedSpace ℂ S] [IsSurface S]

namespace Roof

variable (r : Roof p)

private theorem from_base [MeasurableSpace r.T] [BorelSpace r.T] [Hull]
    {D : Dye U} {μ : Measure S} (h : D.LocalMeasureDensity p μ) :
    ∃ ν : Measure r.T, D.LocalMeasureDensity r.q ν ∧ ν univ = Nat.card (deck r.b) * μ univ := by
  have := r.b_reg.base_connected
  refine loaded r.q_reg.cover.isLocalHomeomorph r.q_reg.surj
    r.b_reg.cover.isLocalHomeomorph (funext r.comm).symm h
    (Eventually.of_forall fun x => ?_)
  -- As DepositProof (card_deck too as Deliver).
  rw [← (r.b_finite x).cast_ncard_eq, Hull.ncard_cover r.b_reg.cover,
    Hull.card_deck r.b_reg]

variable {X : Type u} [MetricSpace X] [Space X] [WSpace X] {B : Form X}

omit [IsSurface S] [MeasurableSpace S] [BorelSpace S] in
private theorem from_cap [MeasurableSpace r.T] [BorelSpace r.T]
    (hB : B.Valid) (hb : MeshCosts.Bills B) {F : r.cap.X → X} (hl : Lip F) :
    ∃ ν : Measure r.T, (pasteDye B.cost (F ∘ r.cap.ι ∘ r.q)).LocalMeasureDensity r.q ν ∧
      ν univ = cost F := by
  borelize r.cap.X
  let μ := B.bill id F
  have hμ := (hb.hasPasteId hl).1.tints
  have : NullSingletonClass μ := hμ.nullSingleton Function.surjective_id
  have hq := r.q_reg.cover.isLocalHomeomorph
  have hi := r.cap.embed.isLocalHomeomorph
  have tint : (pasteDye B.cost (F ∘ r.cap.ι ∘ r.q)).LocalMeasureDensity (r.cap.ι ∘ r.q) μ := by
    -- Literal tiles, as Glass.descend
    have he : Hol (r.cap.ι ∘ r.q) := fun _ => (r.cap.hol _).comp _ (r.q_hol _)
    refine hμ.pull (hi.comp hq) he rfl (fun c d he' _ => Eventually.of_forall fun z => ?_)
    simp [pasteDye, he', Function.comp_assoc]
  rw [← hB.closed F hl]
  have one : ∀ᵐ x ∂μ, (r.cap.ι ⁻¹' {x}).encard = ((1:ℕ):ℕ∞) := by
    -- Singleton fibers as PeriodBounds.SurfaceEnergy.CoverCosts.CompactSurfaces capCost (there cofinite).
    filter_upwards [show range r.cap.ι ∈ ae μ from r.cap.finite.measure_zero μ]
    rintro _ ⟨x,rfl⟩
    rw [show r.cap.ι ⁻¹' {r.cap.ι x} = {x} from Set.ext fun _ => r.cap.embed.injective.eq_iff]
    simp
  simpa using loaded hq r.q_reg.surj hi rfl tint one

variable {g : ConformalMetric S}

section

variable [MeasurableSpace r.T] [BorelSpace r.T]

omit [Space X] [WSpace X] in
private theorem chest [Hull] [Lub] (hc : Coast g p)
    (hb : MeshCosts.Bills B) (d : Depth S) :
    ∃ N : Measure r.T, IsFiniteMeasure N ∧
      ∀ (f : U → X), d.Span g p f →
      ∀ μ, (pasteDye B.cost f).LocalMeasureDensity r.q μ → μ ≤ N := by
  have := hc.reg.base_connected
  have hp := hc.reg.cover.isLocalHomeomorph
  obtain ⟨N, hN, eN⟩ := r.from_base ((d.silver_tints g hc.hol hp).smul (k := 2) (by simp))
  refine ⟨N, ⟨?_⟩, fun f hf μ hμ =>
    hμ.mono hN r.q_reg.cover.isLocalHomeomorph r.q_reg.surj (fun c => ?_)⟩
  · have := (Lub.sound hc).wallet d
    rw [eN, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp) (measure_lt_top ..))
  · have hl := (lip_iff_tension g hc.hol hp).mpr (fun x => ⟨_, hf x⟩)
    filter_upwards [cost_le hb hl c, hf.dirichlet_le hc.hol hp c] with z hz k
    exact hz.trans (mul_le_mul_of_nonneg_left k zero_le)

end

variable [CompleteSpace X] [Hull] [Lub] [MeshCosts.Wash.{u}]

lemma cost_bound [Nonempty X] (hc : Coast g p) (hB : B.Valid) (d : Depth S) :
    ∃ M < ∞, ∀ F : r.cap.X → X,
      Lip F → d.Span g p (F ∘ r.cap.ι ∘ r.q) → cost F ≤ M := by
  borelize r.T
  have hb := MeshCosts.Wash.bills hB.toLocal
  obtain ⟨N,_,k⟩ := r.chest hc hb d
  refine ⟨N univ, measure_lt_top .., fun F hl hf => ?_⟩
  obtain ⟨μ,hμ,e⟩ := r.from_cap hB hb hl
  exact e.symm.trans_le (k _ hf μ hμ univ)

variable [GridBounds.{u}] [Heat.Ink.{u}]

lemma land {ρ : deck p →* (X ≃ᵢ X)} {f : U → X}
    (hc : Coast g p) (hB : B.Valid) (h : ∀ γ, B.MapsTo B (ρ γ))
    (hf : Admissible g ρ f)
    {F : ℕ → r.cap.X → X} (ha : r.Approx g f F) :
    r.Land B f F := by
  borelize r.T
  have := hc.reg.connected
  have : Nonempty X := Nonempty.map f inferInstance
  have solv := GridBounds.solvent hc hf
  have hb := MeshCosts.Wash.bills hB.toLocal
  obtain ⟨ν,hν,eν⟩ := r.from_base (solv.hasBill B hB.toLocal h).tints
  choose μ hμ eμ using fun n => r.from_cap hB hb (ha.lip n)
  obtain ⟨d,hd⟩ := ha.span
  obtain ⟨N,_,k⟩ := r.chest hc hb d
  have leN (n : ℕ) := k _ (hd n) (μ n) (hμ n)
  suffices lim : Tendsto (fun n => μ n univ) atTop (𝓝 (ν univ)) by
    simp_rw [eμ, eν] at lim
    refine ⟨fun n => (eμ n).symm.trans_lt
      (lt_of_le_of_lt (leN n _) (measure_lt_top ..)), lim, ?_⟩
    have := solv.bill B hB.toLocal h
    simpa [Function.comp_def, Form.J] using
      (ENNReal.tendsto_toReal
        (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))).comp lim
  have := ChartedSpace.locallyCompactSpace ℂ r.T
  let K := CompactExhaustion.choice r.T
  refine tight_mass leN K.subset (fun n => (K.isCompact n).measurableSet) K.iUnion_eq (fun k => ?_)
  filter_upwards [ha.eq _ ((K.isCompact (k+1)).image r.b_reg.cover.continuous)] with n he
  let t := interior (K (k+1))
  let f' := F n ∘ r.cap.ι ∘ r.q
  have hf' : Heat.FieldOn (p := r.q) 1 t f' := by
    have hl := (lip_iff_tension g hc.hol hc.reg.cover.isLocalHomeomorph).mpr (fun x => ⟨_, hd n x⟩)
    exact ⟨fun γ x _ => congrArg (F n ∘ r.cap.ι) (γ.property x),
      fun c => (hl c).mono inter_subset_left⟩
  have eq : EqOn f' f (r.q ⁻¹' t) :=
    fun x hx => he x ⟨_,interior_subset hx,r.comm x⟩
  have onF : Heat.CostOn B r.q t f' (μ n) :=
    fun _ _ hs hm hj _ => hμ n _ hm hs hj
  have rest := (onF.congr r.q_reg isOpen_interior (Heat.ease hB.toLocal) hf' eq).unique
    r.q_reg isOpen_interior (ν := ν) (fun _ _ hs hm hj _ => hν _ hm hs hj)
  rw [← inter_eq_self_of_subset_left (K.subset_interior_succ k),
    ← Measure.restrict_apply (K.isCompact k).measurableSet,
    rest, Measure.restrict_apply (K.isCompact k).measurableSet]

end Roof

theorem Nets.of_prerequisites [Hull] [Lub] [MeshCosts.Wash.{u}] [GridBounds.{u}]
    [Heat.Ink.{u}] [Radial.{u}] : Nets.{u} where
  find hc hf r hk := r.find hc hf hk
  land hc hB h hf _ ha := Roof.land _ hc hB h hf ha

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
