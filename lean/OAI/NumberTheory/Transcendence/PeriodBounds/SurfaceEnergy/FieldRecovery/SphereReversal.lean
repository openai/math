module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.OrientationDependence
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LocalVariation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PointwiseEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.EnergyRules
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ZeroForm

/-!
# DensityPrimitive of the sphere

Bubble costs under orientation reversal; use smooth coordinates
throughout. For *Arithmetic estimates* §C.1 and *p-adic Schanuel* L7967-68 (hedges).
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

open scoped ComplexConjugate

universe u

variable {X : Type u} [MetricSpace X] {c : X} {F : Globe → X}

theorem polar_involutive : Function.Involutive polar := by
  intro x
  cases x with
  | none => rfl
  | some z => exact congrArg OnePoint.some (starRingEnd_self_apply z)

theorem polar_preserves_support (x : Globe) {r : ℝ} :
    polar x ∈ Sail.land '' (closedBall 0 r) ↔ x ∈ Sail.land '' (closedBall 0 r) := by
  have h : MapsTo polar (Sail.land '' (closedBall 0 r)) (Sail.land '' (closedBall 0 r)) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨conj z, by simpa using hz, rfl⟩
  exact ⟨fun e => polar_involutive x ▸ h e,fun e => h e⟩

theorem palm {F : Globe → X}
    (hf : LocallyLipschitz (F ∘ Sail.land))
    (e : EqOn F (fun _ => c) (Sail.land '' (closedBall 0 3))ᶜ) :
    ReversalWitness c F := by
  refine ⟨?_,e⟩
  have outside : EqOn (F ∘ Sail.land) (fun _ => c)
      (Sail.land.source \ (closedBall 0 3)) := by
    intro z hz
    refine e ?_
    rintro ⟨y,hy,h⟩
    exact hz.2 (OnePoint.coe_injective h ▸ hy)
  obtain ⟨G, lip, off, m⟩ := stitch Sail.land.open_source
    (isCompact_closedBall (0 : ℂ) 3) (by simp) (t := Sail.land) (by simp)
    hf.locallyLipschitzOn outside (.frozen c) (fun _ _ => .rfl)
  have h : G = F := by
    funext x
    by_cases hx : x ∈ Sail.land '' (closedBall 0 3)
    · obtain ⟨z, hz, rfl⟩ := hx
      exact (m z hz).eq_of_nhds
    · exact (off hx).trans (e hx).symm
  exact h ▸ lip

theorem Lip.land (h : Lip F) : LocallyLipschitz (F ∘ Sail.land) :=
  locallyLipschitzOn_univ.mp (h Sail.land)

theorem ReversalWitness.flip (h : ReversalWitness c F) : ReversalWitness c (F ∘ polar) :=
  palm ((Lip.land h.1).comp Complex.isometry_conj.lipschitzWith.locallyLipschitz)
    (fun _ hx => h.2 (mt (polar_preserves_support _).mp hx))

lemma play [Space X] {U K : Set ℂ}
    (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    (hv : U ⊆ closedBall 0 3) {f : ℂ → X} (hf : LocallyLipschitzOn U f) (c : X) :
    ∃ F, ReversalWitness c F ∧ AgreesOnChart Sail.land K f F := by
  obtain ⟨g, hg, e, D, _, _, hd, off⟩ := plug c hu hk hs hf
  exact ⟨fun x => x.elim c g, palm hg (by
    intro x hx
    cases x with
    | none => rfl
    | some z => exact off (fun hz => hx ⟨z,hv (hd hz),rfl⟩)), e⟩

variable [Space X] [CompleteSpace X] [Nonempty X] [MeshCosts.Wash.{u}] {B : Form X}

theorem globe_bill (h : B.Local) (hf : Lip F) :
    B.bill id F univ = ∫⁻ z, ENNReal.ofReal (B.cost (F ∘ Sail.land) z) := by
  obtain ⟨p,-⟩ := (MeshCosts.Wash.bills h).hasPasteId hf
  have := p.tints.nullSingleton Function.surjective_id
  rw [← measure_add_measure_compl (μ := B.bill id F) (measurableSet_singleton OnePoint.infty),
      measure_singleton, zero_add, ← Sail.land_target,
      ← Sail.land.image_source_eq_target]
  simpa using p Sail.land _ Subset.rfl Sail.land.open_source.measurableSet Sail.land.injOn

theorem globe_power (hf : Lip F) :
    powerTotal F = ∫⁻ z, ENNReal.ofReal (dirichlet 1 (F ∘ Sail.land) z) := by
  rw [powerTotal, ← (MeshCosts.blank_info X).2.2.1]
  exact globe_bill (MeshCosts.blank_info X).1 hf

variable [WSpace X]

theorem pearl (h : B.Valid) (hj : ReversalWitness c F) :
    cost F + cost (F ∘ polar) = 2 * powerTotal F := by
  have mp : MeasurePreserving (conj : ℂ → ℂ) volume volume :=
    Complex.conjLIE.measurePreserving
  have emb : MeasurableEmbedding (conj : ℂ → ℂ) :=
    Complex.conjLIE.toHomeomorph.measurableEmbedding
  have f := hj.1 Sail.land
  have g := hj.flip.1 Sail.land
  rw [Sail.land_source] at f g
  have b := MeshCosts.Wash.bills h.toLocal
  have m := (b.measurable isOpen_univ f).ennreal_ofReal
  have np := b.range isOpen_univ f
  have nq := b.range isOpen_univ g
  rw [Measure.restrict_univ] at m np nq
  rw [← h.closed F hj.1, ← h.closed _ hj.flip.1,
    globe_bill h.toLocal hj.1, globe_bill h.toLocal hj.flip.1, globe_power hj.1,
    ← mp.lintegral_comp_emb emb (fun z => ENNReal.ofReal (B.cost ((F ∘ polar) ∘ Sail.land) z)),
    ← lintegral_add_left' m,
    ← lintegral_const_mul' _ _ (by simp)]
  have e (z : ℂ) : fderiv ℝ conj z = Complex.conjCLE :=
    Complex.conjCLE.fderiv
  have d (z : ℂ) : (fderiv ℝ conj z).det = -1 := by rw [e]; exact Complex.det_conjAe
  have hd (z : ℂ) : (fderiv ℝ conj z).det ≠ 0 := by simp [d]
  have bq := h.natural (e := conj) isOpen_univ isOpen_univ (mapsTo_univ _ _)
    Complex.conjCLE.contDiff.contDiffOn (fun z _ => hd z) f
    (g := (F ∘ polar) ∘ Sail.land) (fun _ _ => rfl)
  rw [Measure.restrict_univ] at bq
  apply lintegral_congr_ae
  filter_upwards [np, mp.quasiMeasurePreserving.ae nq,
    mp.quasiMeasurePreserving.ae bq] with z p q k
  rw [← ENNReal.ofReal_add p.1 q.1]
  have t : ∀ w, ‖(1 : Op) ((fderiv ℝ conj (conj z)) w)‖ = 1 * ‖(1 : Op) w‖ := by
    intro w; rw [e, one_mul]; exact Complex.norm_conj w
  have r : dirichlet 1 ((F ∘ polar) ∘ Sail.land) (conj z) =
      dirichlet 1 (F ∘ Sail.land) (conj (conj z)) * |(fderiv ℝ conj (conj z)).det| :=
    dirichlet_comp (g := 1) (g' := 1) (e := conj) (z := conj z) (f := F ∘ Sail.land)
      Complex.conjCLE.contDiff.contDiffAt (hd _) one_pos t
  rw [d, starRingEnd_self_apply] at r k
  rw [Form.cost, Form.cost, show (fun _ : ℂ => (1 : Op)) = 1 from rfl, k, r, abs_neg, abs_one,
    show ∀ x y : ℝ, x + y + (x*1 + y*(-1)) = 2*x from fun _ _ => by ring,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

theorem milk (h : B.Valid) {s : Set X}
    (n : ¬ OrientationSensitive c s) (hj : ReversalWitness c F) (hs : ∀ x, F x ∈ s) :
    cost (F ∘ polar) = cost F := by
  have step {F : Globe → X} (hj : ReversalWitness c F) (hs : ∀ x, F x ∈ s) : cost (F ∘ polar) ≤ cost F := by
    by_contra! a
    have b : cost (F ∘ polar) ≠ ⊤ := by
      have := ((MeshCosts.Wash.bills h.toLocal).hasPasteId hj.flip.1).2
      rw [← h.closed _ hj.flip.1]
      exact measure_ne_top _ _
    have e := pearl h hj
    rw [two_mul] at e
    refine n ⟨F,hj,hs,hj.flip.1,?_,?_,b⟩
    · by_contra! r
      have t := lt_of_le_of_lt r a
      exact (ENNReal.add_lt_add_of_le_of_lt (t.trans_le le_top).ne r t).ne e.symm
    · by_contra! r
      exact ((ENNReal.add_lt_add_of_lt_of_le b (a.trans_le r) r)).ne e
  refine le_antisymm (step hj hs) ?_
  simpa only [show (F ∘ polar) ∘ polar = F from funext fun x => congrArg F (polar_involutive x)]
    using step hj.flip (fun _ => hs _)

variable [MeshCosts.CuspComparison.{u}]

/-- Consequence of complete polar symmetry about a base point `c`. -/
theorem play_symm (h : B.Valid) (n : ¬ OrientationSensitive c)
    {U : Set ℂ} (hu : IsOpen U) {r : ℝ} (hs : closedBall 0 r ⊆ U)
    (hv : U ⊆ closedBall 0 3) {f g : ℂ → X}
    (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn U g)
    (e : EqOn g f (U \ (closedBall 0 r))) :
    diff B (closedBall 0 r) (f ∘ conj) (g ∘ conj) =
      diff B (closedBall 0 r) f g := by
  have hk := isCompact_closedBall (0 : ℂ) r
  obtain ⟨F,hF,m⟩ := play hu hk hs hv hf c
  have src : closedBall 0 r ⊆ Sail.land.source := by simp
  obtain ⟨G,lip,off,m'⟩ := stitch hu hk hs src hg e hF.1 m
  have hG : ReversalWitness c G :=
    ⟨lip, fun _ hx => (off (compl_subset_compl.mpr (image_mono (hs.trans hv)) hx)).trans (hF.2 hx)⟩
  have flip {f F} (m : AgreesOnChart Sail.land (closedBall 0 r) (f : ℂ → X) F) :
      AgreesOnChart Sail.land (closedBall 0 r) (f ∘ conj) (F ∘ polar) :=
    fun z hz => (m (conj z) (by simpa using hz)).comp_tendsto (Complex.continuous_conj.tendsto z)
  rw [← tally_diff h hF.1 hG.1 hk src m m' off,
      ← tally_diff h hF.flip.1 hG.flip.1 hk src (flip m) (flip m')
        (fun _ hx => off (mt (polar_preserves_support _).mp hx))]
  simp only [due, milk h n hF (fun _ => trivial), milk h n hG (fun _ => trivial)]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
