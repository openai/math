module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFlow

/-!
# Elementary field-distance API
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

variable {S T : Type} {X : Type*} [PseudoMetricSpace X]

section
variable (p : T → S)

lemma gap_nonneg (f h : T → X) (x : S) : 0 ≤ gap p f h x := by
  unfold gap
  split <;> positivity

lemma gap_comm (f h : T → X) : gap p f h = gap p h f := by
  ext x
  simp [gap, dist_comm]

lemma gap_self (f : T → X) (x : S) : gap p f f x = 0 := by simp [gap]

lemma gap_triangle (f a h : T → X) (x : S) :
    gap p f h x ≤ gap p f a x + gap p a h x := by
  unfold gap
  split
  · exact dist_triangle _ _ _
  · simp
end

section
variable [TopologicalSpace S] [TopologicalSpace T] {p : T → S}
  {ρ : deck p →* (X ≃ᵢ X)} {f h : T → X}

lemma gap_apply_of (hp : Reg p) (x : T)
    (hf : ∀ γ : deck p, f (γ.val x) = ρ γ (f x))
    (hh : ∀ γ : deck p, h (γ.val x) = ρ γ (h x)) :
    gap p f h (p x) = dist (f x) (h x) := by
  have hx : ∃ y, p y = p x := ⟨_,rfl⟩
  obtain ⟨γ, he⟩ := hp.transitive hx.choose_spec.symm
  rw [gap, dite_eq_left hx, ← he, hf, hh]
  exact (ρ γ).dist_eq _ _

lemma gap_apply (hp : Reg p) (hf : Equivariant ρ f) (hh : Equivariant ρ h) (x : T) :
    gap p f h (p x) = dist (f x) (h x) :=
  gap_apply_of hp x (hf · x) (hh · x)
end

variable [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S] (g : ConformalMetric S)

lemma d₂_sq (p : T → S) (f h : T → X) :
    d₂ g p f h ^ 2 = ∫ x, gap p f h x ^ 2 ∂g.area :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

lemma d₂_nonneg (p : T → S) (f h : T → X) : 0 ≤ d₂ g p f h :=
  Real.sqrt_nonneg _

lemma d₂_comm (p : T → S) (f h : T → X) : d₂ g p f h = d₂ g p h f := by
  unfold d₂
  rw [gap_comm]

lemma d₂_self (p : T → S) (f : T → X) : d₂ g p f f = 0 := by simp [d₂, gap_self]

variable {p : T → S} {f h : T → X}

lemma d₂_sq_const (hp : Function.Surjective p) {c : ℝ}
    (hd : ∀ x, dist (f x) (h x) = c) :
    d₂ g p f h ^ 2 = c ^ 2 * g.area.real univ := by
  have eq (x) : gap p f h x = c := by simp only [gap, dite_eq_left (hp x), hd]
  rw [d₂_sq]
  simp [eq, mul_comm]

lemma d₂_bound {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {G : ι → S → ℝ} (hl : ∀ᵐ x ∂g.area, Tendsto (fun i => G i x ^ 2) l (𝓝 (gap p f h x ^ 2)))
    (hi : ∀ i, Integrable (fun x => G i x ^ 2) g.area)
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᶠ i in l, ∫ x, G i x ^ 2 ∂g.area ≤ B ^ 2) :
    Integrable (fun x => gap p f h x ^ 2) g.area ∧ d₂ g p f h ≤ B := by
  have hm i := (hi i).aestronglyMeasurable
  have hn (a : S → ℝ) : 0 ≤ᵐ[g.area] fun x => a x ^ 2 :=
    .of_forall fun _ => sq_nonneg _
  have hfat := lintegral_liminf_le' (u := l) fun i => (hm i).aemeasurable.ennreal_ofReal
  have he : ∫⁻ x, ENNReal.ofReal (gap p f h x ^ 2) ∂g.area ≤ ENNReal.ofReal (B ^ 2) := by
    refine (lintegral_mono_ae ?_).trans (hfat.trans (liminf_le_of_frequently_le ?_))
    · filter_upwards [hl] with x hx
      exact (ENNReal.tendsto_ofReal hx).liminf_eq.ge
    · refine hb.frequently.mono fun i hi' => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (hn _)]
      exact ENNReal.ofReal_le_ofReal hi'
  have hint : Integrable (fun x => gap p f h x ^ 2) g.area :=
    ⟨aestronglyMeasurable_of_tendsto_ae l hm hl,
      (hasFiniteIntegral_iff_ofReal (hn _)).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (hn _)] at he
  exact ⟨hint, Real.sqrt_le_iff.mpr ⟨hB, (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp he⟩⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
