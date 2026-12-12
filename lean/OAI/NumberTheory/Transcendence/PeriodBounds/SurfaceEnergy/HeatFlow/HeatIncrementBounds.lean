module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatEulerComparison

/-!
# Positive increments into flame bounds
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

@[expose] def stepTimeFilter (t : ℝ) := 𝓝[≥] (0 : ℝ) ×ˢ 𝓝[Ici 0] t

/-- Right derivative bounded above. -/
@[expose] def Flame (f : ℝ → ℝ) (t b : ℝ) :=
  ∀ c > b, ∀ᶠ s in 𝓝[>] t, f s - f t ≤ (s - t) * c

lemma Flame.constant (a t : ℝ) : Flame (fun _ => a) t 0 :=
  fun _ hc => (eventually_mem_nhdsWithin).mono
    fun _ hs => by rw [sub_self]; exact mul_nonneg (sub_nonneg.mpr (le_of_lt hs)) hc.le

lemma Flame.sum {f g h : ℝ → ℝ} {t a b c} (hf : Flame f t a) (hg : Flame g t b)
    (e : ∀ s ≥ t, h s = f s + g s) (he : c = a + b) : Flame h t c := by
  intro d hd
  obtain ⟨x,y,hx,hy,rfl⟩ : ∃ x y, a < x ∧ b < y ∧ d = x + y :=
    ⟨a+(d-c)/2,b+(d-c)/2,by linarith,by linarith,by linarith⟩
  filter_upwards [self_mem_nhdsWithin, hf x hx, hg y hy] with s hs hu hv
  rw [e s (le_of_lt hs), e t le_rfl, mul_add]
  linarith

lemma burn (x y : ℝ × ℝ → ℝ) (f : ℝ → ℝ) {t} (ht : 0 ≤ t) {b}
    (step : ∀ τ > 0, ∀ s ≥ 0, x (τ,s+τ) ≤ x (τ,s) + τ * y (τ,s+τ))
    (hx : ∀ s ≥ 0, Tendsto x (stepTimeFilter s) (𝓝 (f s)))
    (hy : Tendsto y (stepTimeFilter t) (𝓝 b)) : Flame f t b := by
  intro c hc
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp (hy (Iic_mem_nhds hc))
  obtain ⟨a,ha,hav⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (nhdsWithin_mono _ (Ici_subset_Ici.mpr ht) hV)
  filter_upwards [Ioc_mem_nhdsGT ha] with s hs
  let d (n : ℕ) := (s-t)/(n+1)
  have pos (n) : 0 < d n := div_pos (sub_pos.mpr hs.1) (by positivity)
  have lim : Tendsto d atTop (𝓝[≥] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop),
      .of_forall fun n => (pos n).le⟩
  have lx {r : ℝ} (hr : 0 ≤ r) : Tendsto (fun n => x (d n,r)) atTop (𝓝 (f r)) :=
    (hx r hr).comp (lim.prodMk (tendsto_const_nhdsWithin hr))
  refine le_of_tendsto ((lx (ht.trans hs.1.le)).sub (lx ht)) ?_
  filter_upwards [lim.eventually hU] with n hn
  have endpt : ((n+1 : ℕ) : ℝ) * d n = s - t := by
    dsimp [d]; push_cast; field_simp
  suffices h' : ∀ i : ℕ, i ≤ n+1 →
      x (d n, t + i * d n) - x (d n,t) ≤ i * d n * c by
    simpa only [endpt, add_sub_cancel] using h' _ le_rfl
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have dn := pos n
    have ym : t + (i+1 : ℕ) * d n ∈ V :=
      hav ⟨by nlinarith [show (0:ℝ) ≤ (i+1 : ℕ) by positivity],
        le_trans (by
          have l : ((i+1 : ℕ) : ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast hi
          nlinarith) hs.2⟩
    have le : y (d n, t + (i+1 : ℕ) * d n) ≤ c := h ⟨hn,ym⟩
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc] at le ⊢
    linear_combination step _ dn (t + i * d n) (by positivity) + d n * le +
      ih (Nat.le_of_succ_le hi)

universe u

/-- Local evolution on the compactum `K` in the open set `U`.
Time approximants indexed by mesh size and time (take floor).
Mesh size zero may be interpreted as the limit path itself. -/
@[expose]
def Kindle {X : Type*} [MetricSpace X] [WSpace X] [Space X]
    (U K : Set ℂ) (w : ℂ → ℝ) (F : ℝ → ℂ → X) : Prop :=
  ∃ f : ℝ × ℝ → ℂ → X, (∀ t, f (0,t) = F t) ∧
    (∀ t ≥ 0, Lifted K (stepTimeFilter t) f (F t)) ∧
    (∀ τ > 0, ∀ t ≥ 0, LocalEulerLimit U K w τ (f (τ,t)) (f (τ,t+τ)))

open scoped Laplacian

structure WeakStepBounds (K : Set ℂ) (w : ℂ → ℝ) (D : ℝ → ℂ → ℝ) : Prop where
  path (t) (ht : 0 ≤ t) : Clears K (𝓝[Ici 0] t) D (D t)
  test (r) (hr : Torch K r) (t) (ht : 0 ≤ t) :
    Flame (fun s => reading K (D s) (r * w)) t (reading K (D t) (Δ r))

lemma Kindle.pair {X : Type u} [MetricSpace X] [WSpace X] [Space X]
[CompleteSpace X] [DiskSpace X] [PureSpace X]
    [WeakCalculus.Scalar] [Rope.{u}] [FieldRecovery.PairedData.{u}]
    (alg : MetricVelocity.Foundations.{0,0})
    {U K} (hm : Mat U K) {w} (hw : ContinuousOn w K) (hp : ∀ z ∈ K, 0 < w z)
    {F G : ℝ → ℂ → X} (hf : Kindle U K w F) (hg : Kindle U K w G) :
    WeakStepBounds K w (fun t => apart (F t) (G t)) := by
  obtain ⟨f,ef,lf,sf⟩ := hf
  obtain ⟨g,eg,lg,sg⟩ := hg
  have l (t) (ht : 0 ≤ t) := (lf t ht).pair (lg t ht)
  constructor
  · intro t ht
    have hu : Tendsto (fun s => (0,s)) (𝓝[Ici 0] t) (stepTimeFilter t) :=
      (tendsto_const_nhdsWithin le_rfl).prodMk tendsto_id
    simpa [Function.comp_def, ef, eg] using (l t ht).comp hu
  · intro r hr t ht
    exact burn _ _ _ ht
      (fun τ hτ s hs => Coat.compare alg hm hw hp hτ (sf τ hτ s hs) (sg τ hτ s hs) hr)
      (fun s hs => (l s hs).test hm.cp (hr.cont.continuousOn.mul hw))
      ((l t ht).test hm.cp hr.lap_cont.continuousOn)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
