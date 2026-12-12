module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatProximalSteps
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatIncrementBounds

/-!
# From variational heat to local kindling
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u
variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  [IsSurface S] [BorelSpace S]
  {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [PureSpace X]
  {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
  [Variational.{u}] [Relaxation.{u}]
  {f : k.Plane → X} (hf : Test g B ρ f)
include hr hf

lemma Euler.test {τ x} (hx : Euler g B ρ f τ x) (ht : 0 < τ) (n : ℕ) :
    Test g B ρ (x n) := by
  induction n with
  | zero =>
    refine ⟨hx.start, ?_⟩
    rw [(Relaxation.facts hr).congr hx.start hf.toSquare hx.init]
    exact hf.finite
  | succ n ih =>
    obtain ⟨_,_,k⟩ := (Variational.facts hr ih).step ht
    exact (k _ (hx.step n)).1

variable [Harbor] [Window.{u}]

lemma HeatPath.grid {F} (hF : HeatPath g B ρ f F) :
    ∃ y : ℝ × ℝ → k.Plane → X, (∀ t, y (0,t) = F t) ∧
      (∀ τ t : ℝ, 0 ≤ t → Test g B ρ (y (τ,t))) ∧
      (∀ t ≥ 0, Tendsto (fun q => d₂ g p (y q) (F t)) (stepTimeFilter t) (𝓝 0)) ∧
      ∀ τ > 0, ∀ t ≥ 0, Prox g B ρ (y (τ,t)) τ (y (τ,t+τ)) := by
  have v := Variational.facts hr hf
  choose x hx using @v.iteration
  let y (q : ℝ × ℝ) := if ht : 0 < q.1 then x ht ⌊q.2 / q.1⌋₊ else F q.2
  have test (τ t) (ht : 0 ≤ t) : Test g B ρ (y (τ,t)) := by
    unfold y
    split
    · rename_i hτ
      exact (hx hτ).test hr hf hτ _
    · exact (v.trace hF).test ht
  refine ⟨y, by simp [y], test, fun t ht => ?_, fun τ hτ t ht => ?_⟩
  · refine tendsto_order.2 ⟨fun b hb => .of_forall fun _ => hb.trans_le (d₂_nonneg ..),
      fun b hb => ?_⟩
    have ev := eventually_nhdsWithin_iff.mp (hF.tendsto (t+1) (half_pos hb))
    have late := ((v.trace hF).continuous ht).eventually (gt_mem_nhds (half_pos hb))
    unfold stepTimeFilter
    filter_upwards [tendsto_fst.eventually (ev.filter_mono nhdsWithin_le_nhds),
      tendsto_snd.eventually late, tendsto_snd.eventually_mem self_mem_nhdsWithin,
      tendsto_snd.eventually_mem (mem_nhdsWithin_of_mem_nhds
        (ge_mem_nhds (show t < t+1 by simp)))] with q he hl hs hs'
    have e : d₂ g p (y q) (F q.2) < b / 2 := by
      unfold y
      split
      · rename_i h
        exact he h (hx h) _ ⟨hs,hs'⟩ _ (Variational.grid.{u} h hs).1
      · rw [d₂_self]
        exact half_pos hb
    exact (d₂_triangle hr.coast (test _ _ hs).toSquare (hF.square hs)
      (hF.square ht)).trans_lt ((add_lt_add e hl).trans_le (by linarith))
  · simpa only [y, dite_eq_left hτ, add_div, div_self hτ.ne',
      Nat.floor_add_one (div_nonneg ht hτ.le)] using (hx hτ).step ⌊t / τ⌋₊

lemma HeatPath.kindle [Dry.{u}] [LocalLSC.{u}] [Hull] {F} (hF : HeatPath g B ρ f F)
    (hb : LocalCostLaws B) (i : Page p)
    {U K} (hm : Mat U K) (hs : U ⊆ i.t.source)
    {w} (hw : EqOn w (fun z => g.stretch i.t z ^ 2) U) :
    Kindle U K w (fun t => F t ∘ i.c) := by
  obtain ⟨y,hy,ht,hl,hp⟩ := hF.grid hr hf
  refine ⟨fun q => y q ∘ i.c, fun t => by simp [hy], fun t h => ?_, fun τ hτ t h =>
    (hp τ hτ t h).coats i hm hs hr hb hw hτ (ht τ t h).toSquare
      (ht τ _ (add_nonneg h hτ.le))⟩
  apply (hF.square h).lifted i hr.coast _ (hl t h) hm.cp (hm.sub.trans hs)
  unfold stepTimeFilter
  filter_upwards [tendsto_snd.eventually_mem self_mem_nhdsWithin] with q hq using
    (ht _ _ hq).toSquare

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
