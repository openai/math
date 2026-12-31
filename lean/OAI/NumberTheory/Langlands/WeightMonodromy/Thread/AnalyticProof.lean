module

public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.AnalyticAPI.Analytic
public import OAI.NumberTheory.Langlands.Bose.ReadAPI
public import OAI.NumberTheory.Langlands.Bose.Chord
public import OAI.NumberTheory.Langlands.Bose.FreshWindowAPI.FreshWindow
public import OAI.NumberTheory.Langlands.Bose.BetaAPI
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
public import OAI.NumberTheory.Langlands.Rack.Weak
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Precision
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Energy
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Model.Joint
import OAI.NumberTheory.Langlands.Lipschitz

/-!
# Sensors are stable

Even for deterministic prices and parameters moving along the
index filter, a sensor remains admissible when freshness holds.
And if the readings stay in a sufficiently small neighborhood of
their original values then the represented point cannot change.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Analysis.Langlands

open Rack Tensor Bose Thermal Filter Topology

variable {K : Type} [NormedField K] {T : Thermal K} (c : T.Calibrated)
  {ι : Type} [Fintype ι] (L : Lab finiteKit)
  (B : Body) {f : ι → ℂ → ℝ} {q : ℕ}

private lemma bounded_bands (hf : ∀ j, ∃ a, Band a (q*a) (f j)) :
    ∃ d, ∀ j z, f j z ≤ d := by
  have single (j : ι) : ∃ d, ∀ z, f j z ≤ d := by
    obtain ⟨a,h⟩ := hf j
    obtain ⟨r,hr⟩ := ((isCompact_closedBall (0 : ℂ) (2*(q*a))).image h.pl.continuous).bddAbove
    refine ⟨max 0 r,fun z => ?_⟩
    rcases le_or_gt (f j z) 0 with h0 | h0
    · exact h0.trans (le_max_left ..)
    apply le_trans _ (le_max_right ..)
    apply hr
    refine ⟨z,?_,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (Square.norm_le z).trans (by gcongr; exact (h.mem z h0).2.le)
  choose d hd using single
  obtain ⟨r,hr⟩ := (Set.finite_range d).bddAbove
  exact ⟨r,fun j z => (hd j z).trans (hr ⟨_,rfl⟩)⟩

omit [Fintype ι] in
private lemma fresh_view (V : T.View) {y : T.Tag → ι → L → K} (hy : T.Fresh q y) :
    V.src.Fresh q (fun t => y (V.tag t)) := by
  intro i w
  beta_reduce
  rw [V.tag_pull, V.tariff, V.prices]
  exact hy ..

include c in
private lemma calibrated_view (V : T.View) : V.src.Calibrated where
  abs i w _ := by rw [V.tariff, c.abs]
  scale i w := by rw [V.tariff, c.scale]

private lemma price_diag {A : Row Wires} (x y : Index → T.Raw A) (J : ℝ) (i : Index)
    (w : T.Sample i) :
    T.price (.diag x) (.diag y) J i w = T.price (x i) (y i) J i w := rfl

variable [SheetAPI] [ThreadAPI] [ReadAPI] [ChordAPI] [BetaAPI] [FreshWindowAPI]
  (hf : ∀ j, ∃ a, Band a (q*a) (f j))

include c hf in
private lemma varies_eq (M : Model T) {y z : Index → T.Tag → ι → L → K}
    (hy : ∀ i, T.Fresh q (y i)) (hz : ∀ i, T.Fresh q (z i))
    {d} (hd : ∀ j w, f j w ≤ d)
    (h : ∀ i t j l, ‖y i t j l - z i t j l‖ ≤ Real.exp (-d)) :
    M.pt (T.varies L B f y) = M.pt (T.varies L B f z) := by
  have gy := varies_good L B hy hf
  have gz := varies_good L B hz hf
  refine M.eq_of_prices gy gz (fun J hJ => ?_)
  refine Tendsto.congr ?_ (gz.prices_self hJ)
  rintro ⟨i,w⟩
  have a := sensor_agree c L (hy i) (hz i) B hf hd (h i) i w
  change T.price (T.varies L B f z) (T.varies L B f z) J i w =
    T.price (T.varies L B f y) (T.varies L B f z) J i w
  unfold varies
  rw [price_diag, price_diag, price_tile, price_tile, a.net]

include c hf in
private lemma stable_sensor {Ω : Type} [TopologicalSpace Ω] {J : JensenTest Ω}
    {R : Subalgebra K (Ω → K)} (ac : J.AC R)
    {y : Ω → T.Tag → ι → L → K} (hy : ∀ s, T.Fresh q (y s))
    (hol : ∀ t j l, (fun s => y s t j l) ∈ R) :
    Stable J R (fun s => (T.sensor L B f (y s)).raw) where
  hol := Hol.sensor L B f hol
  ok z := varies_good L B (fun i => hy (z i)) hf
  rank := by
    refine ⟨_, J.const_mem 0, fun V M z z' => ?_⟩
    have rk0 t : rk (V.eval M (fun s => (T.sensor L B f (y s)).raw) t) = 0 :=
      varies_rank L B (fun i => fresh_view L V (hy (t i))) hf M
    rw [rk0,rk0]
    exact tendsto_const_nhds
  flat a := by
    obtain ⟨d,hd⟩ := bounded_bands hf
    have close : ∀ᶠ s in 𝓝 a, ∀ t j l, ‖y s t j l - y a t j l‖ ≤ Real.exp (-d) := by
      simp only [eventually_all, ← dist_eq_norm]
      intro t j l
      filter_upwards [Metric.tendsto_nhds.mp
        ((ac.continuous (hol t j l)).tendsto a) _ (Real.exp_pos (-d))]
        with s h using h.le
    refine ⟨_, close, fun V M z hz => ?_⟩
    exact varies_eq (calibrated_view c V) L B hf M
      (fun i => fresh_view L V (hy (z i))) (fun _ => fresh_view L V (hy a))
      hd (fun i t => hz i (V.tag t))

public theorem analyticAPI_proof [ScoreAPI] [QuadraticAPI] : AnalyticAPI where
  sensors c ac M := by
    refine ⟨_, M.sound ac c.abs, ?_⟩
    intro ι _ L q y hy hol B f hf
    exact ⟨⟨_, stable_sensor c L B hf ac hy hol, fun _ => rfl⟩,
      fun s => (sensor_valid L B M (hy s) hf).centered⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
