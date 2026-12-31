module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Calibrated
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorAPI
public import OAI.NumberTheory.Langlands.Bose.Same
public import OAI.NumberTheory.Langlands.Bose.ReadAPI
public import OAI.NumberTheory.Langlands.Bose.Chord
import OAI.NumberTheory.Langlands.Bose.Display
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Tools

/-!
# Equal prices at the energy precision

Two displays with sufficiently close readings have the same price
against any panel, since the price is a linear-context test of the
display. Consequently they give equal points of the model.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Tensor Bose

section

variable {K : Type} [Field K] {T : Thermal K} {L : Lab finiteKit}
  {x y : Panel T L}

/-- Interchangeable panels at a given price. -/
structure Panel.Agree (x y : Panel T L) (i : Index) (w : T.Sample i) : Prop where
  fund : x.fund = y.fund
  same : Same (T.p i w) (x.draw i.b (T.tag i w)) (y.draw i.b (T.tag i w))

lemma Panel.Agree.net {i w} (h : x.Agree y i w) (z : Panel T L) (J : ℝ) :
    x.net z J i w = y.net z J i w := by
  rw [Panel.net, Panel.net,h.fund]
  congr 1
  let := Fintype.ofFinite L
  let f : (L → K) →ₗ[K] K := {
    toFun v := ∑ᶠ l, v l
    map_add' := by simp [finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
    map_smul' := by simp [finsum_eq_sum_of_fintype, Finset.mul_sum] }
  exact (h.same.mul_right _).trace f

lemma Panel.Agree.price [SensorAPI] (M : Model T) {i w} (h : x.Agree y i w) (z : Panel T L)
    (J : ℝ) : T.price x.raw z.raw J i w = T.price y.raw z.raw J i w := by
  rw [M.sensorLaw.price, M.sensorLaw.price, h.net]

lemma Panel.Valid.eq_of_agree [SensorAPI] [ThreadAPI] {M : Model T}
    (hx : x.Valid M) (hy : y.Valid M) (h : ∀ i w, x.Agree y i w) :
    x.pt M = y.pt M := by
  refine M.eq_of_prices hx.good hy.good (fun J hJ => ?_)
  simp_rw [Thermal.Prices, (h _ _).price M]
  exact hy.good.prices_self hJ

end

variable [ReadAPI] [ChordAPI] {K : Type} [NormedField K] {T : Thermal K} (c : T.Calibrated)
  {ι : Type} [Fintype ι] (L : Lab finiteKit)
  {q : ℕ} {y z : T.Tag → ι → L → K}
  (hy : T.Fresh q y) (hz : T.Fresh q z)
  (B : Body) {f : ι → ℂ → ℝ} (hf : ∀ j, ∃ a, Band a (q*a) (f j))
  {d : ℝ} (hd : ∀ j v, f j v ≤ d)
  (h : ∀ t j l, ‖y t j l - z t j l‖ ≤ Real.exp (-d))

include c hy hz hf hd h

theorem Thermal.sensor_agree (i : Index) (w : T.Sample i) :
    (T.sensor L B f y).Agree (T.sensor L B f z) i w := by
  refine ⟨rfl, display_same (T.law i w) (T.side i w) i.b_pos B ?_ hd
    (hy i w).abs_le (hz i w).abs_le (fun j l => c.charge_le (h _ j l) i w)⟩
  intro j
  obtain ⟨a,g⟩ := hf j
  exact ⟨a,_,g⟩

theorem Model.sensor_eq [SensorAPI] [ThreadAPI] (M : Model T) :
    (T.sensor L B f y).pt M = (T.sensor L B f z).pt M :=
  (M.sensorLaw.valid L hy B hf).eq_of_agree
    (M.sensorLaw.valid L hz B hf) (Thermal.sensor_agree c L hy hz B hf hd h)

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
