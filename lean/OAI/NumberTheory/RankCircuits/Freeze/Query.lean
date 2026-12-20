module

public import OAI.NumberTheory.RankCircuits.Freeze.Thin
public import OAI.NumberTheory.RankCircuits.Harp.Sample

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Harp
open scoped Surf

variable {E : Env}

/-- A grid key. -/
abbrev SensorDial (E : Env) := Sensor E ⟶ᵢ GridM E

abbrev Dir (E : Env) := Pixel E ⟶ᵢ ℤˢ

@[internal] def pixel (i : Pixel E) : SensorDial E :=
  ★(fun p => p (.inl i))

@[internal] def aim (v : Dir E) : SensorDial E :=
  ★[j := job E](Keys.sense j v)

@[internal] def spike (i : Pixel E) : Dir E :=
  ★(Pi.single i 1)

theorem aim_spike (i : Pixel E) : aim (spike i) = pixel i := by
  standardize; funext; simp [Keys.sense,Pi.single_apply,ite_smul,Keys.pad]

@[internal] def query (x : SensorDial E) (t : Pick E) : Wave E :=
  ★(Spectral.Test.read t ∘ x)

@[internal] def test (c : ℕˢ) (v : Dir E) (t : Pick E) : Wave E :=
  query (c • aim v) t

theorem query_apply (x : SensorDial E) (t : Pick E) (p) :
    query x t p = pickRead t (x p) := by standardize; rfl

theorem test_eq_listen (c : ℕˢ) (v : Dir E) (t : Pick E) :
    test c v t = listen c v (pickRead t) := by standardize; rfl

theorem test_spike (c : ℕˢ) (i : Pixel E) (t : Pick E) :
    test c (spike i) t = query (c • pixel i) t := by rw [test,aim_spike]

theorem query_watch (x : SensorDial E) {t : Pick E} (h : Blue t) : Watch 0 (query x t) := by
  have b : (depthN E : ℝˢ)^100 ≤ watchN := by trop
  refine ⟨le_rfl, fun p => ?_⟩
  rw [query_apply,mul_zero]
  standardize with h b
  exact Job.ward_of_twoWay _ ((h _).mono b)

theorem test_watch (c : ℕˢ) (v : Dir E) {t : Pick E} (h : Blue t) :
    Watch 0 (test c v t) := query_watch _ h

theorem query_buoy (x : SensorDial E) {t : Pick E} (h : Blue t) : Buoy (query x t) :=
  .watch (query_watch _ h) (by trop)

@[internal] def pin (c : ℕˢ) (i : Pixel E) (s : Hy Bool) :=
  test c (spike i) (basicPick E s)

theorem pin_buoy (c : ℕˢ) (i : Pixel E) (s) : Buoy (pin c i s) :=
  query_buoy _ (basic_blue ..)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
