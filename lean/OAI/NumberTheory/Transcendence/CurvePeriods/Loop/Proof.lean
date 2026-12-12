module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Inflate

/-!
# Arc primitives yield loop gates

Collect the loop gate proof:

* `Parameters`: put the schedules in the later pace regime.
* `Representation`: the relevant polynomial clock representations.
* `Endpoint`: right and left patches for endpoint jets.
* `Rectify`: correct to obtain high precision and at every conjugate
  costs and low-rank structure.
* `Inflate`: repeated action also on auxiliary sheet labels, and
  restriction to equal input/output sizes.

Input `ScalarCover` supplies small algebraic denominators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm


private lemma ev_uniform {α : Type*} {l : Filter α} {V₀ : ℕ}
    {P : α → (V : ℕ) → [NeZero V] → Prop}
    (h : ∀ (V : ℕ) [NeZero V], 2 ≤ V → V ≤ V₀ → ∀ᶠ a in l, P a V) :
    ∀ᶠ a in l, ∀ (V : ℕ) [NeZero V], 2 ≤ V → V ≤ V₀ → P a V := by
  let s := Set.Icc 2 V₀
  let nz (v : s) : NeZero v.val := ⟨ne_of_gt (lt_of_lt_of_le (by decide) v.property.1)⟩
  filter_upwards [eventually_all.mpr (fun v : s => @h v (nz v) v.property.1 v.property.2)] with a ha
  exact fun V _ hV h₀ => ha ⟨V,hV,h₀⟩

theorem ArcLeGate.assemblyStep [Gauge.ScalarCover.{0}] : ArcLeGate := by
  intro K _ _ i ι _ _ A hA v g hg Y _ _ B r
  let t := A.transition i v g
  have harc : Arc.Available t False := hA hg
  obtain ⟨c,h,h',hc,hh,hh',arc⟩ := harc 10
  refine ⟨1000 * c, ?_⟩
  filter_upwards [scheduled ι Y hc (loss_nonneg t c)] with L hL
  apply ev_uniform
  intro V _ hV h₀
  obtain ⟨b,_,hb⟩ := arc hV hL.1
  filter_upwards [hL.2 V h₀, (tendsto_M L).eventually_ge_atTop b] with p hp hm
  intro S _ _ f hf
  obtain ⟨x⟩ := hb ((Nat.le_mul_of_pos_right _ (probe_pos p)).trans hp.probe_ok) hm
  obtain ⟨y⟩ := rectify r.toRepeat hp rfl RootI.good_algebraMap hh hh' x
  rw [← cap_eq]
  exact gate_of_rect i v g r hf y

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
