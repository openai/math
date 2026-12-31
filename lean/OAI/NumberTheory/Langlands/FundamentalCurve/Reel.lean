module

public import OAI.NumberTheory.Langlands.Horizon

/-!
# Disjoint nets of prime windows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections _root_.MeasureTheory Filter TimeGroup

variable {I J : Type}

/-- Centers escaping; finite prime windows surrounding all fixed log radii
eventually, and missing all fixed primes eventually. -/
structure Reel (l : Filter I) where
  center : I → ℝ
  window : I → Finset Nat.Primes
  high : Tendsto center l atTop
  surrounds (r) : ∀ᶠ i in l, primeWindow (center i) r ⊆ window i
  avoids (p) : ∀ᶠ i in l, p ∉ window i


namespace Reel

variable {l : Filter I}

theorem cofinite (r : Reel l) {P : Nat.Primes → Prop} (h : ∀ᶠ p in Filter.cofinite, P p) :
    ∀ᶠ i in l, ∀ p ∈ r.window i, P p := by
  have hf : Set.Finite {p | ¬ P p} := h
  have : Finite {p // ¬ P p} := hf.to_subtype
  have h' : ∀ᶠ i in l, ∀ p : {p // ¬ P p}, p.val ∉ r.window i :=
    eventually_all.mpr fun _ => r.avoids _
  exact h'.mono fun _ hi p hp => by_contra fun hx => hi ⟨p,hx⟩ hp

theorem disjoint_family [Finite J] (c : J → I → ℝ) (hc : ∀ j, Tendsto (c j) l atTop)
    (hd : Pairwise fun j k => Tendsto (fun i => |c j i - c k i|) l atTop) :
    ∃ r : J → Reel l, (∀ j, (r j).center = c j) ∧
      Pairwise fun j k => ∀ i, Disjoint ((r j).window i) ((r k).window i) := by
  classical
  let f j i := (primeWindow (c j i) (c j i / 2)).filter fun p =>
    ∀ k, j ≠ k → |logPrime p - c j i| < |logPrime p - c k i|
  have hf : Pairwise fun j k => ∀ i, Disjoint (f j i) (f k i) := fun j k hjk i =>
    Finset.disjoint_left.mpr fun _ hp hq =>
      ((Finset.mem_filter.mp hp).2 k hjk).asymm ((Finset.mem_filter.mp hq).2 j hjk.symm)
  refine ⟨fun j => ⟨c j, f j,hc j,?_,?_⟩,fun _ => rfl,hf⟩
  · intro r
    have hd' : ∀ᶠ i in l, ∀ k, j ≠ k → 2*r < |c j i - c k i| :=
      eventually_all.mpr fun k => eventually_all.mpr fun hjk =>
        (hd hjk).eventually (eventually_gt_atTop _)
    filter_upwards [hd',(hc j).eventually (eventually_ge_atTop (2*r))] with i hi hi'
    intro p hp
    rw [mem_primeWindow] at hp
    refine Finset.mem_filter.mpr ⟨mem_primeWindow.mpr (by linarith),fun k hjk => ?_⟩
    have := abs_sub_le (c j i) (logPrime p) (c k i)
    rw [abs_sub_comm (c j i) (logPrime p)] at this
    linarith [hi k hjk]
  · intro p
    filter_upwards [(hc j).eventually (eventually_gt_atTop (2*logPrime p))] with i hi
    intro hp
    have := (abs_le.mp (mem_primeWindow.mp (Finset.mem_filter.mp hp).1)).1
    linarith

end Reel
end OAI.NumberTheory.Langlands.FundamentalCurve
