module
public import OAI.NumberTheory.RankCircuits.Echo.Proportion

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Prism
open NSA HX Growth
set_option synthInstance.maxSize 4096


variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- x ≤ y up to a little-oh of e. -/
@[trop_unfold] def Lax (e x y : K) : Prop := x ≤ y ∨ x-y ≺ e

scoped notation:50 a:51 " ⪯ₒ[" e "] " b:51 => Lax e a b

namespace Lax

variable {e f x y z u v : K}

omit [IsStrictOrderedRing K] in
theorem of_le (h : x ≤ y) : x ⪯ₒ[e] y := .inl h

theorem trans (h : x ⪯ₒ[e] y) (i : y ⪯ₒ[e] z) : x ⪯ₒ[e] z := by xtrop

theorem weaken (h : x ⪯ₒ[e] y) (i : e ≼ f) : x ⪯ₒ[f] y := by xtrop

theorem add (h : x ⪯ₒ[e] y) (i : u ⪯ₒ[e] v) : x + u ⪯ₒ[e] y + v := by xtrop

theorem mul (h : x ⪯ₒ[e] y) (p : 0 ≤ z) (m : z*e ≼ f) : z*x ⪯ₒ[f] z*y := by xtrop

theorem mul_bounded (h : x ⪯ₒ[e] y) (p : 0 ≤ z) (m : z ≼ 1) : z*x ⪯ₒ[e] z*y := by xtrop


theorem sum {I : Type*} (s : Finset I) {f g : I → K}
    (h : ∀ i ∈ s, f i ⪯ₒ[e] g i) :
    ∑ i ∈ s, f i ⪯ₒ[e] ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_le (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..)) (ih (fun _ m => h _ (Finset.mem_insert_of_mem m)))

end Lax
end OAI.NumberTheory.RankCircuits.Square.Prism
