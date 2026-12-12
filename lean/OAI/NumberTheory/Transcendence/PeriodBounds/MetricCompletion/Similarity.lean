module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Rays

/-!
# Flows commute with similarities

For D2 scale changes, generalizing the earlier isometry lemmas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Ratio

open OAI.NumberTheory.Transcendence.Schanuel.CAT Filter
open scoped NNReal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

variable {f : X → Y} {c : ℝ} (hd : ∀ x y, dist (f x) (f y) = c * dist x y)
include hd

section Ray
variable {r : Ray X} {s : Ray Y} (h : ∀ t, f (r t) = s t)
include h

lemma speed : s.speed = c * r.speed := by
  rw [s.speed_eq, r.speed_eq, ← h, ← h, hd]

lemma bus (x : X) : s.bus (f x) = c^2 * r.bus x := by
  refine tendsto_nhds_unique (s.tendsto_bus (f x)) ?_
  refine ((r.tendsto_bus x).const_mul (c^2)).congr (fun t => ?_)
  rw [← h, hd, speed hd h]
  ring

lemma flow [Space X] [CompleteSpace X] [Space Y] [CompleteSpace Y] (x : X) (t : ℝ≥0) :
    f (r.flow t x) = s.flow t (f x) := by
  apply s.eq_flow
  · rw [hd, r.dist_flow, speed hd h]
    exact le_of_eq (by ring)
  · rw [bus hd h, bus hd h, r.bus_flow, speed hd h]
    exact le_of_eq (by ring)
end Ray

variable {r : Line X} {s : Line Y} (h : ∀ t, f (r t) = s t)
include h

lemma bus_pos (x : X) :
    s.pos.bus (f x) = c^2 * r.pos.bus x :=
  bus hd (fun _ => h _) x

lemma bus_neg (x : X) :
    s.neg.bus (f x) = c^2 * r.neg.bus x :=
  bus hd (fun _ => h _) x

lemma parallel_iff (hc : c ≠ 0) (x : X) :
    f x ∈ s.parallel ↔ x ∈ r.parallel := by
  simp only [Line.parallel, Set.mem_ofPred_eq]
  rw [bus_pos hd h, bus_neg hd h, ← mul_add, mul_eq_zero, or_iff_right (pow_ne_zero 2 hc)]

lemma shift [Space X] [CompleteSpace X] [Space Y] [CompleteSpace Y] (x : X) (t : ℝ) :
    f (r.shift t x) = s.shift t (f x) := by
  unfold Line.shift
  split <;> exact flow hd (fun _ => h _) x _

end OAI.NumberTheory.Transcendence.PeriodBounds.Ratio
