module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Area
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSHeat

/-!
# Integrating call comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

namespace BS
open _root_.MeasureTheory Real
open scoped BigOperators

lemma heat_area (F G : BS A) :
    Area (fun t => exp t * F.call G t) (F.heat G 1) :=
  ⟨(F.exp_call_one G).1, (F.exp_call_one G).2⟩

lemma d_area (F G : BS A) :
    Area (fun t => 2 * (F.call G t + G.call F t)) (F.d G ^ 2)
      (volume.restrict (Set.Ioi 0)) := by
  rw [cost_sq]
  exact Area.mul (Area.add ⟨cost_int .., rfl⟩ ⟨cost_int .., rfl⟩) 2

variable {ι : Type*} [Fintype ι] {F G : BS A} {X Y : ι → BS B}

lemma d_sq_le_of_call (h : ∀ t, F.call G t ≤ 𝔼 i, (X i).call (Y i) t)
    (h' : ∀ t, G.call F t ≤ 𝔼 i, (Y i).call (X i) t) :
    F.d G ^ 2 ≤ 𝔼 i, (X i).d (Y i) ^ 2 := by
  refine (d_area ..).le (Area.avg fun i => d_area (X i) (Y i)) fun t => ?_
  rw [← Finset.mul_expect, Finset.expect_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (h t) (h' t)) zero_le_two

lemma heat_le_of_call (h : ∀ t, F.call G t ≤ 𝔼 i, (X i).call (Y i) t) :
    F.heat G 1 ≤ 𝔼 i, (X i).heat (Y i) 1 := by
  apply (heat_area ..).le (Area.avg fun i => heat_area (X i) (Y i))
  intro t
  rw [← Finset.mul_expect]
  gcongr
  exact h t

lemma call_anti {F G : BS A} (h : F ≤ G) (H : BS A) (t : ℝ) :
    G.call H t ≤ F.call H t := by
  simpa only [zero_add, call_of_le h] using G.call_triangle F H 0 t

variable [Nonempty ι] {κ : Type*} [Fintype κ] [Nonempty κ]

lemma call_cover (F : BS A) (X : ι → BS A) (Y : κ → BS A)
    (r : ι → κ) (t u : ℝ) :
    F.call (roof X) (t+u) ≤
      (∑ j, F.call (Y j) t) + ∑ i, (Y (r i)).call (X i) u := by
  refine (call_triangle F (roof Y) (roof X) t u).trans (add_le_add ?_ ?_)
  · simpa only [roof_const] using call_roof (fun _ => F) Y t
  · have h : roof (fun i => Y (r i)) ≤ roof Y := roof_le.mpr fun i => le_roof Y _
    exact (call_anti h _ _).trans (call_roof _ X u)

omit [Nonempty ι] in
private lemma area_sum {a : ℝ} (ha : 0 < a) (b : ℝ) (X Y : ι → BS A) :
    Area (fun t => exp t * (∑ i, (X i).call (Y i) (a*t+b)))
      (a * exp (-b/a) * ∑ i, (X i).heat (Y i) a⁻¹) := by
  simp_rw [Finset.mul_sum]
  exact Area.sum fun i =>
    ⟨(exp_call _ _ ha b).1, (exp_call _ _ ha b).2⟩

lemma heat_cover (F : BS A) (X : ι → BS A) (Y : κ → BS A)
    (r : ι → κ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a+b=1) :
    F.heat (roof X) 1 ≤
      (a * exp (1/a) * ∑ j, F.heat (Y j) a⁻¹) +
        (b * exp (-1/b) * ∑ i, (Y (r i)).heat (X i) b⁻¹) := by
  have L := area_sum ha (-1) (fun _ => F) Y
  rw [neg_neg] at L
  apply (heat_area ..).le (L.add (area_sum hb 1 (fun i => Y (r i)) X))
  intro t
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  simpa only [show a*t+ -1+(b*t+1) = t by linear_combination t*h] using
    call_cover F X Y r (a*t+ -1) (b*t+1)

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
