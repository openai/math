module

public import OAI.NumberTheory.RankCircuits.Window.Cell.Reward
public import OAI.NumberTheory.RankCircuits.Window.Thin.Lift

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Palette

variable (P : Palette) (X : ℝ)

lemma int_moment {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun a => P.moment X a g) P.law ∧
    ∫ a, P.moment X a g ∂P.law = P.bankAvg X * ∫ z in band, g z := by
  have ig : Integrable g (volume.restrict band) := hg.integrableOn_Ioc
  have hi : Integrable (Function.uncurry (fun a z => P.fb X (P.atStyle z a) * g z))
      (P.law.prod (volume.restrict band)) :=
    intable_of_bound _ ((integrable_const (2 * (bank X * 2))).mul_prod ig.abs)
      (Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop))
      (fun ⟨a,z⟩ => by
        rw [Function.uncurry_apply_pair, abs_mul]
        exact mul_le_mul_of_nonneg_right (P.abs_fb _ _) (abs_nonneg _))
  refine ⟨hi.integral_prod_left, ?_⟩
  unfold moment
  rw [integral_integral_swap hi, ← integral_const_mul]
  congr 1
  ext z
  rw [integral_mul_const, int_map (P.at_mp z) _ (P.fb_int X).aestronglyMeasurable]
  rfl

lemma mean_charge (d : ℝ) :
    TwinMean P.law (fun _ a => P.charge X d a)
      (P.zCoeff X * (tentMoment * (exp (d/2) + exp (-d/2)))) := by
  have h (g k : ℝ → ℝ) (hg : Continuous g) (hk : Continuous k) :
      TwinMean P.law (fun _ a => P.moment X a.1 g * P.moment X a.2 k)
        (P.zCoeff X * ((∫ z in band, g z) * ∫ z in band, k z)) := by
    obtain ⟨ig,vg⟩ := P.int_moment X hg
    obtain ⟨ik,vk⟩ := P.int_moment X hk
    refine ⟨fun _ => ig.mul_prod ik, ShiftMean.of_eq (fun _ => ?_)⟩
    rw [integral_prod_mul (fun a => P.moment X a g) (fun a => P.moment X a k),
      vg, vk, zCoeff]
    ring
  let g (z : ℝ) := exp (z/2)
  let k (z : ℝ) := exp (-z/2)
  have hg : Continuous g := by unfold g; fun_prop
  have hk : Continuous k := by unfold k; fun_prop
  convert! ((h k g hk hg).mul (exp (d/2))).add ((h g k hg hk).mul (exp (-d/2))) using 1
  unfold tentMoment band g k
  ring

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

lemma mean_cellScore (R : Tracks S θ) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (χ : Color) (x y i : ℝ) :
    TwinMean P.law (P.cellScore X R χ x y i) (P.cellAvg X S θ χ i (y-x)) := by
  let d := y-x
  have sum := TwinMean.sum (s := patch S d) (fun q hq =>
    (P.mean_reward X R χ q ((mem_patch S).mp hq).1
      (ht _ ((mem_patch S).mp hq).1) x y i).mul (weight q))
  convert! sum.sub (P.mean_charge X d) using 1
  change P.cellAvg X S θ χ i d = _
  rw [cellAvg, scalar, angular, Z, mixedAvg, mixedAvg, mul_sub]
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub]
  congr 1
  simp only [kernel, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  unfold d
  ring

lemma mean_echoScore (R : Tracks S θ) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (χ : Color) (ζ g x y i : ℝ) :
    TwinMean P.law (P.echoScore X R χ ζ g x y i)
      (P.echoAvg X S θ χ ζ g i (y-x)) := by
  have h := P.mean_cellScore X R ht χ
  rw [echoAvg, show g+(y-x) = y-(x-g) by ring, show g-(y-x) = x-(y-g) by ring]
  exact (h x y i).add (((h (x-g) y (ζ*i)).add (h (y-g) x (ζ*i)).swap).mul _)

lemma mean_sortedScore (R : Tracks S θ) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (χ : Color) (ζ g x y i : ℝ) :
    TwinMean P.law (P.sortedScore X R χ ζ g x y i)
      (P.echoAvg X S θ χ ζ g i |x-y|) := by
  unfold sortedScore
  by_cases h : x < y
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h)]
    simpa only [h, ↓reduceIte] using P.mean_echoScore X R ht χ ζ g x y i
  · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h))]
    simpa only [h, ↓reduceIte] using (P.mean_echoScore X R ht χ ζ g y x i).swap

end Palette

lemma LayoutBound.sep {S θ χ spin P X U D c ζ g}
    (h : LayoutBound S θ χ spin P X U D c ζ g)
    (ht : ∀ p ∈ S, TraceAngle p (θ p)) :
    SepBound U D (fun a b d =>
      P.echoAvg X S θ χ ζ g (mark spin a b) d + (width^2*c - X⁻¹/4)) := by
  obtain ⟨R,hR⟩ := h
  intro n s x m σ hx hsep hm
  exact TwinMean.random (s := s.offDiag) Prod.fst Prod.snd
    (fun _ hp => (Finset.mem_offDiag.mp hp).2.2)
    (fun p _ =>
      ((P.mean_sortedScore X R ht χ ζ g (x p.1) (x p.2)
        (mark spin (σ p.1) (σ p.2))).add (.const _ (width^2*c - X⁻¹/4))).mul
          (m p.1 * m p.2)) (hR n s x m σ hx hsep hm)

end OAI.NumberTheory.RankCircuits.Window
