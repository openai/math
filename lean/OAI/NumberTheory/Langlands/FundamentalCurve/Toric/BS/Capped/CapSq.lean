module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Clean
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSDelta
import OAI.NumberTheory.Langlands.Score.NormalizedD1
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Capped square displacement estimate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open ArithmeticIntersections Arith _root_.MeasureTheory
open scoped Ac Reg
variable {R : Arith} [Coherent R] {A : Reg R}

namespace BS.Capped
variable {F G : BS A} {a b : ℝ}

lemma ae_delta (f : F.Capped a) (g : G.Capped b) :
    ∀ᵐ x ∂F.delta G, |x| ≤ a+b := by
  rw [add_comm]
  refine (ae_map_iff (by fun_prop) (by measurability)).mpr ?_
  unfold Capped at f g
  filter_upwards [(G.s.snd_nlaw F.s).quasiMeasurePreserving.ae f.ae_nlaw,
    (G.s.fst_nlaw F.s).quasiMeasurePreserving.ae g.ae_nlaw]
    with p hf hg
  exact (abs_sub _ _).trans (add_le_add (abs_le.mpr hg) (abs_le.mpr hf))

lemma nonneg (f : F.Capped a) : 0 ≤ a := by
  obtain ⟨x,h⟩ := (f.ae_delta capped_zero).exists
  rw [add_zero] at h
  exact (abs_nonneg _).trans h

lemma cost (f : F.Capped a) (g : G.Capped b) :
    F.d G ^ 2 ≤ (a+b) * F.d₁ G := by
  rw [d_sq_delta,d₁_delta,← integral_const_mul]
  apply integral_mono_ae (l2_delta ..).integrable_sq ((l1_delta ..).abs.const_mul _)
  filter_upwards [f.ae_delta g] with x hx
  change x^2 ≤ (a+b)*|x|
  rw [← sq_abs,pow_two]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)


lemma dist (f : F.Capped a) (g : G.Capped b) : F.d G ≤ a+b := by
  have nn := add_nonneg f.nonneg g.nonneg
  have h := (f.cost g).trans (mul_le_mul_of_nonneg_left (F.d₁_le G) nn)
  nlinarith

lemma sq_le (f : F.Capped a) : F.sq ≤ a^2 := by
  rw [← d_zero_sq]
  exact pow_le_pow_left₀ (d_nonneg ..) ((f.dist capped_zero).trans_eq (add_zero a)) _

end BS.Capped
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
