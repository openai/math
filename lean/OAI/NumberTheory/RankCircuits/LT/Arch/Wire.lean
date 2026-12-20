module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Theatre

/-!
# Twisted trace through a weight line
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Prism

open Amp
variable {𝕜 : Type} [RCLike 𝕜] [MeasureSpace 𝕜]
variable {ι : Type} [Fintype ι]

def prismValue (r : ℝ → ℝ → ℂ) (h : Knob) : ℂ :=
  ∫ z, (h.curve z : ℂ) * ∫ t, braid h t * r z t

def rayWeight (m n : ℕ) (z t : ℝ) : ℂ :=
  (Real.exp (2*z) : ℂ)^m * (Real.exp (z-t/2) : ℂ)^n

variable [Components 𝕜] [(Measure.haar (G := GL2 𝕜)).IsMulRightInvariant]
  [BorelSpace 𝕜] [Measure.IsAddHaarMeasure (volume (α := 𝕜))]

/-- Matrix coefficient tests on a finite-dimensional module, with
triangular weight and explicit compact-subgroup type vector.
A knob projects onto this line (up to scalar). -/
lemma wire_trace
    (s : Shade 𝕜) (a : Knob → Amp (GL2 𝕜)) (r : ℝ → ℝ → ℂ) (twist : ι → ι)
    (m : ι → GL2 𝕜 → ℂ) (c : ι → ι → GL2 𝕜 → ℂ)
    (wire : ι → ℂ)
    (cm : ∀ i, Continuous (m i))
    (cc : ∀ i j, Continuous (c i j))
    (basis : ∀ (x y : ι → ℂ), (∀ g ∈ pos 𝕜, ∑ i, x i * m i g = ∑ i, y i * m i g) →
      ∀ i, x i = y i)
    (mat : ∀ j x g, m j (x*g) = ∑ i, c i j g * m i x)
    (triang : ∀ i z t u g, m i (tri z t u * g) = r z t * m i g)
    (line : ∀ k : rots 𝕜, ∑ i, wire i * m i k = s.χ k)
    (symmetric : ∀ i, wire (twist i) = wire i)
    (shade : ∀ h i, (a h).act (m i) = (s.out h).act (m i))
    (l : List Knob) (ne : l ≠ []) :
    (l.map a).prod (fun g => ∑ i, c (twist i) i g) =
      (l.map (prismValue r)).prod := by
  let W x := ∑ i, wire i * m i x
  have cw : Continuous W := by unfold W; fun_prop
  have p (k : rots 𝕜) z t u : W (tri z t u * (k:GL2 𝕜)) = r z t * s.χ k := by
    rw [← line, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [triang,mul_left_comm]

  have mat' (A : Amp (GL2 𝕜)) (j) x :
      A.act (m j) x = ∑ i, A (c i j) * m i x := by
    simp only [act, mat]
    rw [eval_sum _ _ (by intros; fun_prop)]
    simp only [eval_right _ _ (cc _ _)]
  have coeff (A : Amp (GL2 𝕜)) j (d : ℂ)
      (e : ∀ g ∈ pos 𝕜, A.act (m j) g = d * W g) i : A (c i j) = d * wire i :=
    basis (fun i => A (c i j)) (fun i => d * wire i)
      (fun g hg => by rw [← mat', e g hg]; simp [W,Finset.mul_sum,mul_assoc]) i

  let val h i := s.out h (m i)
  have proj h j g : (a h).act (m j) g = val h j * W g := by
    have e x (hx : x ∈ pos 𝕜) : (a h).act (m j) x = val h j * W x := by
      obtain ⟨z,t,u,k,hk,rfl⟩ := exists_tri_rots hx
      rw [p ⟨k,hk⟩ z t u, shade, s.act_rotate h ⟨k,hk⟩ (cm _), act]
      simp only [triang,val,eval_left _ _ (cm j)]
      ring
    simp only [mat', coeff (a h) j _ e, mul_assoc, W, Finset.mul_sum]

  have aval h : ∑ i, wire i * val h i = prismValue r h := by
    have e : s.out h W = prismValue r h := (s.eval _ cw).trans (s.abel_line _ r p)
    unfold W at e
    rw [eval_sum _ _ (by intros; fun_prop)] at e
    simpa only [val, eval_left _ _ (cm _)] using e
  have eigen h g : (a h).act W g = prismValue r h * W g := by
    rw [act, ← aval, Finset.sum_mul]
    conv_lhs => unfold W
    rw [eval_sum _ _ (by intros; fun_prop)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [eval_left _ _ (by fun_prop), mul_assoc, ← proj]; rfl

  have prod : ∃ v : ι → ℂ, (∀ i g, (l.map a).prod.act (m i) g = v i * W g) ∧
      ∑ i, wire i * v i = (l.map (prismValue r)).prod := by
    induction l with
    | nil => contradiction
    | cons h l ih =>
      simp only [List.map_cons,List.prod_cons]
      rcases eq_or_ne l [] with rfl | nl
      · simp only [List.map_nil,List.prod_nil,mul_one]
        exact ⟨_,proj h,aval h⟩
      obtain ⟨v,e,total⟩ := ih nl
      refine ⟨fun i => v i * prismValue r h, fun i g => ?_, ?_⟩
      · rw [mul_act _ _ (cm i), act]
        simp only [e]
        rw [eval_left _ _ (by fun_prop), mul_assoc, ← eigen]; rfl
      · rw [mul_comm (prismValue r h), ← total, Finset.sum_mul]
        simp only [mul_assoc]
  obtain ⟨v,e,total⟩ := prod
  rw [eval_sum _ _ (fun _ _ => cc _ _), ← total]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff _ i _ (fun _ _ => e i _), symmetric, mul_comm]

end Prism
end Arch
end OAI.NumberTheory.RankCircuits.LT
