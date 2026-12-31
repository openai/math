module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Dynamo
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The local generator
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

variable (B : Belt E) (x : E) (u : ι → E) (z : ι → V) (d : E)

/-- Generator at x, with a finite list of Hilbert velocities and a drift. -/
def gen (f : E → F) : F :=
  crank B f x d + ∑ i, ∑ j, ⟪z i,z j⟫ • crank B (crank B f) x (u i) (u j)

/-- Horizontal gradient. -/
def gleam (f : E → ℝ) : V :=
  ∑ i, crank B f x (u i) • z i

/-- Actual simultaneous velocity (in frame coordinates). -/
def velocity (w : V) : E :=
  ∑ i, ⟪z i,w⟫ • u i

lemma gleam_velocity (f : E → ℝ) (w) :
    ⟪gleam B x u z f,w⟫ = crank B f x (velocity u z w) := by
  rw [gleam,velocity,sum_inner,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => by rw [real_inner_smul_left,map_smul,smul_eq_mul,mul_comm])

@[simp] lemma gen_const (c : F) : gen B x u z d (fun _ => c) = 0 := by
  simp [gen]

variable {x B} {f g : E → F}

lemma gen_congr (h : f =ᶠ[𝓝 x] g) : gen B x u z d f = gen B x u z d g := by
  rw [gen,gen,crank_congr B h,crank_congr₂ B h]

lemma gen_add (s : Silk B x) (h : Silk f x) (k : Silk g x) :
    gen B x u z d (fun y => f y + g y) = gen B x u z d f + gen B x u z d g := by
  simp only [gen,crank_add B h k,crank_add₂ s h k,add_apply,smul_add,Finset.sum_add_distrib]
  abel

lemma gen_sub (s : Silk B x) (h : Silk f x) (k : Silk g x) :
    gen B x u z d (fun y => f y - g y) = gen B x u z d f - gen B x u z d g := by
  rw [eq_sub_iff_add_eq, ← gen_add _ _ _ s (h.sub k) k]
  simp only [sub_add_cancel]

lemma gen_lin (s : Silk B x) (h : Silk f x) (L : F →L[ℝ] G) :
    gen B x u z d (fun y => L (f y)) = L (gen B x u z d f) := by
  simp only [gen,crank_lin B h,crank_lin₂ s h,map_add,map_sum,map_smul]

lemma gen_scale (s : Silk B x) {f : E → ℝ} (h : Silk f x) (r : ℝ) :
    gen B x u z d (fun y => r * f y) = r * gen B x u z d f :=
  gen_lin u z d s h (r • ContinuousLinearMap.id ℝ ℝ)


lemma gen_mul (s : Silk B x) {f g : E → A} (h : Silk f x) (k : Silk g x) :
    gen B x u z d (fun y => f y * g y) =
      gen B x u z d f * g x + f x * gen B x u z d g +
      (2:ℝ) • ∑ i, ∑ j, ⟪z i,z j⟫ • (crank B f x (u i) * crank B g x (u j)) := by
  have e : ∑ i, ∑ j, ⟪z i,z j⟫ • (crank B f x (u j) * crank B g x (u i)) =
      ∑ i, ∑ j, ⟪z i,z j⟫ • (crank B f x (u i) * crank B g x (u j)) := by
    rw [Finset.sum_comm]
    simp only [real_inner_comm]
  simp only [gen,crank_mul B h k,crank_mul₂ s h k,smul_add,Finset.sum_add_distrib,e,two_smul,
    add_mul,mul_add, Finset.sum_mul, Finset.mul_sum,smul_mul_assoc,mul_smul_comm]
  abel

lemma gen_mul_real (s : Silk B x) {f g : E → ℝ} (h : Silk f x) (k : Silk g x) :
    gen B x u z d (fun y => f y * g y) =
      gen B x u z d f * g x + f x * gen B x u z d g +
      2 * ⟪gleam B x u z f, gleam B x u z g⟫ := by
  rw [gen_mul _ _ _ s h k,smul_eq_mul]
  congr 2
  rw [gleam,gleam,sum_inner]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [inner_sum]
  exact Finset.sum_congr rfl (fun j _ => by
    rw [real_inner_smul_left,real_inner_smul_right,smul_eq_mul]; ring)

/-- If reciprocal is harmonic. -/
lemma gen_harmonic (s : Silk B x) {f g : E → ℝ} (h : Silk f x) (k : Silk g x)
    (e : (fun y => f y * g y) =ᶠ[𝓝 x] fun _ => 1)
    (harm : gen B x u z d g = 0) :
    f x * gen B x u z d f = 2 * ‖gleam B x u z f‖^2 := by
  have ne : g x ≠ 0 := by
    intro n
    have a : f x * g x = 1 := e.eq_of_nhds
    rw [n,mul_zero] at a
    exact zero_ne_one a
  have e1 := gen_congr u z d (B:=B) e
  rw [gen_mul_real _ _ _ s h k,harm,mul_zero,add_zero,gen_const] at e1
  have e2 := DFunLike.congr_fun (crank_congr B e) (velocity u z (gleam B x u z f))
  rw [crank_mul B h k, crank_const, ← gleam_velocity, ← gleam_velocity,
    real_inner_self_eq_norm_sq, real_inner_comm] at e2
  change _ = (0:ℝ) at e2
  apply mul_right_cancel₀ ne
  linear_combination f x * e1 - 2*e2

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
