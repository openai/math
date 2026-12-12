module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Morphisms
public import OAI.NumberTheory.Transcendence.Schanuel.LengthTransfer.Tangent

/-!
# Radial displacement in the limit

The errors from approximate self-maps vanish in the limit, giving a bound on the
difference of radial distances.
-/

@[expose] public section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Circuit
open scoped Topology

variable [StateSpace.Facts] {ι : Type*} {B : ScaledFamily ι} {X Y : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]

namespace Growth

lemma StateFamily.eval_displacement_sq {x : StateFamily B X} {y : StateFamily B Y}
    {f : ∀ i, X i → Y i} (h : defect f x y = 0)
    (hx : x.Bounded) (hy : y.Bounded) :
    B.eval (fun i => StateSpace.displacement (f i) (x i) (y i) ^ 2) = 0 := by
  obtain ⟨l, u, xlu, ylu⟩ := hx.pair hy
  apply le_antisymm _ (B.eval_nonneg (Eventually.of_forall fun _ => sq_nonneg _))
  calc
    _ ≤ B.eval (fun i => 2 * (u-l) * StateSpace.defect (f i) (x i) (y i)) :=
      B.eval_mono ((xlu.and ylu).mono fun _ ⟨hx, hy⟩ =>
        StateSpace.displacement_sq_le _ hx.lower hy.upper hx.ordered)
    _ = 0 := by rw [Scale.eval_const_mul, ← StateFamily.defect, h, mul_zero]

lemma LimitState.Map.tendsto_displacement [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
    {x : StateFamily B X} {y : StateFamily B Y} {f : ∀ i, X i → Y i}
    {a : LimitState B X} {b : LimitState B Y}
    (h : Map f a b) (hx : x.Represents a) (hy : y.Represents b) :
    Tendsto (fun i => √(B.weight i) * StateSpace.displacement (f i) (x i) (y i)) B.U (𝓝 0) := by
  have hd := StateFamily.eval_displacement_sq ((hx.defect_eq hy h.quasi).trans h.vanishes)
    hx.live.bounded hy.live.bounded
  have ts := (B.eval_eq_zero_iff.mp hd).sqrt
  simp only [StateSpace.displacement, Real.sqrt_mul (B.nonneg _),
    Real.sqrt_sq dist_nonneg, Real.sqrt_zero] at ts
  exact ts

end Growth

namespace LengthTransfer

variable [∀ i, Alphabet (X i)] {x y : StateFamily B X} {a b : LimitState B X}
  {M : ∀ i, (X i × X i) ≃+ (X i × X i)} {a₁ a₂ b₁ b₂ : ∀ i, X i → X i}
  {r : ι → ℝ} {u v d s : ℝ}

lemma radial_bound
    (hx : x.Represents a)
    (hy : y.Represents b)
    (h : ∀ᶠ i in B.U,
      TangentBound ((B.arena i).anchor _ s) ((x i) ⊠ (y i)) (M i).toEquiv (r i))
    (h₁ : ∀ i z, M i (a₁ i z, 0) + (b₁ i z, 0) = (0, z))
    (h₂ : ∀ i z, M i (0, a₂ i z) + (0, b₂ i z) = (z, 0))
    (ha₁ : LimitState.Map a₁ a a)
    (hb₁ : LimitState.Map b₁ a a)
    (ha₂ : LimitState.Map a₂ b b)
    (hb₂ : LimitState.Map b₂ b b)
    (hu : Tendsto (fun i => √(B.weight i) * dist ((B.arena i).anchor _ s) (x i)) B.U (𝓝 u))
    (hv : Tendsto (fun i => √(B.weight i) * dist ((B.arena i).anchor _ s) (y i)) B.U (𝓝 v))
    (hd : Tendsto (fun i => √(B.weight i) * r i) B.U (𝓝 d)) :
    |u - v| ≤ 6 * d := by
  have lhs := (hu.sub hv).abs
  have err₁ := (ha₁.tendsto_displacement hx hx).add (hb₁.tendsto_displacement hx hx)
  have err₂ := (ha₂.tendsto_displacement hy hy).add (hb₂.tendsto_displacement hy hy)
  have rhs := ((hd.const_mul 6).add (err₁.const_mul 2)).add err₂
  simp only [add_zero, mul_zero] at rhs
  apply le_of_tendsto_of_tendsto lhs rhs
  filter_upwards [h] with i hi
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  linear_combination √(B.weight i) * hi.le (h₁ i) (h₂ i)

end LengthTransfer

end OAI.NumberTheory.Transcendence.Schanuel
