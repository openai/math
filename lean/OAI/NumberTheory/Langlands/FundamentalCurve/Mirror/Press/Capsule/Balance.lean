module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule.Table
import OAI.NumberTheory.Langlands.AllLength
import OAI.NumberTheory.Langlands.Recording.Layers.LayersTotal
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
Length balance: a bit seen on either side proportionally funds pulses.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule

open scoped Ac
open Recording

variable {τ : Type} {N C : Ac.{0}} [Tensor N] [Tensor C]
variable {J : Type} [Fintype J]
variable {σ : Type} [Fintype σ]
variable (u : Capsule τ N) (f : TFun N C) (X : σ → C) (p : σ → Equiv.Perm J)

private lemma cast_width {d : ℕ} (hd : 2 ≤ d) (b) :
    (width d b : ℝ) = d + (award b : ℝ) := by
  exact_mod_cast (Int.toNat_of_nonneg (by cases b <;> simp [award] <;> omega) :
    (width d b : ℤ) = d + award b)

private lemma zero_sum [DecidableEq J] (i : J) :
    ∑ b : J → Bool, (award (b i) : ℝ) = 0 := by
  let e : (J → Bool) ≃ (J → Bool) :=
    ⟨fun b i => !(b i), fun b i => !(b i),
      fun b => funext fun _ => Bool.not_not _, fun b => funext fun _ => Bool.not_not _⟩
  have : -(∑ b : J → Bool, (award (b i) : ℝ)) =
      ∑ b : J → Bool, (award (b i) : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv e
    intro b
    change _ = (award (!(b i)) : ℝ)
    cases b i <;> simp [award]
  exact neg_eq_self.mp this

variable {u f} [Abel C] [Measured C] [TensorMeasured C]
  [Abel N] [Measured N] {sg : Signs τ N}

private lemma neutral (hu : u.Good sg) (hf : f.toAF.Scales 1) (j : J ⊕ J) :
    ∑ z, (award (bit z j) : ℝ) * len C ((u.table f X p).obj z) = 0 := by
  classical
  let out (z) (a : Bin p z) := X a.1.1 ⊗ₒ u.pot' f a.1.2
  let r (s : σ) := len C (X s) * ∏ _i : J, (len N (u.left ⊗ₒ u.right) / 2)
  have size (z a) : len C (out z a) = r a.1.1 := by
    unfold out
    rw [len_tObj, pot', len_tAll]
    simp only [hf.len_eq, hu.half, r]
  calc
    _ = ∑ z, ∑ a : Bin p z,
        (award (a.1.2 (pair (p a.1.1) j)) : ℝ) * r a.1.1 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [show (u.table f X p).obj z = bipro (out z) from rfl,
        Length.apply_bipro, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [size, bit_eq a]
    _ = ∑ s, ∑ b : J → Bool, (award (b (pair (p s) j)) : ℝ) * r s := by
      rw [← Fintype.sum_sigma', ← Fintype.sum_prod_type']
      let e : (Σ z, Bin p z) ≃ σ × (J → Bool) :=
        Equiv.sigmaFiberEquiv (fun a : σ × (J → Bool) => Both.label p a.1 a.2)
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    _ = 0 := by simp_rw [← Finset.sum_mul, zero_sum, zero_mul, Finset.sum_const_zero]

lemma balance (hu : u.Good sg) (hf : f.toAF.Scales 1)
    (hv : (u.table f X p).Valid) {d : ℕ} (hd : 2 ≤ d) (j : J ⊕ J) :
    ∑ z, width d (bit z j) * len C ((u.table f X p).obj z) =
      d * len C (bipro X ⊗ₒ (u.space f J).slot) := by
  simp only [cast_width hd, add_mul]
  rw [Finset.sum_add_distrib, neutral X p hu hf, add_zero,
    ← Finset.mul_sum, hv.sum_len_obj]

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule
