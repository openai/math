module
public import OAI.NumberTheory.ShaAV.Line.Detection

/-!
# The linear kernel test

A specialization of `detect`. Unknowns are tuples of functions `v i` on a set `X`, lying
in a fixed finite-dimensional space `S`. The equations are pointwise proportionality
to a prescribed tuple `t`; we also have some test points `a` where the values are given.

In the application, `X` is a projective variety, `S` is a space of forms, and `t` is a
tuple of sections of the same degree twisted by an inverse line bundle. Solutions
correspond to sections of the line bundle if the tuple has no basepoints.
-/

public section
noncomputable section

open Filter Module

namespace SAV.PV.KernelTest

variable {X ι : Type} {S : Submodule ℂ (X → ℂ)}

/-- `v` is pointwise proportional to `t` (assuming `t` is basepoint free). -/
@[expose] def PropTo (t : ι → X → ℂ) (v : ι → S) : Prop :=
  ∀ i j x, t i x * (v j : X → ℂ) x = t j x * (v i : X → ℂ) x

/-- The homogeneous system. -/
@[expose] def Homogeneous (a : Set X) (t : ι → X → ℂ) (v : ι → S) : Prop :=
  PropTo t v ∧ ∀ i x, x ∈ a → (v i : X → ℂ) x = 0

lemma propTo_of_mul {t : ι → X → ℂ} {v : ι → S} (f : X → ℂ)
    (hv : ∀ i, t i * f = (v i : X → ℂ)) :
    PropTo t v := by
  intro i j x
  rw [← hv, ← hv, Pi.mul_apply, Pi.mul_apply, mul_left_comm]

lemma PropTo.exists_mul {t : ι → X → ℂ} {v : ι → S}
    (h : PropTo t v) (ht : ∀ x, ∃ i, t i x ≠ 0) :
    ∃ f : X → ℂ, ∀ i, t i * f = (v i : X → ℂ) := by
  choose j hj using ht
  refine ⟨fun x => (v (j x) : X → ℂ) x / t (j x) x, fun i => funext fun x => ?_⟩
  rw [Pi.mul_apply, ← mul_div_assoc, h, mul_comm, mul_div_cancel_right₀ _ (hj x)]

private def read (i : ι) (x : X) : Dual ℂ (ι → S) :=
  LinearMap.proj x ∘ₗ S.subtype ∘ₗ LinearMap.proj i

private def equation (t : ι → X → ℂ) (i j k : ι) (x : X) : Dual ℂ (ι → S) :=
  (t i x / t k x) • read j x - (t j x / t k x) • read i x

private lemma equation_apply (t : ι → X → ℂ) (i j k : ι) (x : X) (v : ι → S) :
    equation t i j k x v =
      (t i x * (v j : X → ℂ) x - t j x * (v i : X → ℂ) x) / t k x := by
  rw [sub_div, mul_div_right_comm, mul_div_right_comm (t j x)]
  rfl

/-- If the homogeneous kernel is trivial at `b`, then it is trivial nearby, and
solutions `u` vary regularly as soon as their test values do. The only regularity
required of `t` is pointwise regularity of ratios. -/
lemma detect_proportional {Y : PV} {b : Y} [Finite ι] [FiniteDimensional ℂ S]
    (t : Y → ι → X → ℂ)
    (ht : ∀ x, ∃ k, t b k x ≠ 0)
    (htr : ∀ i k x, t b k x ≠ 0 → Y.RegAt b (fun y => t y i x / t y k x))
    (a : Set X) (h : ∀ v : ι → S, Homogeneous a (t b) v → v = 0)
    (u : Y → ι → S) (hu : ∀ y, PropTo (t y) (u y))
    (hur : ∀ i x, x ∈ a → Y.RegAt b (fun y => (u y i : X → ℂ) x)) :
    (∀ᶠ y in Y.nhds b, ∀ v : ι → S, Homogeneous a (t y) v → v = 0) ∧
    ∃ (κ : Type) (B : Basis κ ℂ (ι → S)), ∀ j, Y.RegAt b (fun y => B.repr (u y) j) := by
  refine detect b (fun y => Homogeneous a (t y)) u ?_
  intro v hv
  apply h
  constructor
  · intro i j x
    obtain ⟨k, hk⟩ := ht x
    have van (y) (c : ι → S) (hc : PropTo (t y) c) : equation (t y) i j k x c = 0 := by
      rw [equation_apply, hc, sub_self, zero_div]
    have hzero : equation (t b) i j k x v = 0 := by
      refine hv (fun y => equation (t y) i j k x) ?_ (fun y c hc => van y c hc.1) ?_
      · exact fun c => ((htr i k x hk).mul (RegAt.const _)).sub
          ((htr j k x hk).mul (RegAt.const _))
      · simp only [fun y => van y (u y) (hu y)]
        exact RegAt.zero
    rw [equation_apply, div_eq_zero_iff] at hzero
    exact sub_eq_zero.mp (hzero.resolve_right hk)
  · intro i x hx
    exact hv (fun _ => read i x) (fun _ => RegAt.const _) (fun _ _ hc => hc.2 i x hx) (hur i x hx)

end SAV.PV.KernelTest
