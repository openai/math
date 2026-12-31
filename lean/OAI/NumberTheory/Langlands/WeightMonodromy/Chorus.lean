module

public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
# Weighted traces

We call the sum of traces in Theorem J a "chorus". We keep the index type
as parameter so the Gram vectors (indexed by the simple summands) live in a
fixed space under change of chorus. We do not require the summands to be
distinct and absolutely simple by definition; the density property, which
amounts to this, is packaged with non-vanishing of coefficients under the
name `Full`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open Module

/-- A family of representations indexed by I, with coefficients. -/
structure Chorus (k G I : Type) [Field k] [Group G] where
  V : I → FRep k G
  a : I → k

namespace Chorus

variable {k G I : Type} [Field k] [Group G] (c : Chorus k G I)

/-- Distinct, absolutely simple and with nonzero coefficients. -/
structure Full : Prop where
  density : Submodule.span k (Set.range fun g i => (c.V i).ρ g) = ⊤
  dim_pos (i : I) : 0 < (c.V i).dim
  ne (i : I) : c.a i ≠ 0

def char [Fintype I] (g : G) : k := ∑ i, c.a i * (c.V i).char g

/-- Translation representation `L(c)`. -/
def translations [Finite I] : FRep k G := FRep.pi fun i => (c.V i).copies (c.V i).dim

/-- A single representation. -/
def single (X : FRep k G) : Chorus k G Unit := ⟨fun _ => X, fun _ => 1⟩

theorem char_single (X : FRep k G) : (single X).char = X.char := by
  funext g
  simp [char, single]

section

variable {c} [Fintype I] [CharZero k]

open Submodule

theorem coeff_eq_zero_of_char_eq_zero (hd : span k (Set.range fun g i => (c.V i).ρ g) = ⊤)
    (hp : ∀ i, 0 < (c.V i).dim) (h : c.char = 0) (i : I) : c.a i = 0 := by
  classical
  let t : (∀ i, End k (c.V i)) →ₗ[k] k :=
    ∑ i, c.a i • ((LinearMap.trace k (c.V i)).comp (LinearMap.proj i))
  have ht x : t x = ∑ i, c.a i * LinearMap.trace k (c.V i) (x i) := LinearMap.sum_apply ..
  have hk : ⊤ ≤ LinearMap.ker t := by
    rw [← hd]
    refine span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact LinearMap.mem_ker.mpr ((ht _).trans (congrFun h g))
  have hi : t (Pi.single i (LinearMap.id : End k (c.V i))) = 0 :=
    LinearMap.mem_ker.mp (hk mem_top)
  rw [ht, Finset.sum_eq_single i] at hi
  · rw [Pi.single_eq_same, LinearMap.trace_id] at hi
    exact (mul_eq_zero.mp hi).resolve_right (Nat.cast_ne_zero.mpr (hp i).ne')
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero, mul_zero]
  · simp

theorem Full.char_ne_zero [Nonempty I] (hc : c.Full) : c.char ≠ 0 := fun h =>
  let i : I := Classical.ofNonempty
  hc.ne i (coeff_eq_zero_of_char_eq_zero hc.density hc.dim_pos h i)

end

end Chorus
end OAI.NumberTheory.Langlands.WeightMonodromy
