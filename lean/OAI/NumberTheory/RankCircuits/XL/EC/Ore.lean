module

public import OAI.NumberTheory.RankCircuits.XL.EC.Flint

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

/-- Extension ℚ(√5). -/
structure Gold (K : Type*) [Field K] [CharZero K] where
  turn : K →+* K
  twice (x) : turn (turn x) = x
  descend {x} : turn x = x → ∃ q : ℚ, (q : K) = x
  d : K
  root : d ^ 2 = 5
  flip : turn d = -d

namespace Gold

variable {K : Type*} [Field K] [CharZero K] (G : Gold K)

theorem norm (x : K) : ∃ q : ℚ, (q : K) = x * G.turn x :=
  G.descend (by rw [map_mul,G.twice,mul_comm])

theorem flipRoot {x : K} (h : x ^ 2 = 5) : G.turn x = -x := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans G.root.symm) with rfl|rfl
  · exact G.flip
  · rw [map_neg,G.flip]

include G

theorem nonneg {q : ℚ} {x : K} (h : x ^ 2 = q) : 0 ≤ q := by
  have e : G.turn x ^ 2 = x ^ 2 := by rw [← map_pow,h,map_ratCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with s|s
  · obtain ⟨r,rfl⟩ := G.descend s
    have e : r ^ 2 = q := by
      apply Rat.cast_injective (α := K)
      change (Rat.castHom K) (r ^ 2) = (Rat.castHom K) q
      rw [map_pow]
      exact h
    rw [← e]
    positivity
  obtain ⟨r,t⟩ := G.descend (x := G.d * x) (by rw [map_mul,G.flip,s,neg_mul_neg])
  have : r ^ 2 = 5 * q := by
    apply Rat.cast_injective (α := K)
    change (Rat.castHom K) (r ^ 2) = (Rat.castHom K) (5 * q)
    rw [map_pow,map_mul,map_ofNat]
    change (r : K) ^ 2 = 5 * (q : K)
    rw [t,mul_pow,G.root,h]
  nlinarith

theorem cube {q : ℚ} {x : K} (h : x ^ 3 = q) : ∃ r : ℚ, r ^ 3 = q := by
  obtain ⟨t,e⟩ := G.norm x
  have e' : (t : K) ^ 3 = q * (q : K) := by rw [e,mul_pow, ← map_pow,h,map_ratCast]
  have u : t ^ 3 = q * q := by
    apply Rat.cast_injective (α := K)
    change (Rat.castHom K) (t ^ 3) = (Rat.castHom K) (q * q)
    rw [map_pow,map_mul]
    exact e'
  exact ⟨q/t, by kron_field [u]⟩

end Gold

variable {K : Type*} [Field K]

/-- From a 5-line. Doubling exchanges two abscissas. Keep their sum and
product. `rel` and `rel'` enforce vanishing of a remainder. -/
structure Gyre (a b : K) where
  s : K
  p : K
  apart : s ^ 2 - 4 * p ≠ 0
  rel : -2 * a * s - 4 * b - 6 * p * s + s ^ 3 = 0
  rel' : a ^ 2 - 2 * a * p - 4 * b * s + 5 * p ^ 2 - p * s ^ 2 = 0

def Rich (a b : ℚ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K),
    Nonempty (Gold K) ∧ Nonempty (Gyre (a : K) (b : K))

def Twice (a b x z : K) : Prop :=
  (x ^ 2 - a) ^ 2 - 8 * b * x = 4 * z * (x ^ 3 + a * x + b)

open Reef

theorem twice_of_point {E : WeierstrassCurve K} [E.IsShortNF]
    {P : Pt E} (h : P ≠ 0) (ne : 2 • P ≠ 0) :
    Twice E.a₄ E.a₆ P.x (2 • P).x := by
  rw [two_smul] at *
  obtain ⟨m,c⟩ := Pt.exists_chord h h ne
  have x := c.x_add
  have d := c.tangent_eq
  simp [Pt.dx,Pt.dy] at x d
  rw [x]
  unfold Twice
  kron_ideal [seqn h,d]

def whirl {a b x z : K} (ne : x ≠ z) (u : Twice a b x z) (v : Twice a b z x) :
    Gyre a b where
  s := x+z
  p := x*z
  apart := by
    rw [show (x+z)^2-4*(x*z) = (x-z)^2 by ring]
    exact pow_ne_zero _ (sub_ne_zero.mpr ne)
  rel := by
    unfold Twice at u v
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination u - v
  rel' := by
    unfold Twice at u v
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination x*v - z*u

theorem descendGyre {L : Type*} [Field L] {a b : K} (f : K →+* L)
    (g : Gyre (f a) (f b)) (hs : g.s ∈ Set.range f) (hp : g.p ∈ Set.range f) :
    Nonempty (Gyre a b) := by
  obtain ⟨s,es⟩ := hs
  obtain ⟨p,ep⟩ := hp
  refine ⟨⟨s,p,?_,?_,?_⟩⟩
  · intro h
    apply g.apart
    rw [← es,← ep,← map_pow,← map_ofNat f,← map_mul,← map_sub,h,map_zero]
  · apply f.injective
    simpa [es,ep,map_ofNat] using g.rel
  · apply f.injective
    simpa [es,ep,map_ofNat] using g.rel'
