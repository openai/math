module

public import OAI.NumberTheory.RankCircuits.XL.EC.Ore

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Gyre

variable {K : Type*} [Field K] {a b : K} (g : Gyre a b)

def w : K := g.s ^ 2 - 4 * g.p
def t : K := 4 * (a - g.p + g.s ^ 2) / g.w - 11

theorem coefficients :
    48*a = -g.w*(g.t^2+10*g.t+5) ∧
    144*b = g.w*g.s*(g.t^2+4*g.t-1) ∧
    36*g.s^2 = g.w*(g.t^2+22*g.t+125) := by
  have h : (g.t+11)*g.w = 4*(a-g.p+g.s^2) := by
    rw [t,sub_add_cancel,w,div_mul_cancel₀ _ g.apart]
  unfold w at h ⊢
  refine ⟨?_,?_,?_⟩
  all_goals kron_ideal [g.apart,g.rel,g.rel',h]

variable [CharZero K]

theorem disc : -16*(4*a^3+27*b^2) = g.t*g.w^3 := by
  obtain ⟨ha,hb,hs⟩ := g.coefficients
  kron_ideal [ha,hb,hs]

theorem j {j : K} (nd : 4*a^3+27*b^2 ≠ 0)
    (hj : j * (4*a^3+27*b^2) = 6912*a^3) :
    g.t ≠ 0 ∧ j*g.t = (g.t^2+10*g.t+5)^3 := by
  have n : g.t*g.w^3 ≠ 0 := by rw [← g.disc]; exact mul_ne_zero (by norm_num) nd
  refine ⟨left_ne_zero_of_mul n, mul_right_cancel₀ (right_ne_zero_of_mul n) ?_⟩
  rw [mul_assoc,← g.disc,mul_left_comm, hj, ← mul_pow]
  kron_ideal [g.coefficients.1]

omit [CharZero K]

theorem jzero (z : a = 0) :
    g.s^6 + 160*b*g.s^3 - 80*b^2 = 0 := by kron_ideal [g.rel,g.rel',z]

theorem jsquare (z : b = 0) :
    (g.s = 0 ∧ (a-g.p)^2 = -4*g.p^2) ∨
    g.s^4 + 20 * a * g.s^2 = 80*a^2 := by
  by_cases e : g.s = 0
  · left
    refine ⟨e, ?_⟩
    kron_ideal [g.rel',e]
  right
  kron_ideal [g.rel,g.rel',e,z]

end Gyre

variable {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic]

theorem richZero (rich : Rich E.a₄ E.a₆) (j : E.j = 0) :
    ∃ r : ℚ, E.a₆ = r ^ 3 * (-135/4) := by
  obtain ⟨K,_,_,⟨G⟩,⟨g⟩⟩ := rich
  let q : ℚ := E.a₆ / (-135/4)
  have hq : E.a₆ = q * (-135/4) := (div_mul_cancel₀ _ (by norm_num)).symm
  have z : (E.a₄ : K) = 0 := by rw [short_ja.mp j, Rat.cast_zero]
  have e := g.jzero z
  have qe : (E.a₆ : K) = q * (-135/4) := by exact_mod_cast hq
  have step (x : K) (nz : x ≠ 0) (h : g.s ^ 3 = q * x ^ 3) :
      ∃ r : ℚ, E.a₆ = r ^ 3 * (-135/4) := by
    obtain ⟨r,hr⟩ := G.cube (q := q) (x := g.s/x) (by kron_field [h,nz])
    exact ⟨r, by rw [hr]; exact hq⟩
  have : g.s ^ 3 = q * ((15+9*G.d)/2) ^ 3 ∨ g.s ^ 3 = q * ((15-9*G.d)/2) ^ 3 := by
    kron_field [e,qe,G.root]
  rcases this with h|h
  · exact step _ (by kron_field [G.root]) h
  · exact step _ (by kron_field [G.root]) h

theorem richNotSquare (rich : Rich E.a₄ E.a₆) : E.j ≠ 1728 := by
  obtain ⟨K,_,_,⟨G⟩,⟨g⟩⟩ := rich
  intro h
  have z : (E.a₆ : K) = 0 := by rw [short_jb.mp h,Rat.cast_zero]
  have a : (E.a₄ : K) ≠ 0 :=
    Rat.cast_ne_zero.mpr (short_ja.not.mp (by rw [h]; norm_num))
  rcases g.jsquare z with ⟨-,e⟩ | e
  · have := G.nonneg (q := -4) (x := (E.a₄ - g.p)/g.p) (by push_cast; kron_field [a,e])
    norm_num at this
  · let u := (g.s ^ 2 / E.a₄ + 10) / 6
    have hu : u ^ 2 = 5 := by dsimp [u]; kron_field [a,e]
    have s : g.s ^ 2 = E.a₄ * (-10+6*u) := by dsimp [u]; kron_field [a]
    have t := congrArg G.turn s
    rw [map_pow,map_mul,map_ratCast,map_add,map_neg,map_ofNat,map_mul,map_ofNat,
      G.flipRoot hu] at t
    have := G.nonneg (q := -80) (x := g.s * G.turn g.s / E.a₄)
      (by push_cast; kron_field [a,s,t,hu])
    norm_num at this
