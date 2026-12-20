module

public import OAI.NumberTheory.RankCircuits.XL.EC.Pearl
public import OAI.NumberTheory.RankCircuits.XL.EC.Coral
public import OAI.NumberTheory.RankCircuits.XL.EC.Pool
import Mathlib.Data.Rat.Cast.Lemmas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

def Garnet (j : ℚ) : Prop :=
  j = 1331 / 8 ∨ j = -1680914269 / 32768

namespace Garnet

variable {K : Type} [Field K] [CharZero K] (G : Gold K)
include G

lemma isogeny [LowTide] (x y : K) (nx : x ≠ 0)
    (h : y ^ 2 = x * (x+16) * (x+1)) :
    Bank (x - 8 + 16/x) := by
  rcases LowTide.pool G (x - 8 + 16/x) (y * (1 - 16/x^2)) (by kron_field [nx,h]) with b|i
  · exact b
  · exact (fracture G i (y/x) (by kron_field [nx,h])).elim

def Petal (u : K) :=
  u = -2 ∨ 2*u = -5 ∨ u^2 = 5 ∨ u^2+5*u+5 = 0

lemma petal [LowTide] (u w : K) (nu : u ≠ 0)
    (e : w^2 = u^4+2*u^3-u^2+10*u+25) : Petal u := by
  let v := w + u^2+u-1
  have ev : v^2-2*v*(u^2+u-1)-12*(u+2) = 0 := by
    dsimp [v]
    kron_ideal [e]
  -- quartic to cubic
  by_cases n : 2*v-4 = 0
  · exact .inl (by kron_ideal [ev,n])
  have b := isogeny G _ (4*v*u+2*v+12) n (by kron_ideal [ev])
  unfold Petal
  rcases b with h|h|h|h|h <;> kron_field [n,nu,ev,h]

lemma solid (u : K) (p : Petal u) (g : ℚ) (e : (g : K) * u = u^6+10*u^3+5) :
    g = 11/2 ∨ g = -1189/32 := by
  have t := congrArg G.turn e
  rw [map_mul,map_ratCast,map_add,map_add,map_mul,map_pow,map_pow,map_ofNat,map_ofNat] at t
  rcases p with h|h|h|h
  · left; apply Rat.cast_injective (α := K); push_cast; kron_field [h,e]
  · right; apply Rat.cast_injective (α := K); push_cast; kron_field [h,e]
  · exfalso; kron_ideal [e,t,h,G.flipRoot h]
  · have f := G.flipRoot (x := 2*u+5) (by kron_ideal [h])
    rw [map_add,map_mul,map_ofNat,map_ofNat] at f
    exfalso; kron_ideal [h,e,t,f]

lemma shaped [LowTide] (g r : ℚ) (hr : r^2 = g^2+12*g+144)
    (u : K) (nu : u ≠ 0) (e : (g : K) * u = u^6+10*u^3+5) : Garnet (g ^ 3) := by
  let m := u^4-u^3+2*u^2+u+1
  have eq : (r*u)^2 = m^2*(u^4+2*u^3-u^2+10*u+25) := by
    have a : (r : K)^2 = (g : K)^2+12*(g:K)+144 := by
      simpa only [Rat.cast_pow, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat] using
        congrArg (fun x : ℚ => (x : K)) hr
    dsimp [m]
    rw [mul_pow,a]
    linear_combination ((g : K)*u+(u^6+10*u^3+5)+12*u)*e
  have nr : (r : K) ≠ 0 := Rat.cast_ne_zero.mpr (by nlinarith [sq_nonneg (g+6)])
  have nm : m ≠ 0 := by
    intro z
    rw [z] at eq
    simp [nu,nr] at eq
  rcases solid G u (petal G u (r*u/m) nu (by rw [div_pow,eq,mul_div_cancel_left₀ _ (pow_ne_zero _ nm)])) g e with rfl|rfl
  · left; norm_num
  · right; norm_num

omit G in
theorem classify [LowTide] {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic]
    (j : E.j ≠ 0) (rich : Rich E.a₄ E.a₆) (c : Coral E) : Garnet E.j := by
  obtain ⟨g,g3,h⟩ := c.embers
  obtain ⟨r,hr⟩ := h (richNotSquare rich)
  obtain ⟨K,_,_,⟨G⟩,⟨gy⟩⟩ := rich
  have ng : (g : K) ≠ 0 :=
    Rat.cast_ne_zero.mpr (by kron_ideal [j,g3])
  obtain ⟨nt,e⟩ := gy.j (j := (g : K)^3) (by
    simpa only [Rat.cast_pow, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_ne_zero] using
      (Rat.cast_ne_zero.mpr (short_nd E) : ((4 * E.a₄^3 + 27 * E.a₆^2 : ℚ) : K) ≠ 0))
    (by
      simpa only [Rat.cast_pow, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat] using
        congrArg (fun x : ℚ => (x : K)) ((congrArg (· * _) g3).trans (short_j E)))
  let u := (gy.t^2+10*gy.t+5)/(g : K)
  have u3 : u^3 = gy.t := by dsimp [u]; kron_field [ng,e]
  rw [← g3]
  refine shaped G g r hr u (by kron_ideal [nt,u3]) ?_
  rw [show (6:ℕ) = 3*2 from rfl,pow_mul,u3]
  exact mul_div_cancel₀ _ ng

end Garnet
