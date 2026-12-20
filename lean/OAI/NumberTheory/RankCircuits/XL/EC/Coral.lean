module

public import OAI.NumberTheory.RankCircuits.XL.EC.Ore

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

/-- Flex polynomial for a short curve (we'll also evaluate over a polynomial
ring). -/
def psi {R : Type*} [CommRing R] (a b x : R) :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

theorem map_psi {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b x : R) : f (psi a b x) = psi (f a) (f b) (f x) := by
  simp [psi,map_ofNat]

variable {K : Type*} [Field K] {E : WeierstrassCurve K}

theorem flex [E.IsShortNF] {P : Pt E} (h : P ≠ 0) (t : 3 • P = 0) :
    psi E.a₄ E.a₆ P.x = 0 := by
  have d : 2 • P = -P := by rwa [←add_eq_zero_iff_eq_neg,← succ_nsmul]
  have u := twice_of_point h (d ▸ neg_ne_zero.mpr h)
  rw [d,Pt.x_neg,Twice] at u
  unfold psi
  linear_combination -u

def Coral (E : WeierstrassCurve K) : Prop :=
  ∃ s : K, (-3 * s ^ 2 - 4 * E.a₄) ^ 3 = E.Δ

lemma coral [E.IsShortNF] {x y : K} (ne : x ≠ y)
    (h : psi E.a₄ E.a₆ x = 0) (k : psi E.a₄ E.a₆ y = 0) :
    (-3 * (x + y)^2 - 4 * E.a₄)^3 = E.Δ := by
  rw [E.Δ_of_isShortNF]
  unfold psi at h k
  kron_ideal [h,k,ne]

theorem Coral.embers [CharZero K] [E.IsShortNF] [E.IsElliptic]
    (c : Coral E) : ∃ g : K, g ^ 3 = E.j ∧
      (E.j ≠ 1728 → ∃ r : K, r ^ 2 = g ^ 2 + 12*g + 144) := by
  obtain ⟨s,h⟩ := c
  set d := -3 * s ^ 2 - 4 * E.a₄
  let g := E.c₄ / d
  have nd : d ≠ 0 := by kron_ideal [h,edisc E]
  have g1 : g*d = E.c₄ := div_mul_cancel₀ _ nd
  have g3 : g^3 = E.j := by
    apply mul_right_cancel₀ (edisc E)
    rw [jmul,← h,← mul_pow,g1]
  refine ⟨g,g3,fun ne => ?_⟩
  have key : E.c₆^2 = (6*s*d)^2 * (g^2+12*g+144) := by
    have a : (g-12)*d = 36*s^2 := by rw [sub_mul,g1,E.c₄_of_isShortNF]; dsimp [d]; ring
    calc
      _ = E.c₄^3 - 1728*E.Δ := by
        rw [E.c₆_of_isShortNF,E.c₄_of_isShortNF,E.Δ_of_isShortNF]
        kron_eq
      _ = _ := by
        rw [←g1, ←h]
        linear_combination d^2*(g^2+12*g+144)*a
  have nz : E.c₆ ≠ 0 := by
    rw [E.c₆_of_isShortNF]
    exact mul_ne_zero (by norm_num) (short_jb.not.mp ne)
  exact ⟨E.c₆/(6*s*d), by kron_field [key,nz]⟩
