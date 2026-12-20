module

public import OAI.NumberTheory.ShaFiniteness.Pad.API

/-!
# Integral polynomials and roots at a padic place
-/

public section
noncomputable section

namespace SAV.Ram

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness Polynomial

variable {p : Nat.Primes} {e : Pad p}

private def ball (e : Pad p) : Subring ℂ :=
  (cpInt p).toSubring.comap e

/-- Subring of polynomials with integral coefficients at `e`. -/
def intPoly (e : Pad p) : Subring ℂ[X] :=
  liftsRing (ball e).subtype

variable {P : ℂ[X]} {x y : ℂ}

lemma mem_intPoly (h : ∀ i, ‖e (P.coeff i)‖ ≤ 1) : P ∈ intPoly e :=
  (lifts_iff_coeff_lifts _).mpr fun i => ⟨⟨_, h i⟩, rfl⟩

lemma C_mem_intPoly (hx : ‖e x‖ ≤ 1) : C x ∈ intPoly e :=
  C'_mem_lifts ⟨⟨_, hx⟩, rfl⟩

lemma X_mem_intPoly : X ∈ intPoly e := X_mem_lifts _

private lemma ball_le {a b : ball e} (h : a ∣ b) :
    ‖e ((ball e).subtype b)‖ ≤ ‖e ((ball e).subtype a)‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul, map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) c.property

lemma intPoly_lip (h : P ∈ intPoly e) (hx : ‖e x‖ ≤ 1) (hy : ‖e y‖ ≤ 1) :
    ‖e (P.eval x - P.eval y)‖ ≤ ‖e (x - y)‖ := by
  obtain ⟨Q, rfl⟩ := (mem_lifts _).mp h
  simpa only [map_sub, ← eval_map_apply] using!
    ball_le (e := e) (sub_dvd_eval_sub ⟨x, hx⟩ ⟨y, hy⟩ Q)

lemma intPoly_bound_roots (h : P ∈ intPoly e) (hx : ‖e x‖ ≤ 1)
    {ι : Type*} (s : Finset ι) (z : ι → ℂ) (hinj : Function.Injective z)
    (hz : ∀ i, ‖e (z i)‖ ≤ 1) (hroot : ∀ i ∈ s, P.eval (z i) = 0) :
    ‖e (P.eval x)‖ ≤ ∏ i ∈ s, ‖e (x - z i)‖ := by
  obtain ⟨Q, rfl⟩ := (mem_lifts _).mp h
  let w i : ball e := ⟨z i, hz i⟩
  have hwi : Function.Injective w := fun _ _ he => hinj (congrArg Subtype.val he)
  have hd : ∏ i ∈ s, (X - C (w i)) ∣ Q := by
    by_cases hQ : Q = 0
    · rw [hQ]; exact dvd_zero _
    have : s.val.map w ≤ Q.roots := by
      refine (Multiset.le_iff_subset (s.nodup.map hwi)).mpr ?_
      intro u hu
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hu
      refine (mem_roots hQ).mpr (Subtype.ext ?_)
      change (ball e).subtype _ = 0
      rw [← eval_map_apply]
      exact hroot i hi
    have t := (Multiset.prod_X_sub_C_dvd_iff_le_roots hQ _).mpr this
    rw [Multiset.map_map] at t
    exact t
  have hb := ball_le (map_dvd (evalRingHom ⟨x, hx⟩) hd)
  simpa only [coe_evalRingHom, eval_prod, eval_sub, eval_X, eval_C, map_prod, map_sub, norm_prod,
    ← eval_map_apply] using! hb

end SAV.Ram
