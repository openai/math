module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.LefTriple
import Mathlib.Tactic.Module

/-!
# More Lefschetz triple identities

Equivariance and the Weyl formula on primitive strings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler.LefTriple

attribute [local instance 100] LieRing.ofAssociativeRing

open Module Module.End

variable {K M N : Type*} [Field K] [AddCommGroup M] [AddCommGroup N]
  [Module K M] [Module K N] (T : LefTriple K M) (U : LefTriple K N)

lemma f_e {x : M} {r : K} (hx : T.h x = r • x) :
    T.f (T.e x) = T.e (T.f x) - r • x := by rw [T.e_f hx, add_sub_cancel_left]

lemma f_e_pow {x : M} {r : K} (hx : T.h x = r • x) (hf : T.f x = 0) (n : ℕ) :
    T.f ((T.e ^ (n+1)) x) = ((n+1) * (-r - n)) • (T.e ^ n) x := by
  induction n with
  | zero => simp [T.f_e hx, hf]
  | succ n ih =>
    rw [pow_succ', mul_apply, T.f_e (T.h_pow T.he hx (n+1)), ih, map_smul, pow_succ', mul_apply]
    push_cast
    module

variable [CharZero K]

lemma weyl_adjoint_f : T.adjoint.weyl T.f = -T.e := by
  have hx : T.adjoint.h T.f = (-((2:ℕ):K)) • T.f := by rw [Nat.cast_ofNat]; exact T.hf
  have h₁ : T.adjoint.e T.f = T.h := T.ef
  have h₂ : T.adjoint.e T.h = -(2:K) • T.e := by
    change ⁅T.e, T.h⁆ = _
    rw [← lie_skew, T.he, neg_smul]
  rw [T.adjoint.weyl_of_lowest hx (lie_self _), sq, mul_apply, h₁, h₂, smul_smul]
  have : (((2:ℕ).factorial : K)⁻¹ * -2) = -1 := by norm_num [Nat.factorial]
  rw [this, neg_one_smul]

lemma weyl_f (x : M) : T.weyl (T.f x) = -T.e (T.weyl x) := by
  rw [T.weyl_adjoint, T.weyl_adjoint_f, LinearMap.neg_apply]

lemma weyl_adjoint_lie (a b : End K M) :
    T.adjoint.weyl ⁅a,b⁆ = ⁅T.adjoint.weyl a,T.adjoint.weyl b⁆ := by
  ext x
  obtain ⟨x,rfl⟩ := T.weyl.surjective x
  rw [← T.weyl_adjoint]
  change T.weyl (a (b x) - b (a x)) = _
  simp only [map_sub, T.weyl_adjoint]
  rfl

lemma weyl_adjoint_e : T.adjoint.weyl T.e = -T.f := by
  rw [← neg_eq_iff_eq_neg]
  apply T.f_unique
  · rw [lie_neg, ← neg_lie, ← T.weyl_adjoint_h, ← T.weyl_adjoint_lie, T.he, map_smul,
      neg_smul_neg]
  · rw [lie_neg, ← lie_skew T.e, neg_neg, ← neg_inj, ← lie_neg, ← T.weyl_adjoint_f,
      ← T.weyl_adjoint_lie, T.ef, T.weyl_adjoint_h]

lemma weyl_e (x : M) : T.weyl (T.e x) = -T.f (T.weyl x) := by
  rw [T.weyl_adjoint, T.weyl_adjoint_e, LinearMap.neg_apply]

lemma weyl_string {n : ℕ} {x : M} (hx : T.h x = (-(n:K)) • x)
    (he : (T.e ^ (n+1)) x = 0) {r : ℕ} (hr : r ≤ n) :
    T.weyl ((T.e ^ r) x) =
      ((-1)^r * r.factorial / (n-r).factorial : K) • (T.e ^ (n-r)) x := by
  induction r with
  | zero => simpa using T.weyl_of_primitive hx he
  | succ r ih =>
    let m := n-(r+1)
    rw [pow_succ', mul_apply, T.weyl_e, ih (by omega), show n-r=m+1 by omega,
      map_smul, T.f_e_pow hx (T.f_of_primitive hx he), smul_smul, ← neg_smul]
    congr 1
    have hn : (n:K)-m=r+1 := by exact_mod_cast show (n:ℤ)-m=r+1 by omega
    rw [Nat.factorial_succ, Nat.factorial_succ, neg_neg, hn]
    push_cast
    field_simp
    unfold m
    ring

lemma f_equivariant_scaled (p : M ≃ₗ[K] N) (t : K)
    (hh : ∀ x, p (T.h x) = U.h (p x))
    (he : ∀ x, p (T.e x) = t • U.e (p x)) (x : M) :
    t • p (T.f x) = U.f (p x) := by
  let b := p.toLinearMap.comp (T.f.comp p.symm.toLinearMap)
  let a := t • b
  have hb (y : M) : b (p y) = p (T.f y) := by simp [b]
  have ha (y : M) : a (p y) = t • p (T.f y) := by simp [a, hb]
  rw [← ha]
  congr 1
  apply U.f_unique
  · ext y
    obtain ⟨y,rfl⟩ := p.surjective y
    change U.h (a (p y)) - a (U.h (p y)) = (-2:K) • a (p y)
    rw [← hh, ha, ha, map_smul, ← hh, ← smul_sub, ← map_sub]
    have : T.h (T.f y) - T.f (T.h y) = (-2:K) • T.f y := LinearMap.congr_fun T.hf y
    rw [this, map_smul, smul_comm]
  · ext y
    obtain ⟨y,rfl⟩ := p.surjective y
    change U.e (a (p y)) - t • b (U.e (p y)) = _
    rw [ha, map_smul, ← he, ← map_smul, ← he, hb, ← map_sub, ← hh]
    exact congrArg p (LinearMap.congr_fun T.ef y)

lemma f_equivariant (p : M ≃ₗ[K] N) (hh : ∀ x, p (T.h x) = U.h (p x))
    (he : ∀ x, p (T.e x) = U.e (p x)) (x : M) :
    p (T.f x) = U.f (p x) := by
  simpa using T.f_equivariant_scaled U p 1 hh (by simpa) x

end OAI.NumberTheory.Transcendence.Analytic.Kahler.LefTriple
