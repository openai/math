module

import Mathlib.Algebra.Group.Pi.Units

public import OAI.NumberTheory.RankCircuits.XL.Auto.LoopLaw
public import OAI.NumberTheory.RankCircuits.XL.Auto.StrongRes

/-!
# Rigidity of parabolic characters upon restriction

We need the elementary fact that the unipotents (at all cusps) in a
principal congruence subgroup generate each of its congruence quotients.
Here is a short relative-generation argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


lemma GL2.exists_lower_isUnit_c_zmod {M : ℕ} [NeZero M] (g : GL2 (ZMod M)) :
    ∃ w : ZMod M, IsUnit (GL2.lower w * g).c := by
  obtain ⟨k,rfl⟩ := KA.res_surjective M g
  choose x h using fun q => (k q).exists_lower_isUnit_c
  use ZHat.res M x
  rw [← KA.res_lower, ← map_mul, KA.res_c]
  exact IsUnit.map _ (Pi.isUnit_iff.mpr h)

/-- If `sg(M)(γ) ≡ 1 mod N`, shift to make c a unit, then factor
via the big cell. Comparing mod N shows both upper factors reduce
to the identity. -/
lemma relative_factor {N M : ℕ} [NeZero M] (h : N ∣ M)
    (γ : SG) (hγ : sg (ZMod N) γ = 1) :
    ∃ w x y z : ℤ, (w : ZMod N) = y ∧ (x : ZMod N) = 0 ∧ (z : ZMod N) = 0 ∧
      GL2.lower (w : ZMod M) * sg (ZMod M) γ =
        GL2.upper (x : ZMod M) * GL2.lower (y : ZMod M) * GL2.upper (z : ZMod M) := by
  obtain ⟨w, hw⟩ := (sg (ZMod M) γ).exists_lower_isUnit_c_zmod
  obtain ⟨w, rfl⟩ := ZMod.intCast_surjective w
  obtain ⟨x,z,e⟩ := GL2.factor_of_c _ hw (by simp)
  obtain ⟨y,hy⟩ := ZMod.intCast_surjective (GL2.lower (w : ZMod M) * sg (ZMod M) γ).c
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective z
  rw [← hy] at hw e
  have u : IsUnit (y : ZMod N) := by
    simpa using hw.map (ZMod.castHom h (ZMod N))
  have f := congrArg (GL2.map (ZMod.castHom h (ZMod N))) e
  simp only [map_mul, GL2.map_lower, GL2.map_upper, map_intCast, map_sg, hγ, mul_one] at f
  refine ⟨w,x,y,z,?_,u.mul_right_cancel ?_,u.mul_left_cancel ?_,e⟩
  · simpa using congrArg GL2.c f
  · simpa using congrArg GL2.a f.symm
  · simpa using congrArg GL2.d f.symm

open scoped OnePoint

lemma gamma_induction {N : ℕ} (hN : N ≠ 0) {R : QG → Prop}
    (germ : ∀ᶠ x in congrFilter, R x)
    (mul : ∀ x ∈ GammaQ N, R x → ∀ y ∈ GammaQ N, R y → R (x * y))
    (fix : ∀ x ∈ GammaQ N, ∀ a : P, x • a = a → R x) :
    ∀ x ∈ GammaQ N, R x := by
  -- Work multiplicatively with the successful elements of Gamma.
  let S (x : SG) := sgQ x ∈ GammaQ N ∧ R (sgQ x)
  have m {x y : SG} (hx : S x) (hy : S y) : S (x * y) := by
    unfold S
    rw [map_mul]
    exact ⟨(GammaQ N).mul_mem hx.1 hy.1, mul _ hx.1 hx.2 _ hy.1 hy.2⟩
  have : NeZero N := ⟨hN⟩
  have f {x : SG} (hx : sg (ZMod N) x = 1) (a : P) (e : sgQ x • a = a) : S x :=
    have l := (sgQ_mem_GammaQ ..).mpr hx
    ⟨l,fix _ l _ e⟩
  obtain ⟨L,hL,g⟩ := congrFilter_iff.mp germ
  let M := L*N
  have hM : M ≠ 0 := mul_ne_zero hL hN
  have : NeZero M := ⟨hM⟩
  intro γ hγ
  obtain ⟨γ,rfl⟩ := GammaQ.exists_sgQ hγ
  have finish {δ} (hδ : S δ) (e : sg (ZMod M) δ = sg (ZMod M) γ) : S γ := by
    have hm : sgQ (δ⁻¹ * γ) ∈ GammaQ M := by
      rw [sgQ_mem_GammaQ, map_mul, map_inv, e, inv_mul_cancel]
    have s : S (δ⁻¹ * γ) :=
      ⟨GammaQ_anti hM (dvd_mul_left ..) hm, g _ (GammaQ_anti hM (dvd_mul_right ..) hm)⟩
    simpa using m hδ s
  obtain ⟨w,x,y,z,hwy,hx,hz,e⟩ := relative_factor (M := M)
    (dvd_mul_left N L) γ ((sgQ_mem_GammaQ ..).mp hγ)
  have a : S ((SG.lower w)⁻¹ * SG.upper x * SG.lower w) := by
    apply f (by simp [hx]) ((sgQ (SG.lower w))⁻¹ • ∞)
    have hi : sgQ (SG.upper x) • (∞ : P) = ∞ := by simp
    rw [map_mul, map_mul, map_inv, mul_smul, smul_inv_smul, mul_smul, hi]
  have l (y : ℤ) : sgQ (SG.lower y) • ((0 : ℚ) : P) = ↑(0 : ℚ) := by
    simp [QG.smul_zero]
  have b : S ((SG.lower w)⁻¹ * SG.lower y) := by
    apply f (by simp [hwy]) ↑(0 : ℚ)
    rw [map_mul, map_inv, mul_smul, l, inv_smul_eq_iff, l]
  have c : S (SG.upper z) := f (by simp [hz]) ∞ (by simp)
  refine (finish (m (m a b) c) ?_).2
  simp only [map_mul,map_inv,SG.sg_lower,SG.sg_upper]
  rw [← inv_mul_eq_iff_eq_mul.mpr e.symm]
  simp [mul_assoc]

theorem par_ext {N : ℕ} (hN : N ≠ 0) {W : Type*} [AddCommGroup W]
    {f g : QG → W} (hf : Par N f) (hg : Par N g) (e : GermEq f g) :
    ∀ x ∈ GammaQ N, f x = g x := by
  apply gamma_induction hN e
  · intro x hx ex y hy ey
    rw [hf.mul x hx y hy, hg.mul x hx y hy, ex, ey]
  · intro x hx a h
    rw [hf.vanishes x hx a h, hg.vanishes x hx a h]

end OAI.NumberTheory.RankCircuits.XL.Auto
