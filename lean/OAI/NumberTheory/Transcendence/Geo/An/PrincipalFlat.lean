module

public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Principal lifting of flatness

Noetherian rings, a principal quotient, regular in target and contained
in the Jacobson radical there.

Proof: test injectivity for the multiplication map on each ideal I. Flatness
mod x implies every element of the kernel comes via multiplication by x
from I : x. Regularity gives a kernel element uniformly lifting it; then
finish by Noetherian induction and Nakayama.
-/

open Function TensorProduct

noncomputable section

namespace RingHom.Flat

variable {R A S B : Type*} [CommRing R] [CommRing A] [CommRing S] [CommRing B]

section

variable [Algebra R A] [Algebra S B]

def mulIdeal (I : Ideal R) : A ⊗[R] I →ₗ[A] A := by
  exact (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap.comp
    (I.subtype.baseChange A)

lemma mulIdeal_tmul (I : Ideal R) (a : A) (r : I) :
    mulIdeal I (a ⊗ₜ[R] r) = (r:R) • a := by
  simp [mulIdeal]

variable (x : R) (p : R →+* S) (q : A →+* B)
    (hp : Surjective p) (hq : Surjective q)
    (pk : ker p ≤ Ideal.span {x}) (qk : ker q ≤ Ideal.span {algebraMap R A x})
    (sq : q.comp (algebraMap R A) = (algebraMap S B).comp p)
    [Module.Flat S B]
include hp hq pk qk sq

lemma sum_mem (I : Ideal R) (N : Submodule A (A ⊗[R] I))
    (hn : ∀ (a : A) (r : I), x ∣ (r : R) → a ⊗ₜ[R] r ∈ N)
    {ι : Type*} [Fintype ι] (a : ι → A) (r : ι → I)
    (h : ∑ i, (r i : R) • a i = 0) :
    ∑ i, a i ⊗ₜ[R] r i ∈ N := by
  have smul (c : R) (b : A) : q (c • b) = p c • q b := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul,
      ← comp_apply, sq, comp_apply]
  have he : ∑ i, p (r i) • q (a i) = 0 := by simpa [smul] using congrArg q h
  obtain ⟨l,b,y,hb,hy⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero he
  choose c hc using fun i j => hp (b i j)
  choose v hv using fun j => hq (y j)
  have ha (i) : ∃ w, a i = x • w + ∑ j, c i j • v j := by
    have hk : a i - ∑ j, c i j • v j ∈ ker q := by
      simpa only [mem_ker, map_sub, map_sum, smul, hc, hv, sub_eq_zero] using hb i
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (qk hk)
    exact ⟨w, by rw [Algebra.smul_def, ← hw, sub_add_cancel]⟩
  choose w hw using ha
  simp_rw [hw, add_tmul, sum_tmul, smul_tmul]
  rw [Finset.sum_add_distrib]
  refine N.add_mem (N.sum_mem (fun i _ => hn _ _ ⟨(r i : R),rfl⟩)) ?_
  rw [Finset.sum_comm]
  refine N.sum_mem (fun j _ => ?_)
  rw [← tmul_sum]
  refine hn _ _ (Ideal.mem_span_singleton.mp (pk ?_))
  simpa [hc,mul_comm] using hy j

lemma range_of_zero (I : Ideal R) (N : Submodule A (A ⊗[R] I))
    (hn : ∀ (a : A) (r : I), x ∣ (r : R) → a ⊗ₜ[R] r ∈ N) :
    LinearMap.ker (mulIdeal I) ≤ N := by
  classical
  intro z hz
  obtain ⟨t,e⟩ := TensorProduct.exists_finset z
  have e' : z = ∑ i : t, i.val.1 ⊗ₜ[R] i.val.2 :=
    e.trans (t.sum_attach _).symm
  rw [e'] at hz ⊢
  refine sum_mem x p q hp hq pk qk sq I N hn _ _ ?_
  simpa only [LinearMap.mem_ker, map_sum, mulIdeal_tmul] using hz

variable (hr : IsLeftRegular (algebraMap R A x))
include hr

lemma ker_step (I J : Ideal R)
    (h : ∀ r, r ∈ J ↔ x * r ∈ I)
    (ih : I < J → LinearMap.ker (mulIdeal (A := A) J) = ⊥)
    (z : A ⊗[R] I) (hz : z ∈ LinearMap.ker (mulIdeal I)) :
    ∃ w ∈ LinearMap.ker (mulIdeal I), algebraMap R A x • w = z := by
  let L : J →ₗ[R] I := (LinearMap.mulLeft _ x).restrict (fun r hr' => (h _).mp hr')
  obtain ⟨w,rfl⟩ : z ∈ LinearMap.range (L.baseChange A) := by
    refine range_of_zero x p q hp hq pk qk sq _ _ ?_ hz
    rintro a ⟨_,hm⟩ ⟨r,rfl⟩
    exact ⟨a ⊗ₜ ⟨r,(h r).mpr hm⟩, by rw [LinearMap.baseChange_tmul]; rfl⟩
  have e (v : A ⊗[R] J) : mulIdeal I (L.baseChange A v) = x • mulIdeal J v := by
    induction v with
    | tmul a r =>
      rw [LinearMap.baseChange_tmul, mulIdeal_tmul, mulIdeal_tmul, ← mul_smul]
      rfl
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  rw [LinearMap.mem_ker, e, Algebra.smul_def] at hz
  have hw : w ∈ LinearMap.ker (mulIdeal J) := LinearMap.mem_ker.mpr (hr (by simpa using hz))
  have hle : I ≤ J := fun r hr' => (h r).mpr (I.mul_mem_left _ hr')
  rcases hle.eq_or_lt with rfl | hlt
  · refine ⟨w,hw,?_⟩
    rw [algebraMap_smul]
    clear hz hw
    induction w with
    | tmul a r =>
      rw [LinearMap.baseChange_tmul, ← tmul_smul]
      rfl
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  · rw [ih hlt, Submodule.mem_bot] at hw
    exact ⟨0,Submodule.zero_mem _,by rw [hw, map_zero, smul_zero]⟩

lemma principal_aux [IsNoetherianRing R] [IsNoetherianRing A]
    (hx : algebraMap R A x ∈ (⊥ : Ideal A).jacobson) : Module.Flat R A := by
  suffices h : ∀ I, LinearMap.ker (mulIdeal (A := A) (R := R) I) = ⊥ by
    refine Module.Flat.iff_lTensor_injective'.mpr fun I u v he =>
      LinearMap.ker_eq_bot.mp (h I) ?_
    exact congrArg (TensorProduct.AlgebraTensorModule.rid R A A) he
  intro I
  induction I using (wellFounded_gt (α := Ideal R)).induction with
  | h I ih =>
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
      (IsNoetherian.noetherian _) (fun z hz => ?_) le_rfl
    obtain ⟨w,hw,rfl⟩ := ker_step x p q hp hq pk qk sq hr I
      (Submodule.comap (LinearMap.mulLeft _ x) I) (fun _ => Iff.rfl) (ih _) z hz
    exact Submodule.smul_mem_smul hx hw

end

public lemma of_principal [IsNoetherianRing R] [IsNoetherianRing A] (x : R)
    (p : R →+* S) (q : A →+* B) (hp : Surjective p) (hq : Surjective q)
    {f : R →+* A} {g : S →+* B}
    (sq : q.comp f = g.comp p)
    (pk : ker p ≤ Ideal.span {x}) (qk : ker q ≤ Ideal.span {f x})
    (hr : IsLeftRegular (f x)) (hx : f x ∈ (⊥ : Ideal A).jacobson)
    (hg : g.Flat) : f.Flat := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : Module.Flat S B := hg
  exact principal_aux x p q hp hq pk qk sq hr hx

end RingHom.Flat
