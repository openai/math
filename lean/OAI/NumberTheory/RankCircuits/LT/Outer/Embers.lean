module

public import OAI.NumberTheory.RankCircuits.XL.Classic.Score
public import OAI.NumberTheory.RankCircuits.XL.Classic.Cadence
public import Mathlib.Analysis.Fourier.ZMod
public import OAI.NumberTheory.RankCircuits.XL.Seed.Might

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

open UpperHalfPlane CongruenceSubgroup ModularForm MeasureTheory
open Classic Classic.Cadence
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open scoped Real Asymptotics

def embers : Submodule ℂ (ℕ → ℂ) where
  carrier := {a | ∃ f, Global 1 f ∧ Classic.Score f a}
  zero_mem' := ⟨_,.zero,.zero⟩
  add_mem' := by rintro _ _ ⟨_,h,s⟩ ⟨_,j,u⟩; exact ⟨_,h.add j,s.add u⟩
  smul_mem' := by rintro _ _ ⟨_,h,s⟩; exact ⟨_,h.smul _,s.smul _⟩

namespace Embers

variable {M : ℕ} [NeZero M] {a : ℕ → ℂ}

lemma ripple (ha : a ∈ embers) (j : ZMod M) :
    (fun n : ℕ => a n * ZMod.stdAddChar (j * (n : ZMod M))) ∈ embers := by
  obtain ⟨f,h,s⟩ := ha
  refine ⟨_,h.slash (Umat (j.val/M)),?_⟩
  convert s.shift (j.val/M) using 1
  · funext z
    rw [slash_U,slash_U]
  funext n
  have hj := ZMod.stdAddChar_coe (N := M) ((j.val : ℤ) * n)
  push_cast at hj ⊢
  rw [ZMod.natCast_zmod_val] at hj
  rw [hj, ← Complex.exp_nat_mul]
  ring_nf

lemma color (ha : a ∈ embers) (c : ZMod M → ℂ) :
    (fun n : ℕ => c n * a n) ∈ embers := by
  obtain ⟨d,rfl⟩ := ZMod.dft.surjective c
  convert embers.sum_mem (t := Finset.univ)
    (fun j _ => embers.smul_mem (d j) (ripple ha (-j))) using 1
  funext n
  rw [ZMod.dft_apply, Finset.sum_mul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_mul, Pi.smul_apply, neg_mul]
  ring

lemma initial (f : CuspForm (Gamma1 M) 1) :
    (fun n : ℕ => (qExpansion 1 f).coeff n) ∈ embers :=
  ⟨_,of_gamma1 f,hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f (one_period M))
    f.holo' (ModularFormClass.bdd_at_infty f)⟩

variable {f : ℍ → ℂ}

lemma rapid (hf : Global 1 f) (r : ℝ) :
    (fun x => f (ray 1 x) - 0) =O[atTop] (· ^ r) := by
  obtain ⟨_,_,h⟩ := hf.inv
  obtain ⟨c,hc,ho⟩ := CuspFormClass.exp_decay_atImInfty' (hf.bundle h)
  simp only [sub_zero]
  apply (ho.comp_tendsto (ray_top one_pos)).trans
  apply Asymptotics.IsBigO.trans _ (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO
  apply EventuallyEq.isBigO
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Function.comp_apply, ray_im one_pos hx,div_one]

lemma integrableRay (hf : Global 1 f) :
    LocallyIntegrableOn (f ∘ ray 1) (Set.Ioi 0) :=
  (hf.holo.continuous.comp_continuousOn (ray_cont one_pos)).locallyIntegrableOn measurableSet_Ioi

lemma diff (hf : Global 1 f) : Differentiable ℂ (mellin (f ∘ ray 1)) := by
  let g := f ∣[(1:ℤ)] ModularGroup.S
  have hg : Global 1 g := hf.slash_SL _
  have fe (x : ℝ) (hx : 0 < x) :
      f (ray 1 (1/x)) = (Complex.I * (x ^ (1:ℝ) : ℝ)) • g (ray 1 x) := by
    have h : ModularGroup.S • ray 1 x = ray 1 (1/x) := by
      rw [UpperHalfPlane.ext_iff,modular_S_smul,coe_mk,
        ray_val one_pos hx,ray_val one_pos (one_div_pos.mpr hx)]
      simp [mul_comm]
    unfold g
    rw [Real.rpow_one,SL_slash_apply,h,ModularGroup.denom_S,ray_val one_pos hx,
      div_one,zpow_neg,zpow_one,smul_eq_mul]
    have : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    field_simp
  let P : WeakFEPair ℂ := ⟨_,_,1,_,0,0,integrableRay hf,integrableRay hg,
    one_pos,Complex.I_ne_zero,fe,rapid hf,rapid hg⟩
  have hP : IsStrongFEPair P := ⟨rfl,rfl⟩
  change Differentiable ℂ (mellin P.f)
  rw [← hP.Λ_eq]
  exact hP.differentiable_Λ

lemma continueL (E : Seed.Echo) (h : E.coeff ∈ embers) :
    ∃ A, Differentiable ℂ A ∧ ∀ s : ℂ, 1 < s.re → A s = diskGamma s * E.L s := by
  obtain ⟨f,hf,ha⟩ := h
  refine ⟨_,diff hf,fun s hs => ?_⟩
  have hm := hasSum_mellin (a := E.coeff) (p := fun n => (n : ℝ)) (s := s)
    ?_ (by linarith) (fun _ hx => score_ray ha hx) ?_
  · have hp : 0 < (2 * π : ℝ) := by positivity
    rw [diskGamma,wave,mul_assoc,mul_comm s,Complex.ofReal_neg,neg_mul,← mul_neg,
      Complex.ofReal_log hp.le,
      ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')]
    have e : f ∘ ray 1 = fun t => f (ray (2*π) (2*π*t)) := by
      funext t
      rw [Function.comp_apply,ray,ray,div_one,mul_div_cancel_left₀ _ hp.ne']
    rw [e,mellin_comp_mul_left (fun t => f (ray (2*π) t)) _ hp,smul_eq_mul]
    congr 1
    apply hm.unique
    refine ((E.lSeries hs).mul_left _).congr_fun fun n => ?_
    rw [LSeries.term_def₀ E.coeff_zero, Complex.cpow_neg, div_eq_mul_inv,
      Complex.ofReal_natCast, mul_assoc]
  · rintro (_|n)
    · exact Or.inl E.coeff_zero
    right; positivity
  · refine (E.lSeries hs).summable.norm.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    split
    · next h => simp [h]
    · rfl

end Embers

end OAI.NumberTheory.RankCircuits.LT.Outer
