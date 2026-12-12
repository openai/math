module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CPointLinks
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveLevel
import OAI.NumberTheory.Transcendence.Exponential.ME.Level
import OAI.NumberTheory.Transcendence.Exponential.ME.Point

/-!
# Valuative argument on j

Integrality of j at any valuation is invariant under positive-determinant
rational matrices. Classical modular equation argument using the orbit polynomial.

We reuse the ME Hecke theory for positive-determinant integer matrices,
and the arithmetic of Laurent expansions and weakly holomorphic modular
forms from MCurve and ME.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization.IntegralJ

open Exponential.ME.Modular MixedTate.Elliptic MixedTate.Elliptic.MCurve LaurentSeries
open UpperHalfPlane ModularForm
open scoped MatrixGroups Manifold

variable {R : Subring ℂ} {z : ℍ} {f : ℍ → ℂ}

lemma level {w : ℕ} (h : LevelPoly R (12 * w) f) (hz : j z ∈ R) :
    f z / discriminant z ^ w ∈ R := by
  induction h with
  | zero => simp
  | add _ _ ih ih' =>
    rw [Pi.add_apply, add_div]; exact R.add_mem ih ih'
  | term a b c hb hw t ht =>
    obtain rfl : b = 0 := by omega
    obtain ⟨m,rfl,rfl⟩ : ∃ m : ℕ, a = 3*m ∧ w = m+c := ⟨a/3,by omega⟩
    convert! R.mul_mem ht (R.pow_mem hz m) using 1
    simp [j,pow_add,pow_mul, div_pow]
    field_simp [discriminant_ne_zero]

lemma weak (hf : Weak 1 0 f) (hr : Over R (expansion 1 f)) (hz : j z ∈ R) :
    f z ∈ R := by
  obtain ⟨n,g,hg⟩ := hf.clear
  have p := level_poly g (R:=R) (by
    rw [QOver.iff_coeff, ← over_coe, ← (has_level_one g).eq, hg,
      (hf.has.mul (weakD.has.pow n)).eq]
    exact hr.mul ((overD R).pow n))
  rw [hg, zero_add] at p
  simpa [discriminant_ne_zero] using level p hz

def good (R : Subring ℂ) (N : ℕ) : Subring (ℍ → ℂ) where
  carrier := {f | MDiff f ∧ ∃ s, HasExpansion N f s ∧ Over R s}
  zero_mem' := ⟨mdifferentiable_const,_,.zero,over_iff.mpr (zero_mem _)⟩
  add_mem' := fun ⟨d,_,e,r⟩ ⟨d',_,e',r'⟩ => ⟨d.add d',_,e.add e',r.add r'⟩
  one_mem' := ⟨mdifferentiable_const,_,.one,over_iff.mpr (one_mem _)⟩
  mul_mem' := fun ⟨d,_,e,r⟩ ⟨d',_,e',r'⟩ => ⟨d.mul d',_,e.mul e',r.mul r'⟩
  neg_mem' := fun ⟨d,_,e,r⟩ => ⟨d.neg,_,e.neg,over_iff.mpr (neg_mem (over_iff.mp r))⟩

variable {N : ℕ}

lemma good_inv [NeZero N] (hf : f ∈ good R N) (ha : ∀ γ : SL(2,ℤ), ∀ z, f (γ • z) = f z)
    (hz : j z ∈ R) : f z ∈ R := by
  obtain ⟨d,_,e,r⟩ := hf
  have hs (γ : SL(2,ℤ)) : f ∣[(0:ℤ)] γ = f := by funext z; rw [slash_weight_zero,ha]
  have w : Weak 1 0 f := Weak.mkSlow (fun γ _ => hs γ) d
    (fun γ => by rw [hs]; exact e.expands.slow)
  exact weak w (Over.of_level (N:=N) w (by rwa [e.eq])) hz

section phase

open scoped Real

def phase (h : Hecke N) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * π * Complex.I * h.b / h.d)) (Complex.exp_ne_zero _)

lemma phase_torsion (h : Hecke N) : phase h ^ h.d = 1 := by
  ext
  simp [phase, ← Complex.exp_nat_mul,mul_div_cancel₀, show (h.d:ℂ) ≠ 0 from by exact_mod_cast h.d_pos.ne']
  rw [mul_comm,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]

lemma q_hecke (h : Hecke N) (z : ℍ) :
    q 1 (heckeZ h z) = phase h * q N z ^ (h.a ^ 2) := by
  simp [q, Function.Periodic.qParam,phase, ← Complex.exp_add, ← Complex.exp_nat_mul,
    coe_heckeZ]
  congr 1
  rw [show (N:ℂ) = h.a * (h.d:ℂ) from by exact_mod_cast h.ad.symm]
  have ha : (h.a:ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
  have hd : (h.d:ℂ) ≠ 0 := by exact_mod_cast h.d_pos.ne'
  field_simp
  ring

end phase

variable {V : ValuationSubring ℂ}

lemma mem {x : ℂ} (h : IsIntegral V x) : x ∈ V := by
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h; exact y.property

lemma good_hecke (V : ValuationSubring ℂ) (h : Hecke N) :
    j ∘ heckeZ h ∈ good V.toSubring N := by
  refine ⟨weakJ.holo.comp (holo_heckeZ h),
    LaurentSeries.expand ⟨h.a ^ 2,pow_pos h.a_pos _⟩
      (rescale (phase h) (expansion 1 j)), ?_, Over.expand ?_ _⟩
  · refine Filter.Eventually.of_forall fun z => ?_
    erw [hasSumAt_expand, hasSumAt_rescale]
    exact q_hecke h z ▸ weakJ.hasSum _
  · intro i
    rw [coeff_rescale]
    refine mul_mem ?_ (overJ _ _)
    apply mem
    apply IsIntegral.of_pow h.d_pos
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      phase_torsion, one_zpow]
    exact isIntegral_one

lemma j_sl (γ : SL(2,ℤ)) (z) : j (γ • z) = j z := by
  rw [← slash_weight_zero j, weakJ.slash_level_one]

lemma permute (γ : SL(2,ℤ)) (z) (h : Hecke N) :
    j (heckeZ h (γ • z)) = j (heckeZ (Hecke.perm N γ h) z) := by
  obtain ⟨δ,e⟩ := Hecke.perm_spec γ h
  rw [← j_sl δ (heckeZ _ z)]
  have slash (γ : SL(2,ℤ)) (w : ℍ) : γ • w = realGL γ.val (by simp) • w := rfl
  rw [slash γ, slash δ, heckeZ, heckeZ]
  rw [← mul_smul, ← realGL_mul _ _ (by simpa using mat_pos h),
    ← mul_smul, ← realGL_mul _ _ (by simpa using mat_pos (Hecke.perm N γ h))]
  congr 3

open Polynomial

def orbit (N : ℕ) (z : ℍ) : ℂ[X] :=
  ∏ h : Hecke N, (Polynomial.X - C (j (heckeZ h z)))

lemma orbit_inv (N : ℕ) (γ : SL(2,ℤ)) (z) :
    orbit N (γ • z) = orbit N z := by
  unfold orbit
  exact Fintype.prod_equiv (Hecke.perm N γ) _ _ fun h => by rw [permute]

def universal (N : ℕ) (V : ValuationSubring ℂ) : Polynomial (good V.toSubring N) :=
  ∏ h : Hecke N, (Polynomial.X - C ⟨_,good_hecke V h⟩)

lemma universal_coeff (N : ℕ) (V : ValuationSubring ℂ) (i : ℕ) (z : ℍ) :
    ((universal N V).coeff i).val z = (orbit N z).coeff i := by
  let φ := (Pi.evalRingHom _ z).comp (good V.toSubring N).subtype
  change φ _ = _
  rw [← coeff_map,universal,Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  rfl

lemma orbit_lifts [NeZero N] (hz : j z ∈ V) :
    orbit N z ∈ lifts (algebraMap V ℂ) := by
  rw [lifts_iff_coeff_lifts]
  intro i
  rw [← universal_coeff _ V]
  refine ⟨⟨_,good_inv (R:=V.toSubring)
    ((universal N V).coeff i).property ?_ hz⟩,rfl⟩
  intro γ w
  rw [universal_coeff,universal_coeff,orbit_inv]

lemma hecke (hz : j z ∈ V) (h : Hecke N) : j (heckeZ h z) ∈ V := by
  have : NeZero N := ⟨h.pos.ne'⟩
  obtain ⟨p,hp⟩ := (mem_lifts _).mp (orbit_lifts (N:=N) hz)
  refine mem ⟨p,monic_of_injective (IsFractionRing.injective V ℂ) ?_,?_⟩
  · rw [hp]
    exact monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  · rw [← eval_map,hp,orbit,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ h) (by simp)

lemma real (hz : j z ∈ V) (M) (hM : 0 < Matrix.det M) :
    j (realGL M hM • z) ∈ V := by
  obtain ⟨h,γ,e⟩ := Point.move_eq_slash_step ⟨z,1⟩ M hM
    (Int.toNat_of_nonneg hM.le).symm
  change j (Point.move ⟨z,1⟩ M hM).z ∈ V
  rw [e,Point.slash_z, j_sl, Point.step_z]
  exact hecke hz h

lemma whole (hz : j z ∈ V) (γ) (hγ : WholeAd (GLQr.ad γ)) :
    j (GLQr.real γ • z) ∈ V := by
  obtain ⟨M,h⟩ := whole_ad.mp hγ
  have e : GLQr.real γ = realGL M h.pos := by
    ext; simp [realGL_val, h.entry]
  rw [e]; exact real hz M h.pos

lemma forward (hz : j z ∈ V) (γ) : j (GLQr.real γ • z) ∈ V := by
  obtain ⟨c,_,h⟩ := exists_scalar (GLQr.ad γ)
  obtain ⟨δ,e⟩ := exists_central c⁻¹
  have ha (w : ℍ) : GLQr.real δ • w = w := by
    ext
    rw [coe_smul_of_det_pos (GLQr.real_pos _), div_eq_iff (denom_ne_zero _ _)]
    generalize c⁻¹ = d at e
    simp [num,denom,e]
    exact mul_comm _ _
  rw [← ha (GLQr.real γ • z), ← mul_smul, ← map_mul]
  apply whole hz
  rw [map_mul, ad_z _ δ e]
  intro q
  rw [sm_central_mul]
  simp [h,ne_of_gt (GLq.sm_pos ..)]

public theorem assemblyStep : IntegralJ :=
  fun γ _ _ => ⟨(forward · γ), fun hz => by simpa using forward hz γ⁻¹⟩

end OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization.IntegralJ
