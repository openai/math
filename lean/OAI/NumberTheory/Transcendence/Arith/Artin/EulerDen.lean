module

public import OAI.NumberTheory.Transcendence.Arith.Artin.EulerInduction
public import OAI.NumberTheory.Transcendence.Arith.Artin.Complex

/-!
# Denominators of Euler factors

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith NumberField Polynomial
namespace Artin

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  (A : Artin qbar (GK K)) (v : FinPlace K) (s : ℂ)

namespace Euler

lemma isMultiplicative_eulerDen :
    IsMultiplicative (fun A : Artin qbar (GK K) => A.eulerDen v s) where
  base := by rw [eulerDen,(isMultiplicative_localPoly v).base,eval₂_one]
  congr h := by rw [eulerDen,eulerDen,(isMultiplicative_localPoly v).congr h]
  prod A B := by rw [eulerDen,eulerDen,eulerDen,(isMultiplicative_localPoly v).prod,eval₂_mul]

lemma eulerDen_char (χ : CFT.GalChar K) :
    χ.toArtin.eulerDen v s =
      1 - (χ.atPrime v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s) := by
  rw [eulerDen,localPoly_char,eval₂_sub,eval₂_one,eval₂_mul,eval₂_C,eval₂_X]
  rfl

lemma eulerDen_ind (e : K ≤ L) (B : Artin qbar (GK L)) :
    (B.ind e).eulerDen v s = ∏ w ∈ above e v, B.eulerDen w s := by
  rw [eulerDen, localPoly_ind, eval₂_finsetProd]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [eval₂_comp,eval₂_pow,eval₂_X,eulerDen,
    FinPlace.absNorm_relF ((mem_above ..).mp hw)]

  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

lemma Good.eval₂_eq {P : Polynomial qbar} (h : Good P) (z : ℂ) :
    P.eval₂ qbar.val.toRingHom z =
      (P.roots.map fun a : qbar => 1 - (a : ℂ)⁻¹ * z).prod := by
  conv_lhs => rw [h.factor]
  rw [eval₂_multiset_prod,Multiset.map_map]
  simp

lemma Good.norm_of_mem_roots {P : Polynomial qbar} (h : Good P) {a} (ha : a ∈ P.roots) :
    ‖(a : ℂ)‖ = 1 :=
  (h.finite_of_mem_roots ha).norm_eq_one

lemma Good.eval₂_ne {P : Polynomial qbar} (h : Good P) (z : ℂ) (hz : ‖z‖ ≠ 1) :
    P.eval₂ qbar.val.toRingHom z ≠ 0 := by
  rw [h.eval₂_eq]
  intro he
  obtain ⟨a,ha,e⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp he)
  have := congrArg norm (sub_eq_zero.mp e).symm
  rw [norm_mul,norm_inv,h.norm_of_mem_roots ha,inv_one,one_mul,norm_one] at this
  exact hz this

lemma eulerDen_ne (hs : s.re ≠ 0) : A.eulerDen v s ≠ 0 := by
  have h := HeightOneSpectrum.one_lt_absNorm v
  have hm : StrictMono (fun x : ℝ => (v.asIdeal.absNorm : ℝ) ^ x) :=
    fun _ _ he => Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast h) he
  apply (A.good_localPoly v).eval₂_ne
  rw [Complex.norm_natCast_cpow_of_pos (lt_trans zero_lt_one h),Complex.neg_re]
  exact fun he => neg_ne_zero.mpr hs (hm.injective (he.trans (Real.rpow_zero _).symm))

end Euler

end Artin

end OAI.NumberTheory.Transcendence
