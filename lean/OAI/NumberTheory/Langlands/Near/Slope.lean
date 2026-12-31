module

public import OAI.NumberTheory.Langlands.Near.Spin
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Norm of fractional polynomials
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands

open FF

variable {p : ℕ} [Fact p.Prime]

lemma snow_primitive {N : ℕ} (hn : N ≠ 0) (hc : p.Coprime N) :
    ∃ z : Snow p, IsPrimitiveRoot z N := by
  have : NeZero N := ⟨hn⟩
  obtain ⟨r,hr⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Cp p) N
  let m := p ^ (N.totient-1)
  have phi : m * p = p ^ N.totient := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))]
  have inv : r ^ (m*p) = r := by
    have e (k) : r ^ (k%N) = r ^ k := by
      conv_rhs => rw [← Nat.mod_add_div k N]
      rw [pow_add,pow_mul,hr.pow_eq_one,one_pow,mul_one]
    rw [← e, phi, show _ = 1%N from Nat.ModEq.pow_totient hc,e,pow_one]
  let x : Fl p :=
    ⟨fun n => r ^ m ^ n, fun n => by
      rw [← pow_mul,pow_succ,mul_assoc,mul_comm _ (m*p),pow_mul, inv]⟩
  have xn : x ^ N = 1 :=
    Tilt.ext fun n => by
      rw [Tilt.val_pow,Tilt.val_one]
      change (r ^ m ^ n) ^ N = _
      rw [pow_right_comm,hr.pow_eq_one,one_pow]
  have xb : ‖x‖ ≤ 1 :=
    (pow_le_one_iff_of_nonneg (norm_nonneg _) hn).mp (by rw [← norm_pow,xn,norm_one])
  let z : Snow p := ⟨x,xb⟩
  have e : melt 0 z = r := by change r ^ m ^ 0 = _; simp
  refine ⟨z,Subtype.ext xn,fun k hk => hr.dvd_of_pow_eq_one k ?_⟩
  rw [← e, ← map_pow,hk,map_one]

lemma chill_surj (m : ℕ) : Function.Surjective (chill (p:=p) m) :=
  fun x => ⟨x ^ p ^ m, ext_melt fun n => by
    rw [melt_chill,map_pow,Nat.add_comm m,melt_pow]⟩

variable [Theory] {I : Region} [I.IsBounded] {H : Type}

variable (p I H)

lemma ridge_root (m k : ℕ) :
    ridge p I H (m+k) ^ p ^ k = ridge p I H m := by
  refine Row.ext fun t => ?_
  rw [Row.pow_apply,ridge_apply,ridge_apply,← map_pow]
  congr 1
  refine ext_melt fun n => ?_
  rw [map_pow,melt_chill,melt_chill,Nat.add_right_comm m,melt_pow]

lemma ridge_pow (m : ℕ) : ridge p I H m ^ p ^ m = ridge p I H 0 := by
  simpa using ridge_root p I H 0 m

open Polynomial Filter

def levelslope (m : ℕ) : Subalgebra (Glass p I) (FieldRow p I H) :=
  (aeval (ridge p I H m)).range

lemma slope_gen (m) : ridge p I H m ∈ levelslope p I H m :=
  ⟨Polynomial.X,aeval_X _⟩

variable {p I H}

lemma slope_eval (m : ℕ) {A : Subalgebra (Glass p I) (FieldRow p I H)}
    (h : ridge p I H m ∈ A) (P : (Glass p I)[X]) :
    aeval (ridge p I H m) P ∈ A := by
  induction P using Polynomial.induction_on' with
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | monomial n a =>
    rw [aeval_monomial]
    exact A.smul_mem (pow_mem h _) _

lemma eval_shelf (m) (P : (Glass p I)[X]) :
    aeval (ridge p I H m) P ∈ shelf p I H :=
  slope_eval _ (ridge_shelf p I H m) P

lemma slope_mono : Monotone (levelslope p I H) := by
  rintro m n le _ ⟨P,rfl⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  exact slope_eval _ (by rw [← ridge_root _ _ _ m k]; exact pow_mem (slope_gen p I H _) _) P

lemma slope_big : shelf p I H ≤ (iSup (levelslope p I H)).topologicalClosure :=
  shelf_le (Subalgebra.isClosed_topologicalClosure _) fun m =>
    Subalgebra.le_topologicalClosure _ (le_iSup (levelslope p I H) m (slope_gen p I H m))

lemma slope_approx {f} (hf : f ∈ shelf p I H) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ m in atTop, ∃ P : (Glass p I)[X], ‖f - aeval (ridge p I H m) P‖ ≤ r := by
  have v : f ∈ closure (↑(iSup (levelslope p I H)) : Set (FieldRow p I H)) := slope_big hf
  rw [Subalgebra.coe_iSup_of_directed slope_mono.directed_le] at v
  obtain ⟨g,hg,d⟩ := Metric.mem_closure_iff.mp v r hr
  obtain ⟨m,h⟩ := Set.mem_iUnion.mp hg
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨P,rfl⟩ := slope_mono hn h
  rw [dist_eq_norm] at d
  exact ⟨P,d.le⟩

lemma slope_zero (h : H) (m : ℕ) (P : (Glass p I)[X]) :
    aeval (ridge p I H m) P (0,h) = P.coeff 0 := by
  rw [coeff_zero_eq_eval_zero, ← Row.eval_apply, ← aeval_algHom_apply,
    Row.eval_apply,ridge_apply,chill_zero,map_zero]
  rfl

variable [Nonempty H]

lemma slope_le (m : ℕ) (P : (Glass p I)[X]) {r : ℝ} (h : ∀ i, ‖P.coeff i‖ ≤ r) :
    ‖aeval (ridge p I H m) P‖ ≤ r := by
  rw [← P.sum_monomial_eq, Polynomial.sum, map_sum]
  refine NA.sum_le ((norm_nonneg _).trans (h 0)) fun i _ => ?_
  rw [aeval_monomial]
  exact (norm_smul_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (tidy_pow (ridge_le ..) _)).trans (h i))

namespace Gaps

variable {K : ℝ} (gap : Gaps p I K)
include gap

lemma control (m) : Control (ridge p I H m) := by
  refine fourier_control p fun N hn hc => ?_
  obtain ⟨z,hz⟩ := snow_primitive hn hc
  refine ⟨ice I z,hz.map_of_injective gap.injective,fun i => ?_⟩
  rw [← map_pow]
  obtain ⟨t,e⟩ := chill_surj m (z^i)
  exact ⟨ice_le ..,(t,Classical.ofNonempty),by rw [ridge_apply,e]⟩

lemma ridge_mul {f} (hf : f ∈ shelf p I H) (k : ℕ) :
    ‖ridge p I H 0 ^ k * f‖ = ‖f‖ := by
  apply le_antisymm
  · exact (norm_mul_le ..).trans
      (mul_le_of_le_one_left (norm_nonneg _) (tidy_pow (ridge_le ..) k))
  have v : f ∈ closure (↑(iSup (levelslope p I H)) : Set (FieldRow p I H)) :=
    slope_big hf
  rw [Subalgebra.coe_iSup_of_directed slope_mono.directed_le] at v
  refine closure_minimal (t := {g | ‖g‖ ≤ ‖ridge p I H 0 ^ k * g‖}) ?_
    (isClosed_le (by fun_prop) (by fun_prop)) v
  intro g h
  obtain ⟨m,P,rfl⟩ := Set.mem_iUnion.mp h
  refine slope_le m P fun i => ?_
  have b := gap.control (H:=H) m (X^(p^m*k)*P) (i + p^m*k)
  rwa [coeff_X_pow_mul,map_mul,map_pow,aeval_X,pow_mul,ridge_pow] at b

end Gaps
end OAI.NumberTheory.Langlands.Near
