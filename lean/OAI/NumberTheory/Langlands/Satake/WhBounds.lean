module
public import OAI.NumberTheory.Langlands.Satake.WhSeries
import OAI.NumberTheory.Langlands.Satake.Cauchy.Growth
import OAI.NumberTheory.Langlands.LocalIwasawa
import OAI.NumberTheory.Langlands.MaxK
import OAI.NumberTheory.Langlands.LocalFieldModulus

/-!
# Bounds for spherical Whittaker functions

Apply scalar recurrence growth on the partition cone. Extend back
to the entire torus by translating by an appropriate scalar matrix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Satake
open MGL Finset _root_.OAI.NumberTheory.Langlands.Satake.Cauchy

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {ψ : AddCharacter K} {A : Multiset ℂ} {W : MGL n K → ℂ}

private lemma control (b : ℕ) (q : ℝ) (hq : 2 ≤ q) (ha : ∀ z ∈ A, ‖z‖ ≤ q ^ b) :
    Control n A (q ^ ((b+2)*n)) := by
  have hq1 : 1 ≤ q := by linarith
  have : 1 + q ^ b ≤ q ^ (b+1) := by
    rw [pow_succ]; nlinarith [one_le_pow₀ (n:=b) hq1]
  have hn : (n:ℝ) ≤ q ^ n :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self (n:=n) |>.le)
      (pow_le_pow_left₀ (by norm_num) hq _)
  refine ⟨one_le_pow₀ hq1, q ^ b, by positivity, ha, ?_⟩
  rw [pow_mul,show b+2 = (b+1)+1 by omega, pow_succ',mul_pow]
  gcongr


private lemma prod_control (B : ℝ) (hB : 0 ≤ B) (ha : ∀ z ∈ A, ‖z⁻¹‖ ≤ B) :
    ‖A.prod⁻¹‖ ≤ B ^ A.card := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons z A ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at ha
    rw [Multiset.prod_cons,mul_inv,norm_mul,Multiset.card_cons,pow_succ']
    exact mul_le_mul ha.1 (ih ha.2) (norm_nonneg _) hB

private def length (x : Vec n) : ℕ := ∑ i, (x i).natAbs

private lemma shift_length (x : Vec n) :
    0 ≤ (fun i => x i + length x) ∧ wt (fun i => x i + length x) ≤ (n+1:ℤ)*length x := by
  constructor
  · intro i
    have : (x i).natAbs ≤ length x :=
      single_le_sum (f:=fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    show 0 ≤ x i + length x
    omega
  · rw [wt,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      add_mul,one_mul,add_comm,add_le_add_iff_left]
    simp only [length,Nat.cast_sum,Int.natCast_natAbs]
    exact sum_le_sum fun i _ => le_abs_self _


private lemma weight_length (a : Fin n → Kˣ) :
    diagWeight a = (resCard K : ℝ) ^ length (ordTuple a) := by
  have hq : (1:ℝ) ≤ resCard K := by exact_mod_cast (one_lt_resCard K).le
  have hz : Monotone (fun z : ℤ => (resCard K : ℝ) ^ z) := fun _ _ => zpow_le_zpow_right₀ hq
  rw [diagWeight,length,← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [uvol_eq_modulus,coe_modulus_eq_zpow (a i).ne_zero,← zpow_natCast,
    Int.natCast_natAbs,ordTuple,abs_eq_max_neg,
    hz.map_max, zpow_neg, inv_inv, max_comm]

private lemma white_ord (h : HasEigen A W) (a : Fin n → Kˣ) :
    white W (unifTuple K (ordTuple a)) = white W a := by
  have hk : diag (unifTuple K (ordTuple a) / a) ∈ maxK n K := by
    apply (diag_mem_maxK _).mpr
    intro i
    rw [Pi.div_apply,Units.val_div_eq_div_val,norm_div,norm_unifTuple]
    exact div_self (norm_ne_zero_iff.mpr (a i).ne_zero)
  have := h.right (diag a) hk
  rw [← map_mul,mul_div_cancel] at this
  rw [white,white,borelDelta_unifTuple,this]


private lemma white_bound (h : SphWh ψ A W) (hw : W ≠ 0) (b : ℕ)
    (ha : ∀ z ∈ A, ‖z‖ ≤ (resCard K : ℝ) ^ b)
    (ha' : ∀ z ∈ A, ‖z⁻¹‖ ≤ (resCard K : ℝ) ^ b) (x : Vec n) :
    ‖white W (unifTuple K x)‖ ≤
      ‖W 1‖ * ((resCard K : ℝ) ^ length x) ^ ((n+1)*((b+2)*n)+b*n) := by
  let q : ℝ := resCard K
  have hq : 2 ≤ q := by dsimp [q]; exact_mod_cast (show 2 ≤ _ from one_lt_resCard K)
  let y : Vec n := fun i => x i + length x
  have he : white W (unifTuple K x) = whSeq W y * A.prod⁻¹ ^ length x := by
    rw [whSeq,ite_eq_left (shift_length x).1,white_scale h.eigen x, inv_pow,mul_comm,
      inv_mul_cancel_left₀ (pow_ne_zero _ (h.eigen.prod_ne hw))]
  rw [he,norm_mul,norm_pow,pow_add,← mul_assoc]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · let c := control (n:=n) b q hq ha
    refine (h.series.bound c y).trans ?_
    rw [whSeq_zero]
    gcongr
    refine (zpow_le_zpow_right₀ c.one_le (shift_length x).2).trans_eq ?_
    norm_cast
    push_cast
    rw [←pow_mul,←pow_mul]
    congr 1
    ring
  · rw [pow_right_comm,pow_mul q]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.eigen.card ▸ prod_control _ (by positivity) ha') _


private lemma diag_bound (h : SphWh ψ A W) (b : ℕ)
    (ha : ∀ z ∈ A, ‖z‖ ≤ (resCard K : ℝ) ^ b)
    (ha' : ∀ z ∈ A, ‖z⁻¹‖ ≤ (resCard K : ℝ) ^ b) (a : Fin n → Kˣ) :
    ‖W (diag a)‖ ≤ ‖W 1‖ * diagWeight a ^ growthExponent n b := by
  by_cases hw : W = 0
  · simp [hw]
  rw [white_val (W:=W),norm_mul,mul_comm,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    growthExponent,pow_add,← mul_assoc]
  have hp := diagWeight_pos a
  refine mul_le_mul ?_ (sqrt_borelDelta_le a) (by positivity) (by positivity)
  rw [← white_ord h.eigen,weight_length]
  exact white_bound h hw b ha ha' _

theorem SphWh.est_proof (h : SphWh ψ A W) : WhEst A W where
  ratios := h.dominant
  bound := diag_bound h
  zero hz := by
    classical
    obtain ⟨c,hc⟩ := ((A.toFinset.finite_toSet).image (fun z => max ‖z‖ ‖z⁻¹‖)).bddAbove
    obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt c (show (1:ℝ) < resCard K by
      exact_mod_cast one_lt_resCard K)
    have he z (hz : z ∈ A) := max_le_iff.mp ((hc ⟨z,by simpa, rfl⟩).trans hb.le)
    funext g
    obtain ⟨u,a,k,rfl⟩ := iwasawa g
    have ha : W (diag a) = 0 := by
      simpa [hz] using diag_bound h b (fun z e => (he z e).1) (fun z e => (he z e).2) a
    rw [h.eigen.right _ k.2,h.wh u,ha,mul_zero]; rfl

end OAI.NumberTheory.Langlands.Satake
