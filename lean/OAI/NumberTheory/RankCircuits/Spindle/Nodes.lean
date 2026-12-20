module

public import OAI.NumberTheory.RankCircuits.Spindle.Loom
import OAI.LinearAlgebra.TensorProduct.Induction

/-! # Branch nodes and overlap exponents -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spindle

open Surface NumberField WPrism Real

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinEmb K p} {J : ℤ}

local notation "R" => Surface p (period K p)
local notation "T" => Over K R
local notation "G" => Gal(K/ℚ)
local notation "q" => (p.val : ℝ)

namespace Loom
variable (P : Loom v J)
local notation "U" => (Over.ofL K u : T)

def eval (i : Node K J) : T →+* Cp p := Over.lift (P.ζ i.1) ((PrismRaw.changeColor v i.2).comp (algebraMap _ _))

@[simp] lemma eval_ofL (i) (x) : P.eval i (Over.ofL K x) = P.ζ i.1 x :=
  Over.lift_ofL ..

@[simp] lemma eval_ofR (i) (x) : P.eval i (Over.ofR _ x) = v (i.2 x) :=
  Over.lift_ofR ..

lemma eval_same_shift (j σ τ) :
    P.eval (j,σ) (P.β (j,τ)) = v (P.t - (σ * τ⁻¹) P.t) := by
  rw [β,map_sub,eval_ofL,eval_ofR,map_sub,P.ζ_mark]; rfl

lemma eval_zero (i) : P.eval i (P.β i) = 0 := by
  obtain ⟨_,_⟩ := i
  rw [eval_same_shift,mul_inv_cancel]
  simp

private lemma at_eval (i) (x) : Over.atColor (P.ζ i.1) v i.2 x = P.eval i x := by
  induction x using TensorProduct.inductionWithZero with
  | zero => simp
  | add x y h g => simp [h,g]
  | tmul a b => rw [Over.atColor_tmul,eval,Over.lift_tmul]; rfl

lemma beta_dvd (i) (x) : P.β i ∣ x ↔ P.eval i x = 0 := by
  rw [← P.at_eval]
  exact Over.dvd_of_color _ v _ (P.strand i.1).regular (P.strand i.1).dvd
    (fun σ => P.β (i.1,σ)) (P.prod_beta _)
    (fun σ => (P.at_eval (i.1,σ) _).trans (P.eval_zero _)) i.2 x


lemma beta_factor (i) : P.β i ∣ Over.ofL K (P.Xi i.1) := by
  rw [← P.prod_beta]
  exact Finset.dvd_prod_of_mem (fun σ => P.β (i.1,σ)) (Finset.mem_univ i.2)

lemma beta_reg (i) : IsRegular (P.β i) := by
  obtain ⟨x,e⟩ := P.beta_factor i
  have h := Over.regular_ofL K (P.strand i.1).regular
  rw [e] at h
  exact h.of_mul_left

lemma U_not (i) : ¬ P.β i ∣ U := by
  rw [P.beta_dvd,eval_ofL]; exact norm_pos_iff.mp (P.ρ_pos _)

lemma p_not (i) : ¬ P.β i ∣ (p.val:T) := by
  rw [P.beta_dvd,map_natCast]; exact (W.p_unit p).ne_zero

lemma eval_range (i) (x) : P.eval i x ∈ (P.ζ i.1).range := by
  induction x using TensorProduct.inductionWithZero with
  | zero => simp
  | add x y h g => rw [map_add]; exact add_mem h g
  | tmul a b =>
    rw [← Over.ofL_mul_ofR,map_mul,eval_ofL,eval_ofR]
    exact mul_mem ⟨_,rfl⟩ (P.ζ_lifts _ _ (finEmb_norm_le_one (padTwist v i.2) b))


lemma eval_bound (i) (x) : ‖P.eval i x‖ ≤ 1 := by
  obtain ⟨a,e⟩ := P.eval_range i x
  rw [← e]
  exact (P.strand _).bound _

lemma beta_unit (i) (x) (h : ‖P.eval i x‖ = 1) : ∃ y, P.β i ∣ x*y - 1 := by
  obtain ⟨a,e⟩ := P.eval_range i x
  obtain ⟨b,eq⟩ := (((P.strand _).unit_norm a).mpr (e ▸ h)).exists_right_inv
  exact ⟨Over.ofL K b,(P.beta_dvd ..).mpr (by
    rw [map_sub,map_one,map_mul,eval_ofL,← e,← map_mul,eq,map_one,sub_self])⟩


lemma pair (i) (x y) :
    x ∈ Ideal.span {P.β i,y} ↔ ‖P.eval i x‖ ≤ ‖P.eval i y‖ := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨a,b,rfl⟩
    rw [map_add,map_mul,eval_zero,mul_zero,zero_add,map_mul,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (P.eval_bound _ _)
  intro h
  obtain ⟨a,ea⟩ := P.eval_range i x
  obtain ⟨b,eb⟩ := P.eval_range i y
  obtain ⟨c,ec⟩ := (P.strand _).quotient a b (by rwa [ea,eb])
  obtain ⟨d,e⟩ : P.β i ∣ x - Over.ofL K c * y := by
    rw [P.beta_dvd,map_sub,map_mul,eval_ofL,ec,ea,eb,sub_eq_zero]
    by_cases hy : P.eval i y = 0
    · simp [hy] at h; simp [hy,h]
    · rw [div_mul_cancel₀ _ hy]
  exact ⟨d,Over.ofL K c, by rw [mul_comm d,← e,sub_add_cancel]⟩

open IsLocalRing

lemma beta_card (i) :
    Nat.card (T ⧸ Ideal.span {P.β i,U}) = Nat.card (R ⧸ maximalIdeal R) := by
  let g := (Ideal.Quotient.mk (Ideal.span {P.β i,U})).comp (Over.ofL K)
  have hs : Function.Surjective g := by
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a,e⟩ := P.eval_range i x
    exact ⟨a,Ideal.Quotient.eq.mpr ((P.pair ..).mpr (by simp [e]))⟩


  have hk : RingHom.ker g = maximalIdeal R := by
    ext x
    rw [RingHom.mem_ker,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,P.pair,
      eval_ofL,eval_ofL]
    constructor
    · intro h hu
      exact (h.trans_lt (P.ρ_lt _)).ne (((P.strand _).unit_norm _).mp hu)
    intro h
    obtain ⟨a,b,rfl⟩ := (P.strand i.1).peel x h
    rw [map_add,map_mul,map_mul,(P.strand _).zero,zero_mul,add_zero,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((P.strand _).bound _)
  rw [← hk]
  exact Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv.symm

lemma eval_ne {i k} (hne : i ≠ k) : P.eval i (P.β k) ≠ 0 := by
  by_cases he : i.1 = k.1
  · obtain ⟨j,σ⟩ := i; obtain ⟨j',τ⟩ := k
    change j = j' at he; subst j'
    rw [eval_same_shift,map_ne_zero,sub_ne_zero]
    intro h
    have hp := (Field.primitive_element_iff_algHom_eq_of_eval ℚ K (Normal.splits inferInstance)
      (P.t : K) 1).mp P.primitive (σ * τ⁻¹).toAlgHom h
    have he : σ * τ⁻¹ = 1 := by ext x; exact DFunLike.congr_fun hp.symm x
    exact hne (Prod.ext rfl (mul_inv_eq_one.mp he))
  intro h
  obtain ⟨z,ez⟩ := P.beta_factor k
  have hp := P.Xi_cross he
  rw [← eval_ofL P i,ez,map_mul,h,zero_mul,norm_zero] at hp
  exact (pow_pos (P.ρ_pos _) _).ne hp


private lemma has_overlap {i k} (hne : i ≠ k) :
    ∃ (n : ℕ) (a : R), IsUnit a ∧ P.β i ∣ P.β k - U ^ n * Over.ofL K a := by
  obtain ⟨b,e⟩ := P.eval_range i (P.β k)
  obtain ⟨n,a,ha,h⟩ := (P.strand _).normalized b (e ▸ P.eval_ne hne)
  exact ⟨n,a,ha,(P.beta_dvd ..).mpr (by simp [← e,h])⟩

@[no_expose] def overlap (i k : Node K J) : ℕ := by
  classical
  exact if h : i = k then 0 else (P.has_overlap h).choose

lemma overlap_self (i) : P.overlap i i = 0 := by simp [overlap]

lemma overlap_eq {i k} (hne : i ≠ k) :
    ∃ a : R, IsUnit a ∧ P.β i ∣ P.β k - U ^ P.overlap i k * Over.ofL K a := by
  rw [overlap,dite_eq_right hne]
  exact (P.has_overlap hne).choose_spec

lemma overlap_norm {i k} (hne : i ≠ k) :
    ‖P.eval i (P.β k)‖ = P.ρ i.1 ^ P.overlap i k := by
  obtain ⟨a,h,e⟩ := P.overlap_eq hne
  rw [P.beta_dvd,map_sub,sub_eq_zero] at e
  rw [e,map_mul,map_pow,eval_ofL,eval_ofL,norm_mul,norm_pow,
    ((P.strand _).unit_norm _).mp h,mul_one,ρ]

lemma anti_ρ (j) : StrictAnti (fun n : ℕ => P.ρ j ^ n) :=
  pow_right_strictAnti₀ (P.ρ_pos _) (P.ρ_lt _)


lemma overlap_pair {i k} (hne : i ≠ k) (n : ℕ) :
    U ^ n ∈ Ideal.span {P.β i,P.β k} ↔ P.overlap i k ≤ n := by
  rw [P.pair,map_pow,eval_ofL,norm_pow,P.overlap_norm hne]
  exact (P.anti_ρ _).le_iff_ge

lemma overlap_symm (i k) : P.overlap i k = P.overlap k i := by
  by_cases h : i=k
  · rw [h]
  apply eq_of_forall_ge_iff
  intro n
  rw [← P.overlap_pair h,← P.overlap_pair (Ne.symm h),Set.pair_comm]

lemma overlap_sum_ne (j σ j') (hne : j ≠ j') :
    ∑ τ, P.overlap (j,σ) (j',τ) = P.e (max j j') := by
  apply (P.anti_ρ j).injective
  beta_reduce
  rw [← Finset.prod_pow_eq_pow_sum, ← P.Xi_cross hne, ← P.eval_ofL (j,σ), ← P.prod_beta,
    map_prod,norm_prod]
  exact Finset.prod_congr rfl fun τ _ => (P.overlap_norm (fun h => hne (congrArg Prod.fst h))).symm

lemma clash {i k} (h : 0 < P.overlap i k) : ‖P.eval i (P.β k)‖ < 1 := by
  have hne : i ≠ k := by rintro rfl; simp [overlap_self] at h
  rw [P.overlap_norm hne]
  exact pow_lt_one₀ (P.ρ_pos _).le (P.ρ_lt _) h.ne'


lemma clash_eval {i k} (h : 0 < P.overlap i k) (m : ℕ)
    (hm : k.1.val = i.1.val + m) (x : T) :
    ‖P.eval k x - P.eval i x ^ (p.val ^ m)‖ < 1 := by
  obtain ⟨a,e⟩ := P.eval_range i x
  obtain ⟨y,g⟩ : P.β i ∣ x - Over.ofL K a :=
    (P.beta_dvd ..).mpr (by simp [e])
  rw [← sub_add_sub_cancel _ (P.ζ k.1 a)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ?_ ?_)
  · rw [← P.eval_ofL k,← map_sub,g,map_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (P.eval_bound ..)).trans_lt
      (P.clash (by rwa [P.overlap_symm]))
  · obtain ⟨t,ht⟩ := residue_pow (P.map a) m
    rw [norm_sub_rev,← e]
    simp only [ζ,RingHom.comp_apply,hm]
    rw [← W.ghost_phi,← map_pow,← map_sub,ht,map_mul,map_natCast,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (W.norm_ghost_le ..)).trans_lt (cp_p_lt p)

lemma overlap_residue {i k} (h : 0 < P.overlap i k) (m : ℕ)
    (hm : k.1.val = i.1.val + m)
    (x : K) (hx : ‖v (i.2 x)‖ ≤ 1) :
    ‖v (k.2 x) - v (i.2 x) ^ (p.val ^ m)‖ < 1 :=
  padCongr_ext (v := padTwist v i.2) (w := padTwist v k.2) (pow_ne_zero _ p.prop.ne_zero)
    (fun a => by simpa using P.clash_eval h m hm (Over.ofR R a)) x hx


lemma overlap_same_norm {i k} (h : 0 < P.overlap i k) (x : K) :
    ‖v (k.2 x)‖ = ‖v (i.2 x)‖ := by
  wlog le : i.1.val ≤ k.1.val generalizing i k
  · exact (this (by rwa [P.overlap_symm]) (le_of_not_ge le)).symm
  let m := (k.1.val - i.1.val).toNat
  exact DFunLike.congr_fun (padCongr_norm (v := padTwist v i.2) (w := padTwist v k.2)
    (pow_ne_zero _ p.prop.ne_zero) (fun a =>
      P.overlap_residue h m (by omega) _ (finEmb_norm_le_one (padTwist v i.2) a))) x

lemma overlap_frob (hu : Unram K p) {i k} (h : 0 < P.overlap i k) (m : ℕ)
    (hm : k.1.val = i.1.val + m) :
    k.2 = frobeniusAt v ^ m * i.2 := by
  let τ := frobeniusAt v ^ m * i.2
  let red := Ideal.Quotient.mk (padCenter v)
  have hit (x : 𝓞 K) : red (k.2 • x) = red (τ • x) := by
    unfold τ red
    rw [mul_smul,pad_frob_iter,← map_pow,Ideal.Quotient.eq,mem_padCenter]
    change ‖v (k.2 x - i.2 x ^ _)‖ < 1
    rw [map_sub,map_pow]
    exact P.overlap_residue h m hm _ (finEmb_norm_le_one (padTwist v i.2) x)


  apply mul_inv_eq_one.mp
  apply (unram_iff_inertia v).mp hu
  apply (mem_padInertia ..).mp
  intro x
  apply Ideal.Quotient.eq.mp
  change red ((k.2 * τ⁻¹) • x) = red x
  rw [mul_smul,hit,smul_inv_smul]

end Loom
end OAI.NumberTheory.RankCircuits.Spindle
