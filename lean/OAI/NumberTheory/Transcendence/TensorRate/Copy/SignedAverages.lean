module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Signs
public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Packing

/-!
# Agreement amplification by signed averaging

An explicit orbit with prescribed mean: twirl translations of
the support, plus all pure signs fixing the support.
Then approximate that mean with few samples.

Includes adaptations from Tensor.Robust.Twirl and NoisyPrice
(arbitrary alphabet, RCLike).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy
open Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice Finset
open scoped Classical ComplexConjugate

variable {S K X : Type} [RCLike K] [Fintype X]

section

lemma fro_smul (c : K) (x : X → K) : fro (c • x) = ‖c‖ * fro x := by
  simp only [fro_norm]
  exact norm_smul c (WithLp.toLp 2 x)

lemma cosine_le (x y : X → K) : cosine x y ≤ 1 := by
  apply div_le_of_le_mul₀ (mul_nonneg (fro_nonneg x) (fro_nonneg y)) zero_le_one
  rw [fro_norm,fro_norm,finsum_eq_sum_of_fintype,one_mul]
  simpa [PiLp.inner_apply, RCLike.inner_apply,mul_comm] using
    norm_inner_le_norm (𝕜 := K) (WithLp.toLp 2 x) (WithLp.toLp 2 y)

lemma cosine_power (x y : X → K) (n : ℕ) :
    cosine (tpow x n) (tpow y n) = cosine x y ^ n := by
  rw [cosine, cosine, fro_power, fro_power, div_pow, mul_pow]
  simp only [finsum_eq_sum_of_fintype,tpow,tpi_apply,map_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum fun (_ : Fin n) i => conj (x i) * y i]
  rw [prod_const,card_univ,Fintype.card_fin,norm_pow]

omit [Fintype X] in
lemma cosine_equiv {Y : Type} (e : X ≃ Y) (x y : Y → K) :
    cosine (x ∘ e) (y ∘ e) = cosine x y := by
  unfold Function.comp
  rw [cosine,cosine,fro_equiv e _ x (fun _ => rfl),fro_equiv e _ y (fun _ => rfl)]
  exact congrArg (fun z : K => ‖z‖ / _) (finsum_comp_equiv e (f := fun i => conj (x i) * y i))

variable {I : Type} [Fintype I] [Nonempty I]
  {f : I → X → K} {m : X → K}

open scoped BigOperators
lemma energy_translate (hm : ∀ x, 𝔼 s, f s x = m x) (U : X → K) :
    (𝔼 s, fro (f s + U) ^ 2) =
      fro (m + U)^2 + (𝔼 s, fro (f s)^2) - fro m ^ 2 := by
  simp only [fro_sq, Finset.expect_sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have re (v : I → K) : (𝔼 i, RCLike.re (v i)) = RCLike.re (𝔼 i, v i) :=
    (map_expect (RCLike.reCLM.toLinearMap.restrictScalars NNRat) v _).symm
  simp only [Pi.add_apply,← RCLike.normSq_eq_def',RCLike.normSq_add,
    expect_add_distrib,Fintype.expect_const, ← mul_expect,re,← expect_mul,hm]
  ring

lemma draw (hm : ∀ x, 𝔼 s, f s x = m x) (k : ℕ) :
    ∃ v : Fin k → I, fro (k • m - ∑ i, f (v i))^2 ≤ k * 𝔼 s, fro (f s)^2 := by
  suffices ∃ v : Fin k → I, fro ((∑ i, f (v i)) - k • m)^2 ≤ k * 𝔼 s, fro (f s)^2 by
    refine this.imp fun v h => ?_
    simpa [fro_norm,norm_sub_rev] using h
  induction k with
  | zero => exact ⟨Fin.elim0, by simp [fro_norm]⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    let U := (∑ i, f (v i)) - k • m - m
    have hs : (𝔼 s, fro (f s + U)^2) ≤ ((k+1 : ℕ) : ℝ) * 𝔼 s, fro (f s)^2 := by
      rw [energy_translate hm,Nat.cast_add,Nat.cast_one]
      simp only [U, add_sub_cancel]
      nlinarith
    obtain ⟨s, _, hs⟩ := exists_le_of_expect_le univ_nonempty hs
    refine ⟨Fin.cons s v, ?_⟩
    rw [Fin.sum_univ_succ, add_smul, one_smul]
    simpa [U, ← sub_sub, add_sub_assoc] using hs

end

open scoped BigOperators
namespace Spin

variable (b : Bundle S) [∀ j, AddCommGroup (b.A j)]

def Group : AddSubgroup b.Index where
  carrier := {x | b.Agree x}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hx hy j i k => congrArg₂ (·+·) (hx j i k) (hy j i k)
  neg_mem' := fun hx j i k => congrArg (-·) (hx j i k)

abbrev Signs (b : Bundle S) (K : Type) [RCLike K] := PureSigns K b.layout {x | b.Agree x}

omit [∀ j, AddCommGroup (b.A j)] in
lemma parity (i : b.Index) : (𝔼 s : Signs b K, s.val i) = b.Y K i := by
  rw [b.Y_apply]
  split
  · rename_i h
    simp [PureSigns.keep, h]
  rename_i h
  unfold Bundle.Agree at h
  push Not at h
  obtain ⟨j,a,c,h⟩ := h
  let f (d : b.P j) (x : b.Index) : K := if x j d = i j a then -1 else 1
  have fp d : b.layout.Pure (f d) :=
    Layout.At.pure (s := b.loc j d) (fun x y e => by simp only [f,e j d rfl])
  have fs d x : f d x ^ 2 = 1 := by unfold f; split <;> simp
  let u : Signs b K :=
    ⟨fun x => f a x * f c x,by simp [mul_pow,fs],(fp a).mul (fp c),fun x hx => by
      simp [f,hx j a c,←sq]⟩
  have ui : u.val i = -1 := by simp [u,f,h.symm]
  have t := PureSigns.invariant u (fun v => v.val i)
  simp only [PureSigns.toggle, ui, mul_neg_one,sum_neg_distrib] at t
  rw [expect_eq_sum_div_card, neg_eq_self.mp t, zero_div]

def spin (x : b.Index → K) (s : Group b × Signs b K) (i : b.Index) :=
  x (i + s.1.val) * s.2.val i

lemma cheap (x : b.Index → K) (s) (c : K) :
    (tensorObj b.layout x).Res (tensorObj b.layout (c • spin b x s)) := by
  refine res_mask (f := (· + s.1.val)) ?_ (s.2.pure.mul (b.layout.pure_const c)) ?_
  · intro a k l h j i e
    exact congrArg (· + s.1.val j i) (h j i e)
  · intro i
    simp only [Pi.smul_apply,smul_eq_mul,spin]
    ring

lemma norm (x : b.Index → K) (s) : fro (spin b x s) = fro x := by
  simp [fro,spin,PureSigns.norm]
  exact congrArg Real.sqrt (finsum_comp_equiv (Equiv.addRight s.1.val) (f := fun i => ‖x i‖ ^ 2))

def coeff (x : b.Index → K) := 𝔼 i : Group b, x i.val

lemma mean (x : b.Index → K) (i : b.Index) :
    (𝔼 s, spin b x s i) = coeff b x * b.Y K i := by
  rw [← univ_product_univ,expect_product]
  simp_rw [spin,← mul_expect,parity,← expect_mul]
  rw [b.Y_apply]
  split
  · rename_i h
    rw [show _ = coeff b x from Fintype.expect_equiv
      (Equiv.addLeft (⟨i,h⟩ : Group b)) _ _ _]
    exact fun _ => rfl
  · simp

lemma norm_coeff {x : b.Index → K} (h : 0 < cosine x (b.Y K)) :
    0 < ‖coeff b x‖ ∧ cosine x (b.Y K) * fro x = ‖coeff b x‖ * fro (b.Y K) := by
  have q : fro (b.Y K) ^ 2 = Fintype.card (Group b) := by
    rw [fro_sq]
    simp [b.Y_apply,apply_ite (‖·‖),ite_pow]
    exact (Fintype.card_subtype (· ∈ Group b)).symm
  have dot : (∑ᶠ i, conj (x i) * b.Y K i) =
      conj (coeff b x * Fintype.card (Group b)) := by
    rw [coeff,expect_eq_sum_div_card,card_univ,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    rw [finsum_eq_sum_of_fintype,map_sum]
    rw [← Fintype.sum_subtype_add_sum_subtype (p := fun i => i ∈ Group b)]
    rw [sum_eq_zero (f := fun i : {i // i ∉ Group b} => conj (x i) * b.Y K i),add_zero]
    · refine sum_congr rfl fun i _ => ?_
      rw [b.Y_apply,ite_eq_left (show b.Agree i.val from i.prop),mul_one]
    · intro i _
      rw [b.Y_apply,ite_eq_right (show ¬ b.Agree i.val from i.prop),mul_zero]
  have hf : 0 < fro (b.Y K) := fro_pos (b.Y_ne K)
  rw [cosine,dot,RCLike.norm_conj,norm_mul, RCLike.norm_natCast,← q] at h ⊢
  have hx := (fro_nonneg x).lt_of_ne (fun e => by rw [←e] at h; simp at h)
  constructor
  · exact (norm_nonneg _).lt_of_ne (fun e => by rw [←e] at h; simp at h)
  · field_simp

end Spin

lemma sample {b : Bundle S} {s} (hs : b.On s)
    {x : b.Index → K} (h : 0 < cosine x (b.Y K))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ z : b.Index → K, fro (b.Y K - z) ≤ δ * fro (b.Y K) ∧
      ∀ p : Price K S,
        Fits p (tensorObj b.layout z) (p (tensorObj b.layout x) +
          wid p s * (Real.logb 2 ((cosine x (b.Y K)^2)⁻¹) +
                      Real.logb 2 (δ⁻¹ ^ 2 + 1))) := by
  let : ∀ j, AddCommGroup (b.A j) := fun j => (Fintype.equivFin (b.A j)).addCommGroup
  let g := cosine x (b.Y K)
  change 0 < g at h
  let n := ⌈δ⁻¹ ^ 2 * (g^2)⁻¹⌉₊
  have hn : 0 < n := by unfold n; positivity
  have nk : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let c := Spin.coeff b x
  obtain ⟨hc,eq⟩ : 0 < ‖c‖ ∧ g * fro x = ‖c‖ * _ := Spin.norm_coeff b h
  let f j := ((n:K)⁻¹ * c⁻¹) • Spin.spin b x j
  obtain ⟨v,hv⟩ := draw (f := f) (m := (n:K)⁻¹ • b.Y K) (by
    intro i
    simp only [f,Pi.smul_apply,smul_eq_mul,← mul_expect,Spin.mean]
    rw [mul_assoc,inv_mul_cancel_left₀ (norm_pos_iff.mp hc)]) n
  refine ⟨∑ i, f (v i),?_,fun p => ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul K, smul_smul,mul_inv_cancel₀ nk,one_smul] at hv
    apply le_of_sq_le_sq _ (mul_nonneg hd.le (fro_nonneg _))
    apply hv.trans
    simp_rw [f,fro_smul,Spin.norm,Fintype.expect_const,
      norm_mul,norm_inv,RCLike.norm_natCast,(eq_div_iff h.ne').mpr ((mul_comm _ _).trans eq)]
    have hi : δ⁻¹ ^ 2 * (g ^ 2)⁻¹ ≤ (n:ℝ) := Nat.le_ceil _
    field_simp at hi ⊢
    exact le_mul_of_one_le_left (sq_nonneg _) hi
  apply (Fits.sum (fun _ => (fits_self p _).res (Spin.cheap ..)) hs.supp).mono
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (wid_nonneg ..))
  rw [bits,Nat.card_fin, ← Real.logb_mul (by unfold g at h; positivity) (by positivity)]
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  rw [mul_comm, mul_add,mul_one]
  exact add_le_add le_rfl ((one_le_inv₀ (pow_pos h 2)).mpr (pow_le_one₀ h.le (cosine_le ..)))

end OAI.NumberTheory.Transcendence.TensorRate.Copy
