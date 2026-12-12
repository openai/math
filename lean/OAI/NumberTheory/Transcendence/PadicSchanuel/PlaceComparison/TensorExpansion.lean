module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.TensorHeightBudget

/-!
# Local tensor representations from encoded vectors

Restriction to the reading coordinates and division by the encoding
power of p transfer the height bounds to the decoded vectors. The local
representations use the measured tensors and their coefficients.

The argument adapts `Schanuel.Places.TensorPowers`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Tensor OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places ProductFormula
open Real

variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]

namespace TensorEncoding

variable (D : TensorEncoding p X) {n : ℕ}

public abbrev PowerIndex (n : ℕ) := Fin n × Fin D.m

public lemma card_powerIndex_mul :
    (Fintype.card (D.PowerIndex n) : ℝ) * D.ε = n * (D.m * D.ε) := by
  simp [PowerIndex, mul_assoc]

public lemma word_count {J : Type} [Fintype J]
    (h : (Fintype.card J : ℝ) ≤ exp (D.m * D.ε)) :
    (Fintype.card (Fin n → J) : ℝ) ≤ exp (Fintype.card (D.PowerIndex n) * D.ε) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, card_powerIndex_mul, exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) h n

section Decoder

variable {K : Type} [Field K]

/-- Decoder, generic in field to commute with embeddings. -/
public def decode :
    ((Fin n → D.EncodedIndex) → K) →ₗ[K] ((D.PowerIndex n → X) → K) where
  toFun g w := ((p : K) ^ (D.denominatorPower * n))⁻¹ * g (fun j => D.select (fun i => w (j,i)))
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

lemma decode_sigma [CharZero K] (σ : ℂ ≃ₐ[ℚ] K) (g : (Fin n → D.EncodedIndex) → ℂ) :
    σ ∘ D.decode g = D.decode (σ ∘ g) := by
  funext w
  change σ (_ * _) = _ * _
  rw [map_mul, map_inv₀, map_pow, map_natCast]
  rfl

lemma decode_tpi [CharZero K] {y : Fin n → D.EncodedIndex → K}
    (c : Fin n → K) (x : Fin n → X → K)
    (eq : ∀ j w, y j (D.select w) = (p : K)^D.denominatorPower * (c j * tpow (x j) D.m w)) :
    D.decode (tpi y) = (∏ j, c j) • tpi (fun i : D.PowerIndex n => x i.1) := by
  funext w
  change _ * tpi y _ = (∏ j, c j) * (∏ i : D.PowerIndex n, x i.1 (w i))
  rw [tpi_apply, Fintype.prod_prod_type]
  simp only [eq, tpow_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul]
  exact inv_mul_cancel_left₀
    (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) _

end Decoder

/-! ### Decoding at arch -/

lemma decode_arch (τ : Arch) :
    D.decode (tpow (τ ∘ D.encodedVector) n) =
      ((D.t.d : ℂ) ^ n) • tpi (fun _ : D.PowerIndex n => τ ∘ D.x) := by
  rw [show (D.t.d : ℂ) ^ n = ∏ _ : Fin n, (D.t.d : ℂ) by simp]
  exact D.decode_tpi _ (fun _ => τ ∘ D.x)
    (fun _ w => by simp only [Function.comp_apply, encodedVector_select, tpow_apply,
      map_mul, map_pow, map_prod, map_natCast, mul_assoc])

public lemma decode_encodedVector :
    D.decode (tpow D.encodedVector n) =
      ((D.t.d : ℂ) ^ n) • tpi (fun _ : D.PowerIndex n => D.x) :=
  D.decode_arch 1

lemma eu_arch (τ : Arch) :
    eu (D.decode (tpow (τ ∘ D.encodedVector) n)) = exp (n * D.archHeight τ) := by
  rw [decode_arch, eu_smul, norm_pow, Complex.norm_natCast, eu_tpi, Finset.prod_const,
    Finset.card_univ, archHeight, exp_nat_mul, exp_add, exp_nat_mul,
    exp_log (D.eu_x_pos τ), exp_log (Nat.cast_pos.mpr D.t.dpos), mul_pow]
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm n, pow_mul, mul_comm]

lemma arch {g : (Fin n → D.EncodedIndex) → ℂ} (cheap : D.HasHeightBound g) (σ : Arch) :
    eu (σ ∘ D.decode g) ≤ exp (Fintype.card (D.PowerIndex n) * D.ε) := by
  obtain ⟨K,_,size,τ,c,hc,r⟩ := cheap.rep σ
  rw [card_powerIndex_mul, decode_sigma, r, map_sum]
  calc
    _ ≤ _ := eu_sum ..
    _ ≤ ∑ _ : K, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
      rw [map_smul, eu_smul, eu_arch]
      by_cases z : c k = 0
      · simp [z]
      refine (mul_le_mul_of_nonneg_right (hc k z).2 (exp_pos _).le).trans ?_
      rw [mul_neg, ← exp_add, neg_add_cancel, exp_zero]
    _ ≤ _ := by simpa using size

/-! ### Expansion in atom products at paid places -/

variable (σ : PadicAlgEquiv p)

/-- Measured atom at σ. -/
def measured (j : D.measurementBasis.J) (a : D.EncodedIndex) : ℂ_[p] :=
  (σ ∘ D.encodingRow a) ⬝ᵥ D.measurementBasis.z σ j

/-- Expansion at any paid τ agreeing with σ on B. -/
lemma measured_sum (τ : PadicAlgEquiv p) (agree : ∀ a i, σ (D.encodingRow a i) = τ (D.encodingRow a i)) :
    ∃ d : D.measurementBasis.J → ℂ_[p], τ ∘ D.encodedVector = ∑ j, d j • D.measured σ j := by
  obtain ⟨c,nz,_,mem⟩ := D.exists_atom τ
  obtain ⟨d,_,e⟩ := D.measurementBasis.expand σ _ mem
  refine ⟨fun j => c⁻¹ * d j, ?_⟩
  funext a
  calc
    (τ ∘ D.encodedVector) a = (τ ∘ D.encodingRow a) ⬝ᵥ (τ ∘ D.taggedTensor) :=
      RingHom.map_dotProduct τ.toRingHom _ _
    _ = (σ ∘ D.encodingRow a) ⬝ᵥ (c⁻¹ • ∑ j, d j • D.measurementBasis.z σ j) := by
      rw [e, inv_smul_smul₀ nz]
      simp only [Function.comp_def, agree]
    _ = _ := by
      rw [Finset.smul_sum, dotProduct_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, dotProduct_smul]; rfl

lemma tpow_mem {Y J K : Type} [Fintype J] [Field K] (d : J → K) (z : J → Y → K) :
    tpow (∑ j, d j • z j) n ∈
      Submodule.span K (Set.range (fun k : Fin n → J => tpi (z ∘ k))) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun k => ∏ i, d (k i), ?_⟩
  funext w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tpi_apply, Function.comp_apply,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => d j * z j (w i))).symm

/-- A Cheap vector, at σ, expands on products of measured atoms.
Measurement rows ensure coefficients at most one. -/
lemma expand {g : (Fin n → D.EncodedIndex) → ℂ} (cheap : D.HasHeightBound g) :
    ∃ d : (Fin n → D.measurementBasis.J) → ℂ_[p], (∀ k, ‖d k‖ ≤ 1) ∧
      σ ∘ g = ∑ k, d k • tpi (D.measured σ ∘ k) := by
  have span : σ ∘ g ∈ Submodule.span ℂ_[p]
      (Set.range (fun k : Fin n → D.measurementBasis.J => tpi (D.measured σ ∘ k))) := by
    obtain ⟨K,_,_,τ,c,hc,r⟩ := cheap.rep 1
    have eq : σ ∘ g = ∑ k, σ (c k) • tpow (((τ k).trans σ) ∘ D.encodedVector) n := by
      change g = _ at r
      rw [r]
      funext w
      simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        tpow_apply, map_sum, map_mul, map_prod, AlgEquiv.trans_apply]
    rw [eq]
    refine Submodule.sum_mem _ (fun k _ => ?_)
    by_cases z : c k = 0
    · simp [z]
    obtain ⟨d,e⟩ := D.measured_sum σ ((τ k).trans σ)
      (fun a i => congrArg σ ((hc k z).1 a i))
    rw [e]
    exact Submodule.smul_mem _ _ (tpow_mem _ _)
  rw [Submodule.mem_span_range_iff_exists_fun] at span
  obtain ⟨d,e⟩ := span
  refine ⟨d, (D.measurementBasis.near σ).tensorPower.norm_coeff_le_one (fun j => ?_), e.symm⟩
  have b : ‖(σ ∘ g) (Sum.inl ∘ j)‖ ≤ 1 :=
    paid_integral σ (cheap.integral _)
  rw [← e] at b
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tpi_apply,
    Function.comp_apply, measured, encodingRow_inl] using b

lemma read_measured (j : D.measurementBasis.J) :
    ∃ (τ : PadicAlgEquiv p) (c : ℂ_[p]),
      (c ≠ 0 → CompatibleEmbeddings D.t σ τ) ∧ ‖c‖ ≤ exp (D.m * (D.b - D.f τ)) ∧
      ∀ w, D.measured σ j (D.select w) =
        (p : ℂ_[p]) ^ D.denominatorPower * (c * tpow (τ ∘ D.x) D.m w) := by
  obtain ⟨τ,c,hc,eq⟩ := D.measurementBasis.mem σ j
  let r := (σ ∘ D.t.read) ⬝ᵥ (τ ∘ D.t.emit)
  refine ⟨τ,c*r,fun nz => right_ne_zero_of_mul nz,?_,fun w => ?_⟩
  · rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun i _ => ?_))).trans hc
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (paid_integral σ (D.t.read_int i))).trans
      (paid_integral τ (D.t.emit_int i))
  · have e : (σ ∘ D.encodingRow (D.select w)) ⬝ᵥ (τ ∘ D.taggedTensor) =
        (p : ℂ_[p]) ^ D.denominatorPower * r * tpow (τ ∘ D.x) D.m w :=
      D.cross σ.toRingHom τ.toRingHom w
    rw [measured, eq, dotProduct_smul, e, smul_eq_mul]
    ring

/-! ### Decoder result -/

public lemma hasBoundedTensorExpansion {g : (Fin n → D.EncodedIndex) → ℂ} (cheap : D.HasHeightBound g) :
    HasBoundedTensorExpansion D.t D.x D.f D.b D.ε (D.decode g) where
  integral := by
    refine ⟨D.denominatorPower * n, fun w => ?_⟩
    have hp : (p : ℂ) ^ (D.denominatorPower * n) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    change IsIntegral ℤ (_ * (((p : ℂ) ^ (D.denominatorPower * n))⁻¹ * _))
    rw [mul_inv_cancel_left₀ hp]
    exact cheap.integral _
  arch := D.arch cheap
  rep σ := by
    have := D.many σ
    obtain ⟨d,bd,e⟩ := D.expand σ cheap
    choose τ c pair cost read using D.read_measured σ
    refine ⟨Fin n → D.measurementBasis.J, inferInstance, inferInstance, D.word_count D.card_measurementBasis_le,
      (fun k i => τ (k i.1)), (fun k => d k * ∏ j, c (k j)), fun k nz => ⟨?_, ?_⟩, ?_⟩
    · exact fun i => pair _ (Finset.prod_ne_zero_iff.mp
        (right_ne_zero_of_mul nz) i.1 (Finset.mem_univ _))
    · rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (bd k)).trans ?_
      rw [norm_prod, Fintype.sum_prod_type, exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] using cost (k i)
    · rw [decode_sigma, e, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, D.decode_tpi (y := D.measured σ ∘ k) (c ∘ k) (fun j => τ (k j) ∘ D.x)
        (fun j => read (k j)), smul_smul]
      rfl

end TensorEncoding
end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison
