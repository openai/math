/-
Copyright (c) 2026 Jiedong Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiedong Jiang
This file was modified.
-/

module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.BoundedTensorBases
public import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.TensorSpanningStatement
public import OAI.NumberTheory.Transcendence.Tensor.Price.Sums
-- Reuse private batch construction/lemmas for the symmetric tensor.
import all OAI.NumberTheory.Transcendence.Schanuel.Places.TensorPowers
import OAI.NumberTheory.Transcendence.Arith.Place.Value

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Tensor OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places ProductFormula
open Real

variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]

public structure TensorEncoding (p : ℕ) [Fact p.Prime] (X : Type) [Fintype X]
    [Nonempty X] [DecidableEq X] where
  μ : ProductFormula.Law p
  t : Coupling.Tags
  x : X → ℂ
  f : PadicAlgEquiv p → ℝ
  b : ℝ
  ε : ℝ
  m : ℕ
  nz : x ≠ 0
  pos : 0 < ε
  length : 0 < m
  light : PadicLogBounded f
  stable : ∀ σ τ : PadicAlgEquiv p, (∀ z, ‖σ z‖ = ‖τ z‖) → f σ = f τ
  lower : ∀ σ, (padicPlace σ).lmax x ≤ f σ
  size : 2 * Fintype.card (t.J × (X → Fin (m+1))) ≤ exp (m * ε)
  room : log t.d + log (2 * p) <
    m * (b - (μ.paid f + (μ.arch (fun σ => log (eu (σ ∘ x))) +
      μ.unpaid (fun v => (awayPlace v).lmax x))))

namespace TensorEncoding

omit [Nonempty X] in
open Filter in
public lemma block (t : Coupling.Tags) (c : ℝ) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ 2 * Fintype.card (t.J × (X → Fin (m+1))) ≤ exp (m * ε) ∧
      c < m * δ := by
  have large := (tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually
    (eventually_gt_atTop c)
  obtain ⟨m,hm,size,room⟩ := ((eventually_gt_atTop 0).and
    ((Coupling.small_shelf (X := X) t he).and large)).exists
  refine ⟨m,hm,le_trans ?_ size,room⟩
  simp only [Coupling.Shelf, Fintype.card_prod, Fintype.card_fun]
  exact mul_le_mul (by norm_num) ((le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) (by decide)))
    (by positivity) (by norm_num)

public lemma paid_integral (σ : PadicAlgEquiv p) {x : ℂ} (hx : IsIntegral ℤ x) :
    ‖σ x‖ ≤ 1 := Arith.abv_le_one_of_isIntegral (finitePlaceOfPadicEquiv σ).nonarch hx

variable (D : TensorEncoding p X)

public abbrev LetterCounts := X → Fin (D.m + 1)
public abbrev TagIndex := D.t.J × D.LetterCounts

/-- Compressed tensor. -/
public def taggedTensor : D.TagIndex → ℂ := Coupling.batch D.t D.x D.m

lemma taggedTensor_word j w : D.taggedTensor (j, wordType w) = D.t.emit j * tpow D.x D.m w :=
  Coupling.batch_word _ _ _ _ _

public lemma norm_taggedTensor_le (v : Place) (i : D.TagIndex) :
    v.abv (D.taggedTensor i) ≤ v.abv (D.t.emit i.1) * exp (D.m * v.lmax D.x) :=
  Coupling.batch_size _ _ _ _ _

public lemma norm_taggedTensor_fin_le (v : FinitePlace) (i : D.TagIndex) :
    v.abv (D.taggedTensor i) ≤ exp (D.m * (Place.fin v).lmax D.x) :=
  (D.norm_taggedTensor_le (.fin v) i).trans (mul_le_of_le_one_left (exp_pos _).le
    (Arith.abv_le_one_of_isIntegral v.nonarch (D.t.emit_int _)))

@[expose] public def atoms : Set (D.TagIndex → ℂ_[p]) :=
  {y | ∃ (τ : PadicAlgEquiv p) (c : ℂ_[p]), ‖c‖ ≤ exp (D.m * (D.b - D.f τ)) ∧
    y = c • (τ ∘ D.taggedTensor)}

lemma atoms_size {y} (hy : y ∈ D.atoms) (i : D.TagIndex) :
    ‖y i‖ ≤ exp (D.m * D.b) := by
  obtain ⟨τ,c,hc,rfl⟩ := hy
  rw [Pi.smul_apply, norm_smul]
  have h : ‖(τ ∘ D.taggedTensor) i‖ ≤ exp (D.m * (padicPlace τ).lmax D.x) :=
    D.norm_taggedTensor_fin_le (finitePlaceOfPadicEquiv τ) i
  refine (mul_le_mul hc h (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [D.lower τ]) (Nat.cast_nonneg _)

public lemma exists_atom (τ : PadicAlgEquiv p) :
    ∃ c : ℂ_[p], c ≠ 0 ∧ exp (D.m * (D.b - D.f τ)) ≤ ‖c‖ * p ∧
      c • (τ ∘ D.taggedTensor) ∈ D.atoms := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pos := zero_lt_one.trans hp
  obtain ⟨n,hn,hn'⟩ := exists_mem_Ioc_zpow (exp_pos (D.m * (D.b - D.f τ))) hp
  let c := algebraMap ℚ_[p] ℂ_[p] ((p : ℚ_[p])⁻¹ ^ n)
  have e : ‖c‖ = (p : ℝ)^n := by
    simp only [c, norm_algebraMap', norm_zpow, norm_inv, Padic.norm_p, inv_inv]
  rw [zpow_add_one₀ pos.ne', ← e] at hn'
  exact ⟨c, norm_pos_iff.mp (e.symm ▸ zpow_pos pos n), hn', τ,c,e.le.trans hn.le,rfl⟩

lemma scale_exists : Nonempty (MeasurementBasis D.atoms) := by
  have place : Nonempty (PadicAlgEquiv p) := by
    by_contra! h
    have one := D.μ.paid_one
    rw [show (fun _ : PadicAlgEquiv p => (1 : ℝ)) = 0 by ext z; exact isEmptyElim z, map_zero] at one
    exact zero_ne_one one
  refine exists_measurementBasis place.some ?_ ?_
  · exact isBounded_iff_forall_norm_le.mpr ⟨exp (D.m * D.b), fun y hy =>
      (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr (D.atoms_size hy)⟩
  · rintro g hg _ ⟨τ,c,hc,rfl⟩
    refine ⟨τ.trans g, g c, ?_, ?_⟩
    · rw [hg, D.stable (τ.trans g) τ (fun _ => hg _)]
      exact hc
    · funext i
      exact map_mul g _ _

public def measurementBasis : MeasurementBasis D.atoms := D.scale_exists.some

lemma shift_exists : ∃ n : ℕ, ‖(p : ℂ_[p])‖ ^ n * exp (D.m * D.b) ≤ 1 := by
  have h : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  exact (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).mul_const
    (exp (D.m * D.b))).eventually (ge_mem_nhds (by simp))).exists

public def denominatorPower : ℕ := D.shift_exists.choose

public abbrev EncodedIndex := D.measurementBasis.J ⊕ D.LetterCounts

public lemma card_encodedIndex_le : (Fintype.card D.EncodedIndex : ℝ) ≤ exp (D.m * D.ε) := by
  refine le_trans ?_ D.size
  rw [Fintype.card_sum, two_mul]
  norm_cast
  refine Nat.add_le_add D.measurementBasis.card ?_
  rw [Fintype.card_prod]
  exact Nat.le_mul_of_pos_left _ Fintype.card_pos

public lemma card_measurementBasis_le : (Fintype.card D.measurementBasis.J : ℝ) ≤ exp (D.m * D.ε) := by
  refine le_trans ?_ D.card_encodedIndex_le
  rw [Fintype.card_sum]
  exact_mod_cast Nat.le_add_right _ _

def read (w : D.LetterCounts) (i : D.TagIndex) : ℂ :=
  if i.2 = w then D.t.read i.1 else 0

lemma read_integral w i : IsIntegral ℤ (D.read w i) := by
  unfold read
  split
  · exact D.t.read_int _
  exact isIntegral_zero

/-- Measurement rows + scaled readouts. -/
public def encodingRow : D.EncodedIndex → D.TagIndex → ℂ
  | .inl j => D.measurementBasis.row j
  | .inr w => fun i => (p : ℂ) ^ D.denominatorPower * D.read w i

public lemma encodingRow_inl j : D.encodingRow (.inl j) = D.measurementBasis.row j := by rw [encodingRow]

public lemma good (a : D.EncodedIndex) (i : D.TagIndex) : D.encodingRow a i ∈ away p := by
  cases a with
  | inl j => exact D.measurementBasis.good j i
  | inr w =>
    rw [encodingRow]
    exact mul_mem (pow_mem (natCast_mem _ _) _) (away_of_integral (D.read_integral w i))

public lemma cost (σ : PadicAlgEquiv p) (a : D.EncodedIndex) {y} (hy : y ∈ D.atoms) :
    ‖(σ ∘ D.encodingRow a) ⬝ᵥ y‖ ≤ 2 := by
  cases a with
  | inl j => exact D.measurementBasis.cost σ j hy
  | inr w =>
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num) fun i _ => ?_
    rw [Function.comp_apply, encodingRow, map_mul, map_pow, map_natCast, norm_mul, norm_mul, norm_pow]
    refine (mul_le_mul (mul_le_of_le_one_right (by positivity)
      (paid_integral σ (D.read_integral w i))) (D.atoms_size hy i)
      (norm_nonneg _) (by positivity)).trans ?_
    exact D.shift_exists.choose_spec.trans (by norm_num)

/-- Coordinate selector for decoding. -/
@[expose] public def select (w : Fin D.m → X) : D.EncodedIndex := .inr (wordType w)

public lemma cross {K : Type} [Field K] (σ τ : ℂ →+* K) (w : Fin D.m → X) :
    (σ ∘ D.encodingRow (D.select w)) ⬝ᵥ (τ ∘ D.taggedTensor) =
      (p : K) ^ D.denominatorPower * ((σ ∘ D.t.read) ⬝ᵥ (τ ∘ D.t.emit)) *
      tpow (τ ∘ D.x) D.m w := by
  rw [dotProduct, Fintype.sum_prod_type, dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (wordType w)]
  · simp only [Function.comp_apply, select, encodingRow, read, ite_true, taggedTensor_word, tpow_apply,
      map_mul, map_prod, map_pow, map_natCast, mul_assoc]
  · intro b _ ne; simp [select, encodingRow, read, ne]
  · simp

@[expose] public def encodedVector (a : D.EncodedIndex) : ℂ := D.encodingRow a ⬝ᵥ D.taggedTensor

public lemma encodedVector_select (w : Fin D.m → X) :
    D.encodedVector (D.select w) = (p : ℂ) ^ D.denominatorPower * D.t.d * tpow D.x D.m w := by
  rw [← D.t.diagonal]
  exact D.cross (RingHom.id ℂ) (RingHom.id ℂ) w

public lemma encodedVector_ne_zero : D.encodedVector ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp D.nz
  have e : D.encodedVector (D.select (fun _ => x)) ≠ 0 := by
    rw [encodedVector_select, tpow_apply]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
        (by exact_mod_cast D.t.dpos.ne'))
      (Finset.prod_ne_zero_iff.mpr fun _ _ => hx)
  exact Function.ne_iff.mpr ⟨_,e⟩

public lemma many (τ : PadicAlgEquiv p) : Nonempty D.measurementBasis.J := by
  have qne : D.taggedTensor ≠ 0 := fun h => D.encodedVector_ne_zero (by ext; simp [encodedVector,h])
  obtain ⟨c,hc,_,mem⟩ := D.exists_atom τ
  refine D.measurementBasis.nonempty τ mem (smul_ne_zero hc ?_)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp qne
  exact Function.ne_iff.mpr ⟨i,(map_ne_zero τ).mpr hi⟩

end TensorEncoding
end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison
