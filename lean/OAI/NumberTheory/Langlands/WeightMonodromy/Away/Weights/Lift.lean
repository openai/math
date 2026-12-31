module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Shift
public import OAI.ArithmeticGeometry.Langlands.Codec.Carries

/-!
# Two-layer coding

Computes squared sizes by dot products with two lifts. The second dot product is additive in lifts (via complex conjugation).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

namespace Lift

open ArithmeticGeometry.Langlands SetTheory.Langlands
open NumberField


variable {E : Type} [Field E] [NumberField E]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Payload alphabet with indices transposed to simplify dot products. -/
abbrev Mat (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (a : ℕ) (I : Type) := I → I → Word K a

variable {a b : ℕ} {I : Type} [Fintype I]
variable (c : Codec E K)

/-- First lifts of row times payload, a vector. -/
def inner (A : I → Word K a) (y : Mat K a I) (i : I) : 𝓞 E :=
  c.τ (A ⬝ᵥ y i)

variable (χ : 𝓞 E →+* 𝓞 E) (ba : b ≤ a)

/-- Pair row against conjugated vector. -/
def dot (ba : b ≤ a) : (I → Word K a) →+ (I → 𝓞 E) →+ Word K b where
  toFun A :=
    { toFun := fun w => ∑ i, Word.reduce ba (A i) * c.red b (χ (w i))
      map_zero' := by simp
      map_add' := by intros; simp [mul_add, Finset.sum_add_distrib] }
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]

def outer (ba : b ≤ a) (A : I → Word K a) (y : Mat K a I) : 𝓞 E :=
  c.τ (dot c χ ba A (inner c A y))

variable (σ : E →+* ℂ)

/-- Read out real part. -/
def re : 𝓞 E →+ ℝ :=
  Complex.reAddGroupHom.comp ((σ.comp (algebraMap _ _)).toAddMonoidHom)

variable {X : Type} {T : ℝ}

lemma recover {f : X → 𝓞 E} {m n : ℕ}
    (h : Few m (fun x => c.red n (f x)))
    (ht : ∀ x, house (f x : E) ≤ T * c.base ^ n) :
    Few (m * c.carryBound T) f :=
  ((h.map c.τ).sub (c.few_τ_red ht)).congr (fun _ => sub_sub_cancel ..)

variable {J : Type} [Fintype J] (p : J → ℤ)

lemma recover_sum {f : J → X → Word K a} {m : ℕ}
    (h : Few m (fun x => ∑ j, p j • f j x)) :
    Few (m * c.carryBound ((∑ j, |(p j : ℝ)|) * c.C))
      (fun x => ∑ j, p j • c.τ (f j x)) := by
  apply recover c (n := a)
  · simpa only [map_sum, map_zsmul, c.red_τ]
  intro x
  rw [house, canonicalEmbedding.norm_le_iff]
  intro ι
  rw [mul_assoc, Finset.sum_mul]
  let τ := ι.comp (algebraMap (𝓞 E) E)
  change ‖τ _‖ ≤ _
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (c.norm_τ_le _ _) (abs_nonneg _)

variable {d r : ℕ} (s : Shift d r)

/-- Evaluate a shift relation against any biadditive map. The
`i`-th input on the left is the shift combination as prescribed;
on the right we collect inner arguments against the p a column. -/
lemma shift_bi {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (β : A →+ B →+ C) (u : Fin r → A) (w : Fin (d + 1) → B) :
    (∑ j, s.p j • β (∑ i, s.a j i • u i) (w j)) =
      ∑ i, β (u i) (∑ j, (s.p j * s.a j i) • w j) := by
  simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
    Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

def carry (c : Codec E K) (p : J → ℤ) : ℕ :=
  c.carryBound ((∑ j, |(p j : ℝ)|) * c.C)

def baseCost (I : Type) [Fintype I] : ℕ :=
  (∏ i, ∏ _x : I, 1 * carry c (fun j => s.p j * s.a j i)) * carry c s.p

/-- For rows formed from a shift, varying the payload, the lift combination
at the second layer takes boundedly many values. -/
theorem baseline (A : Fin (d + 1) → I → Word K a) (u : Fin r → I → Word K a)
    (h : ∀ j, A j = ∑ i, s.a j i • u i) :
    Few (baseCost c s I)
      (fun y => ∑ j, s.p j • outer c χ ba (A j) y) := by
  let W (y : Mat K a I) (i : Fin r) :=
    ∑ j, (s.p j * s.a j i) • inner c (A j) y
  have hw : Few (∏ i, ∏ _x : I, 1 * carry c (fun j => s.p j * s.a j i)) W := by
    refine Few.pi fun i => Few.pi fun x => ?_
    simp only [W, Finset.sum_apply, Pi.smul_apply, inner]
    apply recover_sum
    apply (Few.const 0).congr
    intro y
    simp only [h, sum_dotProduct, smul_dotProduct, Finset.smul_sum,
      ← mul_smul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, s.cancel, zero_smul, Finset.sum_const_zero]
  apply recover_sum
  apply (hw.map fun w => ∑ i, dot c χ ba (u i) (w i)).congr
  intro y
  simp only [W, h]
  exact (shift_bi ..).symm

variable (κ : ℝ)

/-- The kick is paid with specified speed, through a pair of lifts of controlled size.
The speed is κ times the real part of the second-layer lift. -/
def Paid (ba : b ≤ a) (A : I → Word K a) (v : Mat K a I) (mass speed : ℝ) : Prop :=
  ∃ (m : I → 𝓞 E) (e : 𝓞 E),
    (∀ i, A ⬝ᵥ v i = c.red a (m i)) ∧
    dot c χ ba A m = c.red b e ∧ κ * re σ e = speed ∧
    (∀ i, house (m i : E) ≤ mass * c.base ^ a) ∧
    house (e : E) ≤ mass * c.base ^ b

variable {c χ σ κ ba} {A : I → Word K a} {v : Mat K a I} {r₁ r₂ t₁ t₂ : ℝ}

lemma Paid.zero : Paid c χ σ κ ba A 0 0 0 :=
  ⟨0, 0, by simp [house]⟩

lemma Paid.neg (h : Paid c χ σ κ ba A v r₁ t₁) :
    Paid c χ σ κ ba A (-v) r₁ (-t₁) := by
  obtain ⟨m, e, h, g, rfl, u, t⟩ := h
  exact ⟨-m, -e, by
    simp [h, g, house]
    exact ⟨u, t⟩⟩

lemma Paid.add {v' : Mat K a I} (h : Paid c χ σ κ ba A v r₁ t₁)
    (h' : Paid c χ σ κ ba A v' r₂ t₂) :
    Paid c χ σ κ ba A (v + v') (r₁+r₂) (t₁+t₂) := by
  obtain ⟨m, e, h, g, rfl, u, t⟩ := h
  obtain ⟨m', e', h', g', rfl, u', t'⟩ := h'
  refine ⟨m + m', e + e', by simp [h, h', dotProduct_add], by simp [g, g'], by rw [map_add, mul_add],
    fun i => ?_, ?_⟩
  · rw [add_mul]; exact (house_add_le ..).trans (add_le_add (u i) (u' i))
  · rw [add_mul]; exact (house_add_le ..).trans (add_le_add t t')

lemma Paid.nsmul (h : Paid c χ σ κ ba A v r₁ t₁) (n : ℕ) :
    Paid c χ σ κ ba A (n • v) (n * r₁) (n * t₁) := by
  induction n with
  | zero => simpa using Paid.zero
  | succ n ih => simpa [add_mul, add_smul] using ih.add h

lemma Paid.mono (h : Paid c χ σ κ ba A v r₁ t₁) (hr : r₁ ≤ r₂) :
    Paid c χ σ κ ba A v r₂ t₁ := by
  obtain ⟨m, e, h, g, r, u, t⟩ := h
  have hp (n : ℕ) := pow_nonneg c.base_pos.le n
  exact ⟨m, e, h, g, r, fun i => (u i).trans (mul_le_mul_of_nonneg_right hr (hp _)),
    t.trans (mul_le_mul_of_nonneg_right hr (hp _))⟩

def spike (c : Codec E K) : ℕ := c.carryBound (c.C + c.C + 1)

private lemma jump {m : ℕ} (w w' : X → Word K a) (e : X → 𝓞 E)
    (h : Few m (fun x => w' x - w x - c.red a (e x)))
    (r : ∀ x, house (e x : E) ≤ 1 * c.base ^ a) :
    Few (m * spike c) (fun x => c.τ (w' x) - c.τ (w x) - e x) := by
  apply recover c (n := a)
  · simpa only [map_sub, c.red_τ]
  intro x
  rw [add_mul, add_mul]
  exact (House.house_sub_le ..).trans (add_le_add
    ((House.house_sub_le ..).trans (add_le_add (c.house_τ _) (c.house_τ _))) (r x))

def payCost (c : Codec E K) (I : Type) [Fintype I] : ℕ :=
  (∏ _ : I, 1 * spike c) * spike c

/-- For any family of paid kicks (same row, total mass ≤1),
the phase readout displacement equals the speed up to a bounded list. -/
theorem pay (y v : X → Mat K a I) (t : X → ℝ)
    (h : ∀ x, Paid c χ σ κ ba A (v x) 1 (t x)) :
    Few (payCost c I) (fun x =>
      κ * (re σ (outer c χ ba A (y x + v x)) - re σ (outer c χ ba A (y x))) - t x) := by
  choose m e h g he hm ht using h
  have h₁ : Few (∏ _ : I, 1 * spike c) (fun x =>
      inner c A (y x + v x) - inner c A (y x) - m x) := by
    refine Few.pi fun i => jump _ _ _ ?_ (fun x => hm x i)
    exact (Few.const 0).congr fun x => by simp [dotProduct_add, h]
  have h₂ : Few (payCost c I) (fun x =>
      outer c χ ba A (y x + v x) - outer c χ ba A (y x) - e x) := by
    refine jump _ _ _ ?_ ht
    simpa only [map_sub, g] using h₁.map (dot c χ ba A)
  apply (h₂.map fun u => κ * re σ u).congr
  intro x
  rw [map_sub, mul_sub, he, map_sub]

section
variable (c χ)

def foot (ba : b ≤ a) (u : Word K a) : 𝓞 E :=
  χ (c.τ (Word.reduce ba u))

/-- Outer-product kick of a column, with its second factor conjugated
at the shorter precision. -/
def kick (ba : b ≤ a) (B : I → Word K a) : Mat K a I :=
  fun i => c.red a (foot c χ ba (B i)) • B
end

/-- Kick paid when row-column product decodes to small t. -/
lemma paid_kick (hχ : Function.Involutive χ)
    (hb : ∀ x, house (χ x : E) ≤ house (x : E))
    (B : I → Word K a) (t : 𝓞 E) (h : A ⬝ᵥ B = c.red a t)
    (ht : house (t : E) ≤ T)
    (h₁ : T * (c.C * c.base ^ b) ≤ r₁ * c.base ^ a)
    (h₂ : T * T ≤ r₁ * c.base ^ b) :
    Paid c χ σ κ ba A (kick c χ ba B) r₁ (κ * re σ (χ t * t)) := by
  refine ⟨fun i => t * foot c χ ba (B i), χ t * t, fun i => ?_, ?_, rfl, fun i => ?_, ?_⟩
  · rw [kick, dotProduct_smul, h, map_mul, smul_eq_mul, mul_comm]
  · have hfoot (i : I) :
        c.red b (χ (foot c χ ba (B i))) = Word.reduce ba (B i) := by
      rw [foot, hχ, Codec.red_τ]
    have hlow : (∑ i, Word.reduce ba (A i) * Word.reduce ba (B i)) = c.red b t := by
      simp only [← map_mul, ← map_sum]
      rw [← dotProduct, h, c.reduce_red]
    rw [map_mul, ← hlow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_mul, hfoot, mul_left_comm]
  · exact (house_mul_le ..).trans ((mul_le_mul ht ((hb _).trans (c.house_τ _))
      (house_nonneg _) ((house_nonneg _).trans ht)).trans h₁)
  · exact (house_mul_le ..).trans ((mul_le_mul ((hb _).trans ht) ht
      (house_nonneg _) ((house_nonneg _).trans ht)).trans h₂)

lemma conjugation [Normal ℚ E] (σ : E →+* ℂ) :
    ∃ χ : 𝓞 E →+* 𝓞 E, Function.Involutive χ ∧
      (∀ x, house (χ x : E) ≤ house (x : E)) ∧ ∀ t, re σ (χ t * t) = ‖σ t‖ ^ 2 := by
  let := σ.toAlgebra
  let s := (starRingEnd ℂ).toRatAlgHom
  let e := s.restrictNormal E
  have he (x : E) : σ (e x) = starRingEnd ℂ (σ x) := s.restrictNormal_commutes E x
  refine ⟨RingOfIntegers.mapRingHom e.toRingHom, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · apply Subtype.ext
    apply σ.injective
    change σ (e (e x)) = σ x
    rw [he, he, starRingEnd_self_apply]
  · rw [house, canonicalEmbedding.norm_le_iff]
    exact fun f => norm_embedding_le_house (x : E) (f.comp e.toRingHom)
  · change (σ (e x * x)).re = _
    rw [map_mul, he, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

end Lift
end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
