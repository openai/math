module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.PolylogShape

/-!
# Monodromy-invariant measurement submodules

Identify the submodules preserved by monodromy at the last transport step, so their
measurements can be compared after transport.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PolylogEncodingShape
open Matrix Polylogarithm

variable {n h : ℕ} {sel : Fin h → Fin n} (d : PolylogEncodingShape h sel)
variable {A : Type*} [CommRing A]

/-- A wire test suitable for returning through the last shutter.
Either it allows all outputs; or it is contained in common inputs. -/
def Safe (P : Submodule A (d.shape.Wire → A)) : Prop :=
  (∀ x : d.shape.Wire → A, (∀ i, x (.inr i) = 0) → x ∈ P) ∨
  ∀ x ∈ P, (∀ j, x (.inl j) = 0) ∧ (∀ i, d.extra i → x (.inr i) = 0)

variable {d} {P : Submodule A (d.shape.Wire → A)}

namespace Safe

private lemma map_aux (h : d.Safe P) (g : GL d.shape.Wire A)
    (hg : ∀ x : d.shape.Wire → A, (∀ i, x (.inr i) = 0) →
      ∀ i, (g⁻¹.val *ᵥ x) (.inr i) = 0)
    (ho : ∀ x : d.shape.Wire → A, (∀ j, x (.inl j) = 0) →
      ∀ j, (g.val *ᵥ x) (.inl j) = 0)
    (he : ∀ x : d.shape.Wire → A, (∀ i, d.extra i → x (.inr i) = 0) →
      ∀ i, d.extra i → (g.val *ᵥ x) (.inr i) = 0) :
    d.Safe (P.map g.val.mulVecLin) := by
  rcases h with h | h
  · refine Or.inl fun x hx =>
      ⟨_, h _ (hg x hx), ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · right
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨ho _ (h x hx).1, he _ (h x hx).2⟩

lemma scale (h : d.Safe P) (χ : Aˣ) :
    d.Safe (P.map (d.shape.scale χ).val.mulVecLin) := by
  apply h.map_aux
  · intro x hx i
    rw [← Shape.scale_inv, Shape.val_scale, Shape.scaleMat, mulVec_diagonal, hx, mul_zero]
  · intro x hx j
    rw [Shape.val_scale, Shape.scaleMat, mulVec_diagonal, hx, mul_zero]
  · intro x hx i hi
    rw [Shape.val_scale, Shape.scaleMat, mulVec_diagonal, hx i hi, mul_zero]

lemma trans (h : d.Safe P) (v : ThetaLimit n → A) :
    d.Safe (P.map (d.shape.trans v).val.mulVecLin) := by
  apply h.map_aux
  · intro x hx i
    have e : x ∘ Sum.inr = 0 := funext hx
    rw [← Shape.trans_neg, Shape.val_trans, Shape.transMat, fromBlocks_mulVec]
    simp only [e, Sum.elim_inr, mulVec_zero, zero_mulVec, zero_add, Pi.zero_apply]
  · intro x hx j
    have e : x ∘ Sum.inl = 0 := funext hx
    rw [Shape.val_trans, Shape.transMat, fromBlocks_mulVec]
    simp only [e, Sum.elim_inl, mulVec_zero, zero_mulVec, zero_add, Pi.zero_apply]
  · rintro x hx (s|i) hi
    · rw [Shape.val_trans, Shape.transMat, Shape.inMat,
        fromBlocks_mulVec, Sum.elim_inr, zero_mulVec, zero_add,
        fromBlocks_mulVec, Sum.elim_inl, zero_mulVec, one_mulVec, add_zero]
      exact hx _ hi
    · exact False.elim (Bool.false_ne_true hi)

lemma twist_inv (h : d.Safe P) (χ : Aˣ) (v : ThetaLimit n → A) :
    d.Safe (P.map (d.shape.twist χ v)⁻¹.val.mulVecLin) := by
  rw [Shape.twist, Shape.scale_inv, _root_.mul_inv_rev, ← Shape.trans_neg, inv_inv,
    Units.val_mul, mulVecLin_mul, Submodule.map_comp]
  exact (h.scale χ).trans _

variable [Fintype A]

private lemma invariant_aux (h : d.Safe P) (g : GL d.shape.Wire A)
    (hg : ∀ (x : d.shape.Wire → A) i, (g.val *ᵥ x) (.inr i) = x (.inr i))
    (ho : ∀ x : d.shape.Wire → A, (∀ j, x (.inl j) = 0) →
      (∀ i, d.extra i → x (.inr i) = 0) →
      ∀ j, (g.val *ᵥ x) (.inl j) = 0) :
    P.map g.val.mulVecLin = P := by
  have mem (x) (hx : x ∈ P) : g.val *ᵥ x ∈ P := by
    rcases h with h | h
    · apply (P.sub_mem_iff_left hx).mp
      exact h _ (fun i => sub_eq_zero.mpr (hg x i))
    · have fixed : g.val *ᵥ x = x := funext <| Sum.rec
        (fun j => (ho x (h x hx).1 (h x hx).2 j).trans ((h x hx).1 j).symm) (hg x)
      rwa [fixed]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact mem _ hx
  let f : P → P := fun x => ⟨_, mem _ x.property⟩
  have inj : Function.Injective f := by
    intro x y he
    have eq : g.val *ᵥ x.val = g.val *ᵥ y.val := congrArg Subtype.val he
    apply Subtype.ext
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec]
      using congrArg (g⁻¹.val *ᵥ ·) eq
  intro x hx
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective inj (⟨x,hx⟩ : P)
  exact ⟨_, y.property, congrArg Subtype.val hy⟩

lemma invariant_trans (h : d.Safe P) (v : ThetaLimit n → A) (hv : v ∘ d.shape.sel = 0) :
    P.map (d.shape.trans v).val.mulVecLin = P := by
  apply h.invariant_aux
  · intro x i
    rw [Shape.val_trans, Shape.transMat, Shape.inMat, hv, center_zero, fromBlocks_one,
      fromBlocks_mulVec, Sum.elim_inr, zero_mulVec, one_mulVec, zero_add]
    rfl
  · intro x hx _ j
    rw [Shape.val_trans, Shape.transMat, fromBlocks_mulVec,
      Sum.elim_inl, show x ∘ Sum.inl = 0 from funext hx, zero_mulVec, mulVec_zero, add_zero]
    rfl

lemma twist_inv_eq (h : d.Safe P) (χ : Aˣ) (v w : ThetaLimit n → A)
    (hvw : ∀ j, v (d.shape.sel j) = w (d.shape.sel j)) :
    P.map (d.shape.twist χ v)⁻¹.val.mulVecLin = P.map (d.shape.twist χ w)⁻¹.val.mulVecLin := by
  have : (d.shape.twist χ v)⁻¹ = d.shape.trans (w-v) * (d.shape.twist χ w)⁻¹ := by
    rw [Shape.twist, Shape.twist, _root_.mul_inv_rev, _root_.mul_inv_rev, ← mul_assoc,
      ← Shape.trans_neg, ← Shape.trans_neg, ← Shape.trans_add]
    rw [show w-v + -w = -v by abel]
  rw [this, Units.val_mul, mulVecLin_mul, Submodule.map_comp]
  apply (h.twist_inv χ w).invariant_trans
  exact funext fun j => sub_eq_zero.mpr (hvw j).symm

private lemma invariant_g (h : d.Safe P) (c : d.shape.Code)
    (hc : ∀ o i m, m ∈ (c o i).support → m .w ≠ 0 → d.extra i)
    (δ : d.shape.Sheet c .w A → A) :
    P.map (d.shape.G c .w δ).val.mulVecLin = P := by
  apply h.invariant_aux
  · intro x i
    rw [Shape.G, Shape.val_shear, Shape.shearMat, fromBlocks_mulVec,
      Sum.elim_inr, zero_mulVec, one_mulVec, zero_add]
    rfl
  intro x ho he j
  let r := d.shape.headwind c .w δ
  have zero (o i) (hi : ¬ d.extra i) : r o i = 0 := by
    simp only [r, Shape.headwind, Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_eq_zero
    rintro ⟨⟨m,hm⟩,b⟩ _
    have hz : (c o i).coeff m = 0 := by
      by_contra ne
      exact hi (hc o i m (MvPolynomial.mem_support_iff.mpr ne)
        (d.shape.mem_active.mp hm).2)
    simp [Shape.res, hz]
  have spoke (o i) (hi : ¬ d.extra i) : d.shape.spoke r o i = 0 := by
    rcases i with s|i
    · exact zero _ _ hi
    rw [Shape.spoke_inr, Shape.polyOp_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [zero _ (.inr k) Bool.false_ne_true, zero_mul]

  rw [Shape.G, Shape.val_shear, Shape.shearMat, fromBlocks_mulVec, Sum.elim_inl,
    show x ∘ Sum.inl = 0 from funext ho, one_mulVec, zero_add]
  change ∑ i, d.shape.cross r j i * x (.inr i) = 0
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : d.extra i
  · rw [he i hi, mul_zero]
  · simp [Shape.cross_apply, spoke _ _ hi]

lemma invariant (h : d.Safe P) (c : d.shape.Code)
    (hc : ∀ o i m, m ∈ (c o i).support → m .w ≠ 0 → d.extra i)
    {g : GL d.shape.Wire A} (hg : g ∈ d.shape.returns c .w A) :
    P.map g.val.mulVecLin = P := by
  rw [Shape.returns] at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨t,rfl⟩ | ⟨δ,rfl⟩
    · apply h.invariant_trans
      exact funext fun j => Pi.single_eq_of_ne (show d.shape.sel j ≠ .w by intro he; cases he) _
    · exact h.invariant_g c hc δ
  | one => rw [Units.val_one, mulVecLin_one, Submodule.map_id]
  | mul _ _ _ _ hx hy => rw [Units.val_mul, mulVecLin_mul, Submodule.map_comp, hy, hx]
  | inv x _ hx =>
    calc
      _ = (P.map x.val.mulVecLin).map x⁻¹.val.mulVecLin := by rw [hx]
      _ = P := by rw [← Submodule.map_comp, ← mulVecLin_mul, Units.inv_mul,
        mulVecLin_one, Submodule.map_id]

end Safe
end OAI.NumberTheory.Transcendence.PadicSchanuel.PolylogEncodingShape
