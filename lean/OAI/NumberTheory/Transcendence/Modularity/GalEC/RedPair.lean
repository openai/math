module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import OAI.NumberTheory.Transcendence.Modularity.EC.Iso

/-!
# Euler pairs read from residue equations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open WeierstrassCurve Polynomial

section
variable {R S : Type} [CommRing R] [CommRing S]

/-- Tangent cone polynomial detecting split multiplicative reduction. -/
def tangentPoly (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
    C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

lemma tangentPoly_map (W : WeierstrassCurve R) (i : R →+* S) :
    tangentPoly (W.map i) = (tangentPoly W).map i := by
  simp [tangentPoly, map_ofNat]

def slope (v : VariableChange R) (r : R) : R :=
  (v.u⁻¹ : Rˣ) * (r - v.s)

lemma tangentPoly_eval_change (W : WeierstrassCurve R) (v : VariableChange R) (r : R) :
    (tangentPoly (v • W)).eval (slope v r) =
      ((v.u⁻¹ : Rˣ) : R)^6 * (tangentPoly W).eval r := by
  simp only [tangentPoly, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    slope, variableChange_c₄, variableChange_a₁, variableChange_a₂,
    variableChange_b₆, variableChange_b₄, variableChange_b₂]
  unfold c₄
  ring

@[simp] lemma slope_one (r : R) : slope 1 r = r := by simp [slope, VariableChange.one_def]

lemma slope_mul (v w : VariableChange R) (r : R) :
    slope (v*w) r = slope v (slope w r) := by
  simp only [slope, VariableChange.mul_def, mul_inv_rev, Units.val_mul]
  linear_combination -((v.u⁻¹ : Rˣ).val * v.s) * w.u.inv_mul

lemma slope_map (v : VariableChange R) (i : R →+* S) (r : R) :
    slope (v.map i) (i r) = i (slope v r) := by
  rw [slope, slope, map_mul, map_sub]
  rfl

lemma slope_bijective (v : VariableChange R) : Function.Bijective (slope v) :=
  Function.bijective_iff_has_inverse.mpr ⟨slope v⁻¹,
    fun _ => by rw [← slope_mul, inv_mul_cancel, slope_one],
    fun _ => by rw [← slope_mul, mul_inv_cancel, slope_one]⟩

end

section
variable {k k' : Type} [Field k] [Field k'] (W : WeierstrassCurve k)

lemma tangentPoly_splits (h : W.c₄ ≠ 0) :
    (tangentPoly W).Splits ↔ ∃ r, (tangentPoly W).eval r = 0 := by
  have hd : (tangentPoly W).natDegree = 2 := by
    rw [tangentPoly, sub_eq_add_neg, ← map_neg]
    exact natDegree_quadratic h
  exact ⟨fun hs => hs.exists_eval_eq_zero (by
    intro hz
    rw [natDegree, hz] at hd
    contradiction), fun ⟨_,h'⟩ => .of_natDegree_eq_two hd h'⟩

open Classical in
/-- Local parameter pair (linear trace, quadratic determinant) for a reduction equation. -/
def redPair : ℤ × ℤ :=
  if W.Δ ≠ 0 then
    ((Nat.card k : ℤ) + 1 - Nat.card W.toAffine.Point, Nat.card k)
  else if W.c₄ ≠ 0 then
    ((if (tangentPoly W).Splits then 1 else -1), 0)
  else (0, 0)

lemma redPair_change (v : VariableChange k) :
    redPair (v • W) = redPair W := by
  classical
  have hΔ : (v • W).Δ ≠ 0 ↔ W.Δ ≠ 0 := by simp [variableChange_Δ]
  have hc : (v • W).c₄ ≠ 0 ↔ W.c₄ ≠ 0 := by simp [variableChange_c₄]
  unfold redPair
  simp only [hΔ, hc]
  split
  · rename_i h
    have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr h⟩
    let E : EC k := ⟨W⟩
    let σ : (v • E).Iso E := ⟨v, rfl⟩
    have : Nat.card (v • W).toAffine.Point = Nat.card W.toAffine.Point :=
      Nat.card_congr ((v • E).affineEquiv.symm.trans (σ.pt.trans E.affineEquiv)).toEquiv
    rw [this]
  split
  · rename_i h
    have : (tangentPoly (v • W)).Splits ↔ (tangentPoly W).Splits := by
      rw [tangentPoly_splits _ (hc.mpr h), tangentPoly_splits _ h,
        (slope_bijective v).surjective.exists]
      simp [tangentPoly_eval_change]
    simp only [this]
  · rfl

lemma redPair_equiv (i : k ≃+* k') :
    redPair (W.map i.toRingHom) = redPair W := by
  classical
  have hs : (tangentPoly (W.map i.toRingHom)).Splits ↔ (tangentPoly W).Splits := by
    rw [tangentPoly_map]
    refine ⟨fun h => ?_, fun h => h.map _⟩
    have := h.map i.symm.toRingHom
    rwa [Polynomial.map_map,
      RingEquiv.symm_toRingHom_comp_toRingHom, Polynomial.map_id] at this
  unfold redPair
  simp only [hs, map_Δ, map_c₄, ne_eq, map_eq_zero]
  split
  · rename_i h
    have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr h⟩
    let E : EC k := ⟨W⟩
    let F := E.map i.toRingHom
    have em : F.map i.symm.toRingHom = E :=
      congrArg E.map (show i.symm.toRingHom.comp i.toRingHom = RingHom.id k from
        RingHom.ext i.symm_apply_apply)
    have : Nonempty (F.Pt ≃ E.Pt) :=
      Function.Embedding.antisymm
        ⟨_,Pt.mapTo_injective i.symm.toRingHom.injective em⟩
        ⟨_,Pt.map_injective i.toRingHom.injective⟩
    have : Nat.card (W.map i.toRingHom).toAffine.Point = Nat.card W.toAffine.Point :=
      Nat.card_congr (F.affineEquiv.toEquiv.symm.trans (this.some.trans E.affineEquiv.toEquiv))
    rw [this, Nat.card_congr i.toEquiv]
  · rfl

end

end OAI.NumberTheory.Transcendence.Modularity.EC
