module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Galois

/-!
# Totally odd Artin representations

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith

namespace Artin

variable {k : Type} [Field k] {K L : IntermediateField ℚ ℂ}
  [NumberField K] [IsTotallyReal K] [NumberField L] [IsTotallyReal L]

/-- Over ℚ, check just the standard complex conjugation. -/
theorem isOdd_Q_iff (A : Artin k (GK ⊥)) :
    A.IsOdd ↔ A.ρ (archConjK ⊥ 1) = -1 := by
  refine ⟨fun h => h 1, fun h g => ?_⟩
  let t : GK ⊥ := ⟨g, by simp⟩
  rw [show g = 1 * (t : GQ) by rw [one_mul], archConjK_mul]
  rw [map_mul, map_mul, h, mul_neg_one, neg_mul, ← map_mul, inv_mul_cancel, map_one]

variable {A B : Artin k (GK K)}

lemma IsOdd.apply (h : A.IsOdd) (g : GQ) (x : A.V) :
    A.ρ (archConjK K g) x = -x := by
  rw [h]
  rfl

lemma IsOdd.res (h : A.IsOdd) (e : K ≤ L) : (A.res e).IsOdd := h

lemma IsOdd.prod (h : A.IsOdd) (h' : B.IsOdd) : (A.prod B).IsOdd := by
  intro g
  refine LinearMap.ext fun x => Prod.ext (h.apply g x.1) (h'.apply g x.2)

lemma IsOdd.dual (h : A.IsOdd) : A.dual.IsOdd := by
  intro g
  change A.ρ.dual _ = -1
  have hi : (archConjK K g)⁻¹ = _ :=
    inv_eq_of_mul_eq_one_right (archConjK_mul_self ..)
  rw [Representation.dual_apply, hi, h]
  refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
  exact f.map_neg x

lemma IsOdd.ind (h : A.IsOdd) (e : L ≤ K) : (A.ind e).IsOdd := by
  intro g
  refine LinearMap.ext fun x => Subtype.ext (funext fun t => ?_)
  change x.val (t * archConjK L g) = -(x.val t)
  have d : t * archConjK L g =
      Subgroup.inclusion (GK_antitone e) (archConjK K (g * (t⁻¹ : GK L))) * t := by
    change _ = archConjK L (g * (t⁻¹ : GK L)) * t
    rw [archConjK_mul, inv_inv, inv_mul_cancel_right]
  rw [d, x.prop]
  exact h.apply _ _

lemma IsOdd.overQ (h : A.IsOdd) : A.overQ.IsOdd := h.ind bot_le


lemma IsOdd.of_injective (h : B.IsOdd) (f : A.Hom B) (hf : Function.Injective f) : A.IsOdd := by
  intro g
  refine LinearMap.ext fun x => hf ?_
  change _ = f (-x)
  rw [f.isIntertwining, h.apply, map_neg]

lemma IsOdd.of_iso (h : A.IsOdd) (e : A.Iso B) : B.IsOdd :=
  h.of_injective e.symm.toIntertwiningMap (EquivLike.injective e.symm)

end Artin

lemma Arith.CFT.Char.IsOdd.toArtin {K : IntermediateField ℚ ℂ} [NumberField K] [IsTotallyReal K]
    {χ : CFT.GalChar K} (h : χ.IsOdd) : χ.toArtin.IsOdd :=
  (χ.isOdd_toArtin_iff).mpr h

end OAI.NumberTheory.Transcendence
