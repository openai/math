module
public import OAI.NumberTheory.ShaFiniteness.Section.Basic
public import OAI.NumberTheory.ShaFiniteness.Twist.Field
public import OAI.NumberTheory.ShaFiniteness.Green.Height
public import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.ShaFiniteness.Adelic.World
import OAI.NumberTheory.ShaFiniteness.Adelic.Small
import OAI.NumberTheory.ShaFiniteness.Section.Eval
import OAI.NumberTheory.ShaFiniteness.Section.Relative

/-!
# Discriminant bound by evaluation

This variant avoids local contact estimates: we get a spanning family
of field elements from products of section values, then apply the
adelic determinant bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open Real Module
open scoped Pointwise

variable {E : Geo} (T : Twist E) (K : Amb) [NumberField K]

lemma orbit_discr_eval (X : Pt) (hX : X ∈ Algebraic E)
    [NumberField (T.field K X)]
    (S : Set (Pt → ℂ))
    (hS : Submodule.span ℂ ((fun f => fun Q : T.orbit K X => f Q.val) '' S) = ⊤)
    (hcov : ∀ f ∈ S, ∀ g, Fixes g K → f (T.twist g X) = g (f X))
    {B : World → ℝ} (hB : WFinite B)
    (hb : ∀ f ∈ S, ∀ w : World, w.v (f X) ≤ exp (B w)) :
    rdLog (T.field K X) ≤
      2 * (asum B + (adelicCost K + 1) + log (finrank ℚ (T.field K X))) := by
  rw [← asum_winf (adelicCost K + 1), ← asum_add]
  apply discr_bound _ _ (hB.add (.winf _))
  apply top_unique
  rw [← orbit_span T K X hX S hS hcov _ (small_span K)]
  apply Submodule.span_mono
  rintro y ⟨f,hf,x,hx,e⟩ w
  rw [e,map_mul,exp_add]
  refine mul_le_mul (hb f hf w) ?_ (w.v.nonneg _) (exp_pos _).le
  have h := hx (place K w)
  cases w <;> exact h

/-- `φ` gives the evaluation point, e.g. translate relative to a
base point of the twist. -/
lemma section_discr (X : Pt) (hX : X ∈ Algebraic E)
    [NumberField (T.field K X)]
    (φ : Pt → Pt) (hi : Function.Injective φ) (hφ : φ X ∈ Algebraic E)
    {S : Set (Pt → ℂ)} {m d : ℕ}
    (hS : Submodule.span ℂ S = Sects E m d)
    (hd : 3 ≤ m^2*d) (hc : (T.orbit K X).ncard ≤ m^2*d)
    (hcov : ∀ f ∈ S, ∀ g, Fixes g K → f (φ (T.twist g X)) = g (f (φ X)))
    {H : ℝ}
    (hb : ∀ f ∈ S, ∀ w, feeS E m d w f (φ X) ≤ exp (winf H w)) :
    rdLog (T.field K X) ≤
      2 * (2 * (H + m^2 * d * height E (φ X)) + (adelicCost K + 1) +
        log (finrank ℚ (T.field K X))) := by
  let B w := winf H w - d * log (green E w (m • φ X))
  have hB : WFinite B :=
    (.sub (.winf _) ((WFinite.log_green ((Algebraic E).nsmul_mem hφ m)).const_mul _))
  have hs : asum B = H + m^2 * d * height E (φ X) := by
    unfold B
    rw [asum_sub,asum_winf,asum_const_mul, ← neg_neg (asum _)]
    change H - d * -height E (m • φ X) = _
    rw [height_nsmul m hφ]; ring
  rw [← hs,two_mul (asum B), ← asum_add]
  refine orbit_discr_eval T K X hX ((fun f => f ∘ φ) '' (S*S)) ?_ ?_ (hB.add hB) ?_
  · let := (T.finite_orbit K hX).fintype
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at hc
    rw [Set.image_image]
    exact eval_pairs_span (ι := T.orbit K X) hS (by omega) (φ ∘ Subtype.val)
      (hi.comp Subtype.val_injective) (by omega)
  · rintro _ ⟨_,⟨a,ha,b,hb',rfl⟩,rfl⟩ g hg
    simp only [Function.comp_apply,Pi.mul_apply,map_mul,hcov a ha g hg,hcov b hb' g hg]
  · rintro _ ⟨_,⟨a,ha,b,hb',rfl⟩,rfl⟩ w
    have le (f) (hf : f ∈ S) : w.v (f (φ X)) ≤ exp (B w) := by
      unfold B
      rw [exp_sub,exp_nat_mul,exp_log (green_pos ..), ←feeS_le_iff]
      exact hb f hf w
    simp only [Function.comp_apply, Pi.mul_apply,map_mul,exp_add]
    exact mul_le_mul (le a ha) (le b hb') (w.v.nonneg _) (exp_pos _).le

end OAI.NumberTheory.ShaFiniteness
