module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Avenue
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Desc

/-!
# No wage deflation discontinuity
-/

@[expose] public noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Supply PIT Cuisine Filter
open scoped Topology
open Tide Stereo

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

/-- Wages with continuous income at fixed bonus level throughout the pose,
and poses admitting nearby radial tests. -/
structure Elastic {Z : Type} (pose : Qty → ℚ → Prop) (r : Wage.Rates Z) : Prop where
  scale {x b} : pose x b → ∀ᶠ t : ℚ in 𝓝 1, pose (t • x) b
  cut (b) : ContinuousOn (r.cut · b) {x | pose x b}
  earn (b z) : ContinuousOn (r.earn · b z) {x | pose x b}

lemma scale_near (x : Qty) :
    Tendsto (fun t : ℚ => t • x) (𝓝 1) (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa using (tendsto_id (x := 𝓝 (1:ℚ))).mul_const (x i)

lemma Elastic.net {Z : Type} {pose : Qty → ℚ → Prop} {r : Wage.Rates Z}
    (h : Elastic pose r) {x b} (hx : pose x b) (z) :
    Tendsto (fun t : ℚ => r.net (t • x) b z) (𝓝 1) (𝓝 (r.net x b z)) := by
  have t : Tendsto (fun t : ℚ => t • x) (𝓝 1) (𝓝[{x | pose x b}] x) :=
     tendsto_nhdsWithin_iff.mpr ⟨scale_near x, show _ from h.scale hx⟩
  exact (((h.cut b).sub (h.earn b z)) x hx).tendsto.comp t

variable {H F G : Face} {wide : Qty → Prop} {p : Bay F} {q : Bay G}

lemma scale_wide (pair : Avenue H wide p q) {x} (h : wide x) :
    ∀ᶠ t : ℚ in 𝓝 1, wide (t • x) := by
  obtain ⟨w,x',y⟩ := pair.space.mp h
  have near (i : Col) : Tendsto (fun t : ℚ => ((t • x : Qty) i : ℝ)) (𝓝 1) (𝓝 (x i:ℝ)) :=
    (Rat.continuous_coe_real.tendsto _).comp (tendsto_pi_nhds.mp (scale_near x) i)
  filter_upwards [(near _).eventually (lt_mem_nhds x'), (near _).eventually (lt_mem_nhds y),
    lt_mem_nhds (show (0:ℚ)<1 from zero_lt_one)] with t tx ty ht
  exact pair.mk_Wide (fun _ n => by simp [w.supports _ n])
    (fun i => mul_nonneg ht.le (w.nonneg i)) tx ty

lemma scale_aim (pair : Avenue H wide p q) {k x b} (h : Aim wide p k x b) :
    ∀ᶠ t : ℚ in 𝓝 1, Aim wide p k (t • x) b := by
  have cap : Continuous (XP.cap F k) :=
    continuous_const.mul (continuous_finsetSum _ (fun i _ => continuous_apply i))
  filter_upwards [scale_wide pair h.wide, ((((Rat.continuous_coe_real.comp cap).tendsto _).comp (scale_near x)).sub_const _).eventually (lt_mem_nhds h.lt)] with t ht k
  exact ⟨ht,h.nonneg,k⟩

lemma slots_cont (S : Finset ℕ) : Continuous (fun x : Qty => x.onSlots S) := by
  apply continuous_pi
  intro i
  by_cases h : i.1 ∈ S
  · simpa [Qty.onSlots,h] using (continuous_apply i)
  · simp [Qty.onSlots,h,continuous_const]

variable {Z : Type} {vol : Qty → ℝ} {r : Qty → Z → ℝ}

lemma elastic_free (pair : Avenue H wide p q) (cv : Continuous vol)
    (cr : ∀ z, ContinuousOn (r · z) {x | wide x}) :
    Elastic (fun x b => wide x ∧ b = 0) (Recipe.rates vol r) where
  scale h := (scale_wide pair h.1).mono fun _ w => ⟨w,h.2⟩
  cut _ := cv.continuousOn
  earn _ z := (cr z).mono fun _ => And.left

def quotation (p : Bay F) (vol : Qty → ℝ) (frac : Qty → ℚ → ℝ)
    (r : Qty → Z → ℝ) (fee : Qty → ℚ → Z → ℝ) : Wage.Rates Z where
  cut x b := vol x * frac (x.onSlots (lane p)) b
  earn := fee
  recipe := r

lemma elastic_quote (pair : Avenue H wide p q) (cv : Continuous vol)
    {frac : Qty → ℚ → ℝ} (cr : ∀ b, ContinuousOn (frac · b) {x | F.White x}) {k fee}
    (ce : ∀ b z, ContinuousOn (fee · b z) {x | Aim wide p k x b}) :
    Elastic (Aim wide p k) (quotation p vol frac r fee) where
  scale := scale_aim pair
  cut b := cv.continuousOn.mul ((cr b).comp' (slots_cont _).continuousOn fun _ h =>
    (Aim.project h pair).wide.left)
  earn := ce

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
