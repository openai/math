/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.Rectangle.Manifest
public import OAI.NumberTheory.RankCircuits.Place.API

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA


lemma adelicCost_nonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ adelicCost K := add_nonneg (by positivity) (rdLog_nonneg K)

lemma rowPrice_scalar_le [PlaceAPI]
    (I : Type) [Finite I] [DecidableEq I]
    {K : Type} [Field K] [NumberField K] (x : K) :
    rowPrice (x • (1 : Matrix I I K)) ≤ ht x + adelicCost K := by
  obtain ⟨a, b, ne, eq, r, s⟩ := exists_num_den x
  have h := add_nonneg (ht_nonneg x) (adelicCost_nonneg K)
  apply Clear.rowPrice_le (b := (b : K))
  refine ⟨?_, b.prop, ?_, ?_, ?_⟩
  · exact fun hh => ne (Subtype.ext hh)
  · rw [← mul_smul, ← eq]
    exact integral_one.smul a.prop
  · exact house_le.mpr ⟨h, s⟩
  · rw [← mul_smul, ← eq]
    apply (rowHt_smul _ _).trans
    rw [rowHt_one, add_zero]
    exact house_le.mpr ⟨h, r⟩


namespace NF

variable {k : NF}

@[internal] def weil (x : k.K) : ℝˢ := ★(OAI.NumberTheory.RankCircuits.ht x)
@[internal] def adelic (k : NF) : ℝˢ := ★(adelicCost k.K)

@[trop_trigger adelic]
lemma adelic_eq : k.adelic = 100 * (1 + hlog k.dg)^2 + k.rd := by
  standardize; rfl

@[trop_trigger weil]
lemma weil_nonneg (x : k.K) : 0 ≤ weil x := by standardize; exact ht_nonneg x
lemma weil_zero : weil (0 : k.K) = 0 := by standardize; exact ht_zero
lemma weil_one : weil (1 : k.K) = 0 := by standardize; exact ht_one
lemma weil_neg (x : k.K) : weil (-x) = weil x := by standardize; exact ht_neg x
lemma weil_inv (x : k.K) : weil x⁻¹ = weil x := by standardize; exact ht_inv x

lemma weil_mul_le (x y : k.K) : weil (x*y) ≤ weil x + weil y := by
  standardize; exact ht_mul_le x y

lemma weil_div_le (x y : k.K) : weil (x/y) ≤ weil x + weil y := by
  standardize; exact ht_div_le x y

lemma weil_add_le (x y : k.K) : weil (x+y) ≤ weil x + weil y + 1 := by
  standardize
  refine (ht_add_le x y).trans (add_le_add le_rfl ?_)
  rw [show (1:ℝ) = 2-1 by norm_num]; exact Real.log_le_sub_one_of_pos (x := 2) (by norm_num)


end NF

open Growth
namespace Params

variable [PlaceAPI] (z : Params) (x : z.k.K)

lemma price_scalar_le_weil_add :
    z.price (z.scalar x) ≤ (NF.weil x + z.k.adelic) / z.n := by
  unfold price
  refine div_le_div_of_nonneg_right ?_ (by trop)
  have f := z.finite
  standardize with f
  let := f
  classical
  exact rowPrice_scalar_le _ _

lemma price_scalar_le_weil :
    z.price (z.scalar x) ≤ₐ[z.G.v] NF.weil x / z.n := by
  have h := z.price_scalar_le_weil_add x
  rw [add_div] at h
  trop [z.fits.log_dg,z.fits.rd]

end Params

end OAI.NumberTheory.RankCircuits.Square
