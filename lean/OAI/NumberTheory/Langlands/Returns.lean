module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Blade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Root
public import OAI.NumberTheory.Langlands.MatchesPath
public import OAI.ArithmeticGeometry.Langlands.PlaceNorm
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
import OAI.ArithmeticGeometry.Langlands.AinfContact
import OAI.NumberTheory.Langlands.FinPlace.Absolute

/-!
# Motion colors in the unramified sector
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

theorem Base.Matches.normPlace {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
    {T : PlaceTower} {p : Nat.Primes} {e : (B.prime p).Eval} {F : GField} {ι : F →+* Cp p}
    (h : B.Matches T e ι) :
    PlaceNorm (B.sector p e F) ι := by
  obtain ⟨n, hF, v, pick, rfl⟩ := h
  have hv := B.sector_eq_iff.mpr pick
  rw [← B.restrict_sector p e hF, hv]
  let g := (algebraMap (QpBar p) (Cp p)).comp (T.emb p n v).toRingHom
  change PlaceNorm _ (g.comp (LField.incl hF))
  refine PlaceNorm.restrict (show PlaceNorm _ g from ?_) _
  intro x
  change ‖algebraMap (QpBar p) (Cp p) _‖ = _
  rw [norm_algebraMap']
  exact T.norm_cast _ _ _

namespace ArithmeticIntersections.Beta.Blade
open Mixed _root_.NumberField

variable {p : Nat.Primes} {b : Blade p} {a : Params p} {ι : b.F →+* Cp p}

theorem Fits.uniform (hb : b.Fits a) (h : PlaceNorm b.v ι) : b.r.Local ι := by
  refine ⟨1, ?_⟩
  obtain ⟨π,hπ⟩ := h.uniform_conj b.r.g⁻¹
  rw [FinPlace.ramIdx_rat, hb.unram] at hπ
  unfold Request.At
  rw [hb.letter]
  have he : ‖σ ι b.r.g (↑(p.val : 𝓞 b.F))‖ = pRad p (1 / (1 : ℕ)) := by
    rw [show (↑(p.val : 𝓞 b.F) : b.F) = p.val from map_natCast (algebraMap (𝓞 b.F) b.F) _,
      map_natCast, ← map_natCast (algebraMap ℚ_[p.val] (Cp p)), norm_algebraMap', Padic.norm_p]
    simp [pRad, Real.rpow_neg (Nat.cast_nonneg _)]
  refine ⟨by decide, he, ?_⟩
  intro x hx
  rw [he, ← hπ.norm]
  exact hπ.maximal x hx

theorem color_return [BoxBranchAPI] (h : PlaceNorm b.v ι) (k) :
    b.r.Return ι k (b.color k) := by
  apply (h.sheet_iff b.r.g⁻¹ (b.color k)⁻¹ 0 (-k)).mpr
  rw [FinPlace.step_zpow_row, FinPlace.step_zpow_row, neg_neg, color, neg_zero, zpow_zero,
    one_mul, mul_inv_rev, mul_inv_cancel_left]

end ArithmeticIntersections.Beta.Blade
end OAI.NumberTheory.Langlands
