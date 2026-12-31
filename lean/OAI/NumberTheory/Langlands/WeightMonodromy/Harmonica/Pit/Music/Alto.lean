module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Pit.Music.Bass
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Maintaining the rhythm
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Real _root_.Filter

open _root_.OAI.NumberTheory.Langlands.WeightMonodromy.LT _root_.NumberField ArithmeticGeometry.Langlands.Word RankMotion

namespace Pit

open ArithmeticGeometry.Langlands

set_option autoImplicit false

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {c : Codec E K} {R : Rows (AbsGal ℚ) K}

namespace Music

variable {m : ℕ} {H α μ d T q l S : ℝ} (g : Music c R m H α μ d T q l S)
include g


private lemma bins : (Y T)^2 * (X q)^80 / Z T l ≤ (rhythm H T q l).bins ∧
    ((rhythm H T q l).bins:ℝ) ≤ 2*((Y T)^2 * (X q)^80 / Z T l) :=
  ceil (by tropical [g.time,g.range])

private lemma short : (Y T)^2 * (X q)^120 / Z T l ≤ (rhythm H T q l).short ∧
    ((rhythm H T q l).short:ℝ) ≤ 2*((Y T)^2 * (X q)^120 / Z T l) :=
  ceil (by tropical [g.time,g.range])

private lemma close :
    loss (farError T q l) (m^2 : ℕ) (rhythm H T q l).grid (rhythm H T q l).tail
      (rhythm H T q l).bins (rhythm H T q l).steps ≤ tol q := by
  rw [loss,far_id,Nat.cast_pow]
  have steps := g.steps
  have bins := g.bins
  dsimp only [rhythm] at steps bins ⊢
  tropical unfold [tol] [g.time,g.range,g.quota,bins,steps]

private lemma entropy : Nat.card (Rod R m (box c H T)) ≤
    (rhythm H T q l).tail * (1+(rhythm H T q l).grid)^(rhythm H T q l).short := by
  have p : 0 < (rhythm H T q l).tail := by simp only [rhythm,X]; positivity
  have z : 0 < (rhythm H T q l).grid := by simp only [rhythm,X,Y,Z]; positivity
  rw [← log_le_log_iff (by exact_mod_cast Nat.card_pos) (by positivity),
    log_mul p.ne' (by positivity),log_pow]
  refine g.rod.trans ?_
  have h : log (rhythm H T q l).tail = -(10*(q/2)) := by
    simp [rhythm,X,log_pow]
  rw [h,neg_add_eq_sub,le_sub_iff_add_le]
  have short := g.short
  have v := le_log_one_add_of_nonneg z.le
  dsimp only [rhythm] at short v ⊢
  tropical [g.time,g.range,short,v]

public theorem playable : Playable c R m (box c H T) (N q) T q l (tol q) (rhythm H T q l) := by
  have steps := g.steps
  have bins := g.bins
  have short := g.short
  dsimp only [rhythm] at steps bins short
  constructor
  case entropy => exact g.entropy
  case close => exact g.close
  all_goals dsimp only [rhythm]
  case bins => unfold Y X Z; positivity
  case variance => tropical [g.time,g.range,g.quota,steps]
  case space => tropical [g.time,g.range,g.crowd,steps,short,g.clearance]
  case drift => tropical [g.time,g.range,g.crowd,short]
  case small => tropical [g.time,g.range,bins]
  all_goals tropical [g.time,g.range]

end Music

end Pit
end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
