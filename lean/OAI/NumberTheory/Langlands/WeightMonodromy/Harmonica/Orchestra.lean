module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Organ
import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Pit.Music.Treble
import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Pit.Music.Alto
import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Pit.Music.Tenor
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Curtains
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

variable {m : ℕ} {H α μ d T q l S : ℝ}


private lemma done (g : Music c R m H α μ d T q l S) : Nonempty (Show c R m H α μ d T q l) := by
  refine ⟨{
    N := N q
    n := box c H T
    t := rhythm H T q l
    U := U H T
    r := r q
    r_pos := g.rate.1
    unit := g.unit
    pos := g.number
    b := box c H q
    room := g.room
    depth := ?_
    deep := ?_
    rd := ?_
    δ := tol q
    playable := g.playable
    faithful := g.faithful
    afforded := ⟨_,_,_,_,g.energy,g.budget⟩
  }⟩
  · apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_left g.late (zero_le_one.trans (Jone ..))
  · exact_mod_cast (show (1:ℝ) ≤ box c H T by tropical [g.time,Jone c H,g.long])
  · rw [Real.rpow_two]
    tropical [g.time,Jone c H,g.long,g.work,g.disc]

end Music

private lemma quota (c : Codec E K) (R : Rows (AbsGal ℚ) K) (m : ℕ) (H α μ d : ℝ) :
    ∀ᶠ S : ℝ in atTop, Quota c R m H α μ d S := by
  have h := eventually_ge_atTop (α:=ℝ)
  filter_upwards [h 10000,h (Fintype.card R.ι),h m,h (J c H),h Panel.evalConst,
    h (bps K),h (postage c),h (bill c m),h H,h d,h (arc m μ),h (exp (|α| * arc m μ)),
    h (4^(m+1)),h (2^(m+1))]
  intros; constructor <;> assumption

end Pit

open Pit

public theorem orchestra : Scalar := by
  intro E K _ _ _ _ _ c R H α d high
  obtain ⟨m,hm⟩ := exists_nat_gt (max (1000 * (feeCap c R H)^2) 1)
  obtain ⟨big,great⟩ := max_lt_iff.mp hm
  refine ⟨m, by exact_mod_cast zero_lt_one.trans great, ?_⟩
  intro μ halo
  obtain ⟨S,w⟩ := (quota c R m H α μ d).exists
  obtain ⟨C,c₁,c₂,c₃⟩ := ((eventually_ge_atTop (exp 1)).and
    ((eventually_ge_atTop (S^40)).and (eventually_ge_atTop (100*((m:ℝ)+1))))).exists
  refine ⟨C, ?_⟩
  rintro T q l ⟨h,a,b,z,lane⟩
  have one : 1 ≤ C := (one_le_exp zero_le_one).trans c₁
  have log : 1 ≤ log T := (le_log_iff_exp_le (zero_lt_one.trans_le (one.trans h))).mpr (c₁.trans h)
  have cq := (le_mul_of_one_le_right (zero_le_one.trans one) log).trans a
  exact Music.done ⟨w,big,great.le,halo,high,c₂.trans cq,
    (mul_le_mul_of_nonneg_right c₃ (zero_le_one.trans log)).trans a,
    (le_mul_of_one_le_left (zero_le_one.trans (one.trans cq)) one).trans b,z,lane⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
