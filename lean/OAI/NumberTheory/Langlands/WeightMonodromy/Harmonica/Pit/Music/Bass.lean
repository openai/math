module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Pit.Music.Clef
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Capacity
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


public lemma rod : log (Nat.card (Rod R m (box c H T))) ≤ T^2 := by
  simp only [Rod,Nat.card_fun,Nat.card_fin,Nat.cast_pow,log_pow,log_word]
  rw [Nat.card_eq_fintype_card]
  tropical [g.time,g.quota,g.density,Jone c H,g.work,g.long,g.word]

omit g in
private lemma digit_card (n : ℕ) : Nat.card (Digit n) = n^2 := by
  rw [Digit,Nat.card_prod,Nat.card_zmod,pow_two]

omit g in
private lemma cards (A B : Type) [Finite A] [Finite B] [Nonempty A] [Nonempty B] :
    log (Nat.card (A × B)) = log (Nat.card A) + log (Nat.card B) := by
  rw [Nat.card_prod,Nat.cast_mul]
  apply log_mul
  all_goals exact_mod_cast Nat.card_pos.ne'

public lemma stop : log (Nat.card (Stop R m (box c H T) (N q))) ≤ T^2 := by
  have : NeZero (N q) := ⟨g.number.ne'⟩
  rw [Stop,cards,Deck,cards,cards,log_tape]
  simp only [Spare,Nat.card_fun,digit_card,Nat.card_fin,Nat.cast_pow,log_pow,log_word,width]
  tropical [g.time,g.quota,g.density,Jone c H,g.work,g.long,g.word,g.crowd']

public lemma unit : r q * log (Nat.card (Digit (N q))) = 1 := by
  rw [digit_card,Nat.cast_pow,log_pow,r]
  push_cast
  apply inv_mul_cancel₀
  have := g.day.trans g.crowd'.1
  positivity

public lemma energy : r q * log (Nat.card (Stop R m (box c H T) (N q))) ≤ T^2 := by
  tropical [g.time,g.stop,g.rate]

public lemma hole : √(r q * width R (box c H q) + 1) + 1 ≤ feeCap c R H := by
  unfold feeCap
  gcongr 3
  tropical unfold [width] [g.rate,Jone c H,g.day,g.brief,bps_pos (K:=K)]

public lemma room : exp (H * (1 + 200*q)) * N q ≤ c.base ^ box c H q := by
  have h := g.number
  have b := c.one_lt_base
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_pow]
  refine le_trans ?_ (depth_log _ _ (by linarith [g.day]))
  nlinarith [g.height',g.day,g.crowd'.2]

end Music

end Pit
end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
