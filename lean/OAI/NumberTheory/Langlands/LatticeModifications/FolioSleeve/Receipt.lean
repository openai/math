module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Metrics
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race

/-!
# FolioSleeve badge receipt specification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

variable (S : Scheme) (d : Draft) (T : Tray)

/-- Lit dust geometry (one token = one group).
Each grain has companions in every color: two of width z/4,
from the reserve of total width 1 in that color. -/
structure Companions (t : Token) (F : Face) : Prop where
  many : (S.stroke d t).grains.card = 2 * (Easel.dials d).M
  chips : (S.stroke d t).p.w = S.fan t.slot
  each : ∀ Y ∈ (S.stroke d t).grains, S.arity Y = S.fan t.slot ∧
    ∀ c, breadth d Y c = if c ∈ F then S.fan t.slot * ((Easel.dials d).z : ℝ) else 0
  paid : ∀ c, breadth d (S.stroke d t).paid c = if c ∈ F then 1 else 0
  chip_sizes : ∀ Y ∈ (S.stroke d t).grains, ∀ x ∈ Y,
    scale d * x.q = (Easel.dials d).z
  pieces : ∀ y ∈ (S.stroke d t).paid, scale d * y.q = ((Easel.dials d).z : ℝ)/4
  chip_count : ∀ Y ∈ (S.stroke d t).grains, ∀ c ∈ F,
    (Y.filter (fun x => x.col = c)).card = S.fan t.slot
  piece_count : ∀ c ∈ F, ((S.stroke d t).paid.filter (fun x => x.col = c)).card =
    4 * (Easel.dials d).M
  faster : ∀ Y ∈ (S.stroke d t).grains, ∀ x ∈ Y, ∀ y ∈ (S.stroke d t).paid, T.lags x y
  group : ∀ c, S.net d {t} c = if c ∈ F then -1 else 0

/-- Quality of the entire bright inventory (irrespective of usage budgets).
`ε` is a simultaneous accuracy tolerance. -/
structure Receipt (ε : ℝ) : Prop where
  legible : S.Legible d T
  stretch : 1 < scale d ∧ scale d ≤ 1 + min ε 1
  keeps : float d.n ≤ scale d - 1 ∧ scale d - 1 ≤ 2 * float d.n
  premium_coin : ∃ k : ℕ, scale d - 1 = k * ((Easel.dials d).z : ℝ)
  dyadic : ∀ t ∈ T.kit.tokens, t.Dry →
    ∃ k : ℕ, scale d * t.pay.q = k * ((Easel.dials d).z : ℝ)
  companion : ∀ t ∈ T.kit.tokens, S.lights t →
    ∀ F, t.kind = .dust F → S.Companions d T t F
  order : ∀ t u, T.kit.score t < T.kit.score u →
    ∀ x ∈ (S.stroke d t).badges, ∀ y ∈ (S.stroke d u).badges, T.lags x y
  tabulate : ∀ A ⊆ T.kit.tokens, S.Bright A →
    ∀ gross, S.cost d gross A = ∑ t ∈ A, S.tab d gross t
  delta : ∀ A ⊆ T.kit.tokens, S.Bright A →
    (∀ x ∈ S.base d A, ((d.n:ℝ)^2 + 1) * (scale d * x.q) ≤ ε) ∧
    (∀ Y ∈ S.dust d A, ((d.n:ℝ)^2 + 1) * size d Y ≤ ε)
  drift : ∀ A ⊆ T.kit.tokens, S.Bright A →
    ∀ c, A.width c ≤ S.net d A c
  rms : ∀ A ⊆ T.kit.tokens, S.Bright A →
    ∀ c, S.variance d A c ≤ ε * (scale d - 1)^2
  upward : ∀ A ⊆ T.kit.tokens, S.Bright A →
    ∀ c, scale d * A.width c ≤ S.net d A c ∧ S.net d A c ≤ scale d * A.width c + ε
  reserve : ∀ A R : Tokens, R ⊆ A → R.Plain → R.width ≤ A.width →
    ∃ X, Principal A X ∧ R ⊆ X
  surplus : ∀ A ⊆ T.kit.tokens, S.Bright A →
    0 ≤ A.width → ∀ t ∈ A, ∀ F, t.kind = .dust F →
    ∀ c ∈ F, scale d * A.width c + (scale d - 1) ≤ S.net d A c

/-- Sum of squares of all the absolute sizes (gross charge for dust). -/
def squares (A : Tokens) : ℝ :=
  ∑ x ∈ S.base d A, (scale d * x.q)^2 +
  ∑ Y ∈ S.dust d A, (size d Y)^2

variable {S d T}

private lemma small_sum {α : Type} (s : Finset α) (f : α → ℝ)
    {m ε : ℝ} (h : ∀ x ∈ s, m * f x ≤ ε) (hf : ∀ x, 0 ≤ f x) :
    m * (∑ x ∈ s, (f x)^2) ≤ ε * ∑ x ∈ s, f x := by
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun x k => ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x k) (hf x)

lemma Receipt.small {ε : ℝ} (h : S.Receipt d T ε)
    {A : Tokens} (a : A ⊆ T.kit.tokens) (l : S.Bright A)
    (low : S.cost d true A ≤ (d.n:ℝ)^2 + 1) :
    S.squares d A ≤ ε := by
  have pos (x : Badge) : 0 ≤ scale d * x.q :=
    mul_nonneg (by linarith [h.stretch.1]) (Rat.cast_nonneg.mpr x.pos.le)
  obtain ⟨hp,hg⟩ := h.delta A a l
  refine le_of_mul_le_mul_left ?_ (show 0 < (d.n:ℝ)^2 + 1 by positivity)
  rw [squares,mul_add,mul_comm _ ε]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by
    have := h.stretch.2.trans (add_le_add le_rfl (min_le_left ..))
    linarith [h.stretch.1]))
  rw [cost,mul_add]
  exact add_le_add (small_sum _ _ hp pos)
    (small_sum _ _ hg fun _ => Finset.sum_nonneg fun x _ => pos x)

end Scheme

open Filter

class ReceiptLaw : Prop where
  receipts {I : Type} {U : UFrame I} {D : Deck U} {t : Tempo U} {S : Scheme}
    (h : S.Choir D t) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in U.f, S.Receipt (t.design.seq i) (D.tray i) ε

end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
