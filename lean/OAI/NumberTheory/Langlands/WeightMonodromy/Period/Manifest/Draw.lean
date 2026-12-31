module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Manifest.Desk
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Deposit
public import OAI.NumberTheory.Langlands.Panel.Session.SessionAPI
public import OAI.NumberTheory.Langlands.Panel.Session.SessionBasic
import OAI.NumberTheory.Langlands.Panel.Session.SessionEval
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge.TokenCarry
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Drawing from a bank

Desk argument for funding, given the score bound on token flags.
Pairing via stitched layouts tolerates microscopic errors from the carries.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Manifest

open Sight _root_.Filter

variable {r : Run} {X : GradeSeq.{0,0} UFrame.omega}
  {M : ∀ i, Signals (r.Page i) (X.sys i)}
  (m : Manifest r M)

open Topology Real

theorem mass (w) : (m.desk w).mass = 1 :=
  (m.desk w).mass_eq (tendsto_const_nhds.congr fun i => (m.len_one w i).symm)

theorem cast_card_ax (r : Run) : (Fintype.card r.C.Ax : ℝ) = (r.P.d : ℝ)^2 := by
  simp only [Canvas.Ax, Axis, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sq]

local notation "S" => m.desk m.W₀

theorem broad (θ) : (S).Clean (m.high m.W₀ θ) := m.high_clean _ (m.resident_W₀ θ)

theorem draw_lim (w) :
    Tendsto (fun i => ((m.desk w).P i).rate * log (Nat.card (r.c.Token (r.t i))))
      UFrame.omega.f (𝓝 r.c.hidden) := by
  simp_rw [m.rate_eq, ← div_eq_inv_mul]
  exact r.c.token_lim.comp r.t_ultra

variable (k : r.C.Ax)

def debt : ∀ i, m.key k i → BookPoint (r.Page i) :=
  fun i j => (m.coin k i j).debt (r.t i)

/-- The limiting token flag. -/
def draw : (S).Flag := (S).eval (m.low k) (m.debt k)

theorem calm_debt : (S).Calm (m.debt k) :=
  m.calm_neg m.W₀ (fun i j => ((m.coin k i j).pocket (r.t i)).peek)

variable [Panel.Session.API] (θ : r.Ship)

/-- Constant negative reading moves to low without incidence. -/
private lemma relays (f : ∀ i, Reading (r.Page i)) :
    (m.play m.W₀).neg θ (fun i _ => f i) =
      (S).eval (m.low k) (fun i _ => (f i).negPoint) :=
  ((S).spec.eval_book (m.broad θ) (m.mild_neg _ f)).trans
    ((S).spec.eval_book (m.low_clean k) (m.mild_neg _ f)).symm

private lemma scaled_bank [Panel.BookAPI] (T : Set r.C.I) (h : r.c.bank ⊆ T) :
    pairing (m.draw k) ((m.play m.W₀).neg θ (m.bay.coords Tᶜ)) = r.c.hidden := by
  unfold draw Bay.coords
  rw [m.relays k, ← one_mul r.c.hidden, ← m.mass m.W₀]
  refine (S).eval_pair_eq (m.low_clean k) (m.calm_debt k)
    (m.calm_neg _ _) (m.draw_lim m.W₀) (.of_forall fun i j A => ?_)
  rw [debt, Challenge.Coin.pair_bank _ _ _ _ h, Panel.book_rate, mul_assoc]

private lemma clean_fresh_neg (T : Set r.C.I) (h : T ⊆ r.c.bankᶜ) :
    0 ≤ pairing (m.draw k) ((m.play m.W₀).neg θ (m.bay.coords Tᶜ)) := by
  unfold draw Bay.coords
  rw [m.relays k]
  refine (S).eval_pair_nonneg (m.low_clean k) (m.calm_debt k)
    (m.calm_neg _ _) tendsto_const_nhds (.of_forall fun i j A => ?_)
  rw [debt, Challenge.Coin.pair_fresh_neg _ _ _ _ h, mul_zero, neg_zero]

private lemma via_stitch (hθ : ∀ i, (θ i).j ≤ r.J i)
    (f : m.bay.Scan) {a} (ha : Tendsto a UFrame.omega.f (𝓝 (0 : ℝ)))
    (h : ∀ᶠ i in UFrame.omega.f, ∀ j n (A : (S).C i),
      r.c.Reach (r.t i) (θ i).j (m.coin k i j).u (m.bay.label i (θ i) n) →
      -(len _ A * a i) ≤ pairing (((S).P i).book A (m.debt k i j))
        (((S).P i).book A (f i n).point)) :
    0 ≤ pairing (m.draw k) ((m.play m.W₀).pos θ f) := by
  obtain ⟨E,inst,u,v,L,edge,hL,hu,hv⟩ := m.stitch k θ hθ
  have hc := m.calm_point m.W₀ f
  unfold draw
  simp only [play, ← (S).spec.refines hL (m.low_clean k) hu (m.calm_debt k),
    ← (S).spec.refines hL (m.broad θ) hv hc]
  exact (S).eval_pair_nonneg hL ((m.calm_debt k).comp u) (hc.comp v) ha
    (h.mono fun i hi j A => hi _ _ A (edge i j))

private lemma raw [Panel.BookAPI] (l : r.C.Tags) (h : ∀ i, (θ i).j = r.shift i l)
    (tag : (i : ℕ) → m.bay.Mark i → r.C.Tags → r.First i)
    (ht : ∀ i n, ∃ k, tag i n k = 1) :
    0 ≤ pairing (m.draw k) ((m.play m.W₀).pos θ (m.bay.raw θ l tag ht)) := by
  obtain ⟨D,-,hh⟩ := r.c.exists_soundFee
  have hj i : (θ i).j ≤ r.J i := (h i).le.trans (r.c.shift_lt _ _).le
  have hv : Tendsto (fun i => ((S).P i).rate) UFrame.omega.f (𝓝 0) := by
    simp_rw [m.rate_eq]
    exact tendsto_inv_atTop_zero.comp r.divisor_top
  have htend := ((hv.const_mul (200 * (1 + 2 * D))).mul (m.draw_lim m.W₀)).sqrt
  rw [mul_zero, zero_mul, sqrt_zero] at htend
  apply m.via_stitch k θ hj _ htend
  filter_upwards [r.t_ultra.eventually hh] with i hi j n A he
  rw [h] at he
  have hb := hi.pairing _ _ _ _ (m.sparse m.W₀ i A) he (ht i n)
  rw [Panel.book_rate] at hb
  rw [neg_le, ← Real.sqrt_sq ((len _).nonneg A), ← sqrt_mul (sq_nonneg _)]
  apply le_sqrt_of_sq_le
  rw [neg_sq]
  exact hb.trans (by apply le_of_eq; ring)

theorem funds [Panel.BookAPI] [CutRepAPI]
    (score : ∀ z, 2 * ∑ k, pairing z (m.draw k) ≤ dist z 0 ^ 2 + r.c.cash) :
    ∃ x, Bay.Funded (m.play m.W₀) x := by
  have := CutRepAPI.complete (S).cuts
  refine Bay.Deposit.funded {
    score := score
    bank_neg := ?_
    fresh_neg := fun k θ => m.clean_fresh_neg k θ
    fresh := ?_
    raw := fun k θ l => m.raw k θ l }
  · intro θ T h
    simp_rw [m.scaled_bank _ _ T h]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cast_card_ax, Challenge.cash, mul_comm]
  · intro k θ hj f hf
    refine m.via_stitch k θ hj f tendsto_const_nhds (.of_forall fun i j n A _ => ?_)
    rw [debt, Challenge.Coin.pair_fresh _ _ _ _ (hf i n), mul_zero, neg_zero]

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Manifest
