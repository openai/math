module

public import OAI.NumberTheory.Langlands.LatticeModifications.SaleBook
public import OAI.NumberTheory.Langlands.UFrame.Saturation
import OAI.Combinatorics.Langlands.GapSup
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Greedy extraction from arrays

If no paid array makes an appreciable contribution over a chosen denominator,
then we can find one such array after which even the *individual* requests fit
at much finer precision. This holds even without an a priori bound on page
heights, provided we test all arrays admitted by the page.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter

private lemma greedy {L : Type*} [Lattice L] [OrderBot L] [Ranked L]
    {ι : Type*} (w : ι → ℝ) (x : ι → L) (y : L)
    {ε a b : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hw : ∀ i, a ≤ w i) (hv : ∀ i, w i ≤ b)
    (h : ∀ l : Finset ι, ∑ i ∈ l, w i ≤ 1 + b → gap (l.sup x) y < ε) :
    ∃ l : Finset ι, ∑ i ∈ l, w i ≤ 1 ∧
      ∀ i, gap (x i) (y ⊔ l.sup x) ≤ ε * w i := by
  classical
  let F : Set ℝ := {r | ∃ l : Finset ι, ∑ i ∈ l, w i = r ∧ r ≤ 1 ∧ ε * r ≤ gap (l.sup x) y}
  have hne : F.Nonempty := ⟨0, ∅, by simp [gap_nonneg]⟩
  have hb : BddAbove F := by
    use 1
    rintro _ ⟨_, _, hr, _⟩
    exact hr
  obtain ⟨r, ⟨l, rfl, hle, hg⟩, hr⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup F) ha)
  refine ⟨l, hle, fun i => ?_⟩
  by_cases hi : i ∈ l
  · exact (gap_nonpos.mpr ((Finset.le_sup (f:=x) hi).trans le_sup_right)).trans
      (mul_nonneg hε.le (ha.le.trans (hw i)))
  by_contra! he
  have him : ε * ∑ i ∈ insert i l, w i ≤ gap ((insert i l).sup x) y := by
    rw [Finset.sum_insert hi, mul_add, Finset.sup_insert]
    refine le_trans (add_le_add he.le hg) ?_
    rw [sup_comm y, gap_eq, gap_eq, gap_eq, ← sup_assoc]
    exact le_of_eq (sub_add_sub_cancel ..)
  have hi1 : ∑ i ∈ insert i l, w i ≤ 1 := by
    have := him.trans_lt (h _ (by rw [Finset.sum_insert hi]; linarith [hv i]))
    exact le_of_not_gt (fun e => this.not_ge ((mul_one ε).symm.le.trans
      (mul_le_mul_of_nonneg_left e.le hε.le)))
  have := le_csSup hb ⟨_, rfl, hi1, him⟩
  rw [Finset.sum_insert hi] at this
  linarith [hw i]

namespace SaleBook

open Combinatorics.Langlands

variable {I : Type*} {U : UFrame I} {C : I → Ac}
  [∀ i, Abel (C i)] [∀ i, Tau (C i)] [∀ i, Measured (C i)]
  {S : Sound U} {X : ∀ i, C i} {sites : I → Type*}
  (B : SaleBook S X sites) (p : (Σ i, sites i) → ℝ)

private lemma basket_of_lists (l : ∀ i, Finset (sites i)) (d : ℝ)
    (hd : ∀ᶠ i in U.f, ∑ x ∈ l i, B.load i x ≤ d) :
    ∃ q ≤ p, B.Writes {x | 0 < q x} ∧
      ∀ i, B.basket q i = (l i).sup fun x => B.item i x (p ⟨i, x⟩) := by
  classical
  let q (x : Σ i, sites i) := if x.2 ∈ l x.1 then p x else min (p x) 0
  have sub (i) (x : sites i) (h : 0 < q ⟨i, x⟩) : x ∈ l i := by
    by_contra he
    simp [q, he] at h
  refine ⟨q, fun x => ?_, ⟨d, hd.mono fun i hi => ⟨_, sub i, hi⟩⟩, fun i => ?_⟩
  · unfold q
    split <;> simp
  rw [B.basket_eq q (l i) (sub i)]
  exact Finset.sup_congr rfl fun x hx => by simp [q, hx]

lemma tighten [U.CI] (y : ∀ i, Sb (X i))
    (h : ∀ q ≤ p, B.Writes {x | 0 < q x} → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in U.f, gap (B.basket q i) (y i) < ε * S.scale i) :
    ∃ q ≤ p, B.Writes {x | 0 < q x} ∧ B.Tight p (y ⊔ B.basket q) := by
  let f i x := B.item i x (p ⟨i, x⟩)
  obtain ⟨b, _, hb⟩ := B.load_le
  have hv (n : ℕ) : ∀ᶠ i in U.f,
      ∃ l : Finset (sites i), ∑ x ∈ l, B.load i x ≤ 1 ∧
        ∀ x, gap (f i x) (y i ⊔ l.sup (f i)) ≤ 1/((n:ℝ)+1) * (S.width i * B.mass i x) := by
    let ε := 1/((n:ℝ)+1)
    have he : 0 < ε := one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
    have hg : ∀ᶠ i in U.f, ∀ l : Finset (sites i), ∑ x ∈ l, B.load i x ≤ 1+b →
        gap (l.sup (f i)) (y i) < ε * S.scale i := by
      refine U.eventually_forall.mpr fun l => Ultrafilter.eventually_imp.mpr fun hl => ?_
      obtain ⟨q, hq, hw, hb⟩ := B.basket_of_lists p l _ hl
      exact (h q hq hw ε he).mono fun i hi => by rw [hb] at hi; exact hi
    filter_upwards [hb, hg, B.mass_lb] with i hb hg ha
    obtain ⟨a, ha, hax⟩ := ha
    have hw x : a / S.unit i ≤ B.load i x :=
      div_le_div_of_nonneg_right (hax x) (S.unit_pos i).le
    obtain ⟨l, hl, hy⟩ := greedy _ _ _ (mul_pos he (S.scale_pos i)) (div_pos ha (S.unit_pos i))
      hw hb hg
    refine ⟨l, hl, fun x => ?_⟩
    rw [← B.load_scale, mul_comm _ (S.scale i), ← mul_assoc]
    exact hy x
  obtain ⟨n, hn, hn'⟩ := U.diagonal hv
  obtain ⟨l, hl⟩ := U.eventually_exists.mp (hn'.mono fun i hi => hi _ le_rfl)
  obtain ⟨q, hq, hw, he⟩ := B.basket_of_lists p l 1 (hl.mono fun _ hi => hi.1)
  refine ⟨q, hq, hw, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hl, hn.eventually (eventually_ge_atTop m)] with i hi hn x
  rw [Pi.sup_apply, he]
  refine (hi.2 x).trans (mul_le_mul_of_nonneg_right (le_trans ?_ hm.le)
    (mul_pos (S.width_pos i) (B.mass_pos ..)).le)
  exact one_div_le_one_div_of_le
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    (by gcongr)

/-- Fixed budget controls the accumulation of any uniform single-site error. -/
lemma charge (h : B.Writes {x | 0 < p x}) :
    ∃ c, 0 < c ∧ ∀ᶠ i in U.f, ∀ y ε, 0 ≤ ε →
      (∀ x, gap (B.item i x (p ⟨i, x⟩)) y ≤ ε * (S.width i * B.mass i x)) →
      gap (B.basket p i) y ≤ ε * c * S.scale i := by
  obtain ⟨b, hb⟩ := h
  refine ⟨max b 1, lt_of_lt_of_le one_pos (le_max_right ..), ?_⟩
  filter_upwards [hb] with i hi y ε hε hy
  obtain ⟨l, hl, hs⟩ := hi
  rw [B.basket_eq p l hl]
  calc
    _ ≤ ∑ x ∈ l, gap (B.item i x (p ⟨i, x⟩)) y := gap_sup_left ..
    _ ≤ ∑ x ∈ l, ε * (S.width i * B.mass i x) := Finset.sum_le_sum (fun _ _ => hy _)
    _ ≤ _ := by
      simp only [← B.load_scale, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hs.trans (le_max_left ..)) (S.scale_pos i).le) hε

variable {B p} {y y' : ∀ i, Sb (X i)}

lemma Tight.gap_basket (h : B.Tight p y) (hw : B.Writes {x | 0 < p x}) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, gap (B.basket p i) (y i) ≤ ε * S.scale i := by
  obtain ⟨c, hc, hv⟩ := B.charge p hw
  filter_upwards [hv, h _ (div_pos he hc)] with i hi hy
  simpa [div_mul_cancel₀ _ hc.ne'] using hi _ _ (div_pos he hc).le hy

lemma Tight.up (h : B.Tight p y) (he : ∀ᶠ i in U.f, y i ≤ y' i) : B.Tight p y' := by
  intro ε hε
  filter_upwards [h _ hε, he] with i hi hy x
  exact (gap_anti_right hy _).trans (hi x)

lemma Tight.down (h : B.Tight p y) {q : (Σ i, sites i) → ℝ}
    (he : ∀ᶠ i in U.f, ∀ x, q ⟨i, x⟩ ≤ p ⟨i, x⟩) {H : ℝ}
    (hb : ∀ᶠ i in U.f, ∀ x, p ⟨i, x⟩ ≤ H) : B.Tight q y := by
  intro ε hε
  filter_upwards [h _ hε, he, hb, B.item_mono H] with i hi hq hp hm x
  exact (gap_mono_left (hm x _ _ (hq x) (hp x)) _).trans (hi x)

lemma basket_bound (hw : B.Writes {x | 0 < p x}) {H : ℝ}
    (hb : ∀ᶠ i in U.f, ∀ x, p ⟨i, x⟩ ≤ H) :
    ∃ c, ∀ᶠ i in U.f, rk (B.basket p i) ≤ c * S.scale i := by
  obtain ⟨c, _, hv⟩ := B.charge p hw
  obtain ⟨d, hd⟩ := B.item_cost H
  use max d 0 * c
  filter_upwards [hv, hd, hb, B.item_mono H] with i hi hx hp hm
  have a (A : Sb (X i)) : gap A ⊥ = rk A := by simp [gap_eq, Sb.rk_bot]
  rw [← a]
  refine hi ⊥ _ (le_max_right ..) fun x => ?_
  refine (gap_mono_left (hm x _ _ (hp x) le_rfl) _).trans ?_
  rw [a]
  exact (hx x).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
    (mul_pos (S.width_pos i) (B.mass_pos ..)).le)
end SaleBook

end OAI.NumberTheory.Langlands.LatticeModifications

