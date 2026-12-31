module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Day.Interest

/-!
# Slot sticker fare
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Fare

set_option autoImplicit false

open scoped Classical
open Chorale Filter
open scoped _root_.Topology

variable {Z : Finset ℕ} {ι : Type} [Fintype ι]

open Crystal.Singer
variable (q : Charge Z) (k : Z) (n : ℕ)

/-- Unit charge for gap g. `k` affects score. -/
def ticket (p : Pitch) (g : ℝ) :=
  Real.exp (-(q.s k - g)) * (p.atGap g - p.atGap (g + q.δ))

lemma ticket_nonneg (p : Pitch) (g) : 0 ≤ ticket q k p g :=
  mul_nonneg (Real.exp_pos _).le
    (sub_nonneg.mpr (p.anti (le_add_of_nonneg_right q.pos.le)))

/-- Min unit charge after geometry tilt. -/
def minBill (p : Pitch) :=
  Real.exp (-q.s k) * p.cheap n q.δ q.gaps q.ne

lemma choose (p : Pitch) :
    ∃ g ∈ q.gaps, levy n g * ticket q k p g = minBill q k n p := by
  obtain ⟨g, hg, opt⟩ := q.gaps.exists_mem_eq_inf' q.ne (p.tilt n q.δ)
  refine ⟨g, hg, ?_⟩
  rw [ticket, minBill, Pitch.cheap, opt, Pitch.tilt,
    show -(q.s k-g) = -q.s k + g by ring, Real.exp_add]
  ring

lemma min_nonneg (p : Pitch) : 0 ≤ minBill q k n p := by
  obtain ⟨g, hg, e⟩ := choose q k n p
  exact e ▸ mul_nonneg (Day.levy_pos _ (q.good _ hg)).le (ticket_nonneg ..)

lemma charge (p) : q.rate n p = ∏ k, minBill q k n (p k) := by
  unfold Charge.rate minBill
  rw [Finset.prod_mul_distrib]
  rfl

lemma rate_nonneg (p) : 0 ≤ q.rate n p := by
  rw [charge]
  exact Finset.prod_nonneg fun _ _ => min_nonneg ..

def punch (g : Z → ℝ) : Box Z where
  lo := g
  hi k := g k + q.δ
  across := Finset.univ

lemma valid (g) (good : ∀ k, g k ∈ q.gaps) :
    (punch q g).Valid :=
  ⟨fun k => (q.good _ (good k)).le, fun _ _ => le_add_of_nonneg_right q.pos.le⟩

lemma punches (p g) :
    decay (q.s - g) * (punch q g).bill p =
      ∏ k, ticket q k (p k) (g k) := by
  simp [ticket, punch, decay, Box.bill, Box.share, Finset.prod_mul_distrib]

def raise (g : ℝ) (j : Z) := if k=j then g+q.δ else g

lemma call (g : Z → ℝ) (j) :
    (punch q g).call j = fun k => raise q k (g k) j := by
  funext k
  by_cases e : k=j <;> simp [Box.call, punch, raise, e]

lemma move (g j) :
    q.s k-g+raise q k g j = q.next j k := by
  by_cases e : k=j
  · simp [raise, Charge.next, e]; ring
  · simp [raise, Charge.next, e]

lemma next_nonneg (j) : 0 ≤ q.next j := by
  intro k
  change 0 ≤ q.next j k
  by_cases e : k=j
  · simpa [Charge.next, e] using
      (add_nonneg (show 0 ≤ q.s j from q.nonneg j) q.pos.le)
  · simpa [Charge.next, e] using (show 0 ≤ q.s k from q.nonneg k)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Fare
