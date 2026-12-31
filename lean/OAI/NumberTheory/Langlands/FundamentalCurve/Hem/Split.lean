module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.Stops
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.Slack
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Splitting limit: convergence of arrow lengths on prefixes and suffixes
implies convergence of marked lengths, provided the limits scale linearly
in duration with the same reference values. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hem

open Watch Filter
open scoped Topology unitInterval

variable {ι : Type*} {l : Filter ι} {d : ι → ℝ}

/-- Limit after normalizing by duration. -/
def Rate (l : Filter ι) (d f : ι → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun i => f i / d i) l (𝓝 x)

variable {f g : ι → ℝ} {x y : ℝ}

lemma Rate.add (hf : Rate l d f x) (hg : Rate l d g y) :
    Rate l d (fun i => f i + g i) (x + y) :=
  (Tendsto.add hf hg).congr (fun _ => (add_div ..).symm)

lemma Rate.sub (hf : Rate l d f x) (hg : Rate l d g y) :
    Rate l d (fun i => f i - g i) (x - y) :=
  (Tendsto.sub hf hg).congr (fun _ => (sub_div ..).symm)

lemma Rate.squeeze {k : ι → ℝ} {z : ℝ} (hf : Rate l d f x) (hg : Rate l d g y)
    (hx : x = z) (hy : y = z) (hd : ∀ i, 0 ≤ d i)
    (h : ∀ i, f i ≤ k i) (h' : ∀ i, k i ≤ g i) :
    Rate l d k z := by
  subst x y
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hf hg
    (fun i => div_le_div_of_nonneg_right (h i) (hd i))
    (fun i => div_le_div_of_nonneg_right (h' i) (hd i))

variable {C : Ac.{0}}

def Arrows (l : Filter ι) (d : ι → ℝ) (S : ι → RankPP C) (P : RankPP C) (c : ℝ) : Prop :=
  ∀ w : Arrow C, Rate l d (fun i => w.len (S i)) (c * w.len P)

lemma Arrows.test [RangeAPI] {S : ι → RankPP C} {P : RankPP C} {c : ℝ}
    (h : Arrows l d S P c) {X} (u : Plain (C := C) X) :
    Rate l d (fun i => score u (S i)) (c * score u P) := by
  obtain ⟨a, b, e⟩ := RangeAPI.formula u
  simp_rw [score, shape, e]
  rw [mul_sub]
  exact (h a).sub (h b)

/-- A predicate system with a family of prefixes (marker indexed by age fraction). -/
structure Roll (C : Ac.{0}) where
  S : RankPP C
  mark : I → S.Mark
  anti : Antitone mark
  young : mark 0 = ⊤
  old : mark 1 = ⊥

def Roll.run (r : Roll C) {J : Type} {X : C} (t : Marked J X) (μ : J → I) : r.S.pred X :=
  t.eval (fun j => r.mark (μ j) _)

/-- Splitting limit hypothesis. -/
structure Split (l : Filter ι) (d : ι → ℝ) (r : ι → Roll C) (P : RankPP C) : Prop where
  nonneg (i) : 0 ≤ d i
  all : Arrows l d (fun i => (r i).S) P 1
  early (a : I) : Arrows l d (fun i => (before ((r i).mark a)).rankPP) P (1 - (a : ℝ))
  late (a : I) : Arrows l d (fun i => (after ((r i).mark a)).rankPP) P a

namespace Split

variable {r : ι → Roll C} {P : RankPP C} (h : Split l d r P)

include h

lemma slack_limit (a : I) (w : Arrow C) :
    Rate l d (fun i => slack ((r i).mark a) w) 0 := by
  rw [show 0 = 1 * w.len P - (1 - (a : ℝ)) * w.len P - a * w.len P by ring]
  exact ((h.all w).sub (h.early a w)).sub (h.late a w)

variable [RangeAPI] {J : Type} {X : C} (t : Marked J X) (μ : J → I)

/-- Limit on a piece with no interior markers. -/
theorem piece {a b : I} (le : a ≤ b) (fit : ∀ j, μ j ≤ a ∨ b ≤ μ j) :
    Rate l d (fun i => slice ((r i).mark a) ((r i).mark b) ((r i).run t μ))
      (((b : ℝ) - (a : ℝ)) * score (plain t (mask μ a)) P) := by
  let u := plain t (mask μ a)
  obtain ⟨w, g⟩ := share_le u
  have padded x := ((h.early x).test u).add (h.slack_limit x w)
  have lo := ((h.early a).test u).sub (padded b)
  have hi := ((h.late b).test u).sub ((h.all.test u).sub (padded a))
  refine lo.squeeze hi (by unfold u; ring) (by unfold u; ring) h.nonneg ?_ ?_
  · intro i
    exact (sub_le_sub le_rfl (g _ _)).trans (lower _ t _ ((r i).anti le)
      (fun _ hj => (r i).anti (of_decide_eq_true hj) _))
  · intro i
    exact (upper _ t (mask μ a) ((r i).anti le)
      (fun j hj => (r i).anti ((fit j).resolve_left (of_decide_eq_false hj)) _)).trans
      (sub_le_sub le_rfl (sub_le_sub le_rfl (g _ _)))

/-- Limit of the marked length. -/
theorem length (s : Stops) (fit : s.Fits μ) :
    Rate l d (fun i => (r i).S.len ((r i).run t μ))
      (s.total μ (fun c => score (plain t c) P)) := by
  refine (tendsto_finsetSum _ (fun i _ => h.piece t μ (s.le i) (fit i))).congr ?_
  intro i
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  exact (s.telescope (fun a => share ((r i).mark a) ((r i).run t μ))).trans (by
    simp [(r i).young, (r i).old, share, (r i).S.len.bot])

end Split

end OAI.NumberTheory.Langlands.FundamentalCurve.Hem
