module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram.Valid.RayShrink
import OAI.NumberTheory.Langlands.RankAdapters
import Mathlib.Tactic.Linarith

/-!
# Rectangular principle

A row per mask. A depth schedule per row, giving a nominal price
for each. We want to estimate the joint rank by **throughput**:
the sum of the prices, *each* capped at the corresponding row
capacity. (Not just the minimum of two sums.)

Three inputs:
* **upper**: the sum of capacities is an upper bound on the joint
  rank, also on any subfamily. Through large depth t.
* **auxiliary**: *some* schedule b matches capacities, achieving
  full rank.
* **boost**: there is also an upper bound when lowering floors by B
  (capacities increase naturally); mask interpolation holds in the
  extra slabs.

Claim: throughput accurately predicts rank for **any** schedule
through depth B. Errors are absolute, not multiplied by cardinality.

Proof: leading decomposition plus floor shift for *each row*
separately. In the boosted situation schedule b+B still achieves
full rank by interpolation: the leading contributions of depths t
are essentially the same as those of b+B. This near redundancy
transfers to the original floor in an abundance of ways; that gives
the desired lower bound on leading contributions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr Finset

variable {V A G ι : Type} [Fintype V] [Fintype A]
variable {C : Ac} [Abel C] [Measured C]
variable (D : Diagram C V A G) (W : World V A G)
variable (x : A → ℝ) (a : V → ℝ)
variable (w : ℝ) (s : Finset ι) (J : ι → Band G)

/-- Hypotheses of the rectangular principle. -/
structure Rectangle (m : ι → ℝ) (b : ι → V → ℝ) (B t : V → ℝ) (e : ℝ) : Prop where
  valid : D.Valid W
  pos (v) : 0 < W.n v
  width_nonneg : 0 ≤ width x
  degree : 0 ≤ W.degree a
  order : 0 ≤ w
  short : ∀ i ∈ s, W.Short (J i)
  aux : ∀ i ∈ s, 0 ≤ b i
  boost : 0 ≤ B
  depths : ∀ i ∈ s, b i + b i + B ≤ t
  lower : (∑ i ∈ s, m i) - e ≤ rk (s.sup fun i => row D W x a w (J i) (b i))
  fee : ∑ i ∈ s, max (mass w (J i) * W.dot (b i) - m i) 0 ≤ e
  interp : ∀ v, 0 < B v → SlabInject D W x w s J v
  upper : ∀ u ⊆ s, rk (u.sup fun i => row D W x a w (J i) t) ≤ (∑ i ∈ u, m i) + e
  boosted : ∀ u ⊆ s, rk (u.sup fun i => row D W x (a - B) w (J i) t) ≤
    (∑ i ∈ u, (m i + mass w (J i) * W.dot B)) + e

namespace Rectangle

variable {D W x a w s J}
variable {m : ι → ℝ} {b : ι → V → ℝ} {B t : V → ℝ} {e : ℝ}
variable (h : Rectangle D W x a w s J m b B t e) {i : ι}

include h

lemma boosted_lower :
    (∑ i ∈ s, (m i + mass w (J i) * W.dot B)) - e ≤
      rk (s.sup fun i => row D W x (a - B) w (J i) (b i + B)) := by
  rw [sum_add_distrib, ← sum_mul, add_sub_right_comm]
  exact (add_le_add h.lower le_rfl).trans (h.valid.row_boost h.pos h.width_nonneg
    h.degree h.order h.short h.boost h.interp h.aux)

lemma boosted_le (hi : i ∈ s) : b i + B ≤ t :=
  (add_le_add (le_add_of_nonneg_right (h.aux i hi)) le_rfl).trans (h.depths i hi)

lemma B_le (hi : i ∈ s) : B ≤ t :=
  (le_add_of_nonneg_left (h.aux i hi)).trans (h.boosted_le hi)

section lead

variable [LinearOrder ι]

def base (_h : Rectangle D W x a w s J m b B t e) (z) (i : ι) : Sb (D.box x z) :=
  ({j ∈ s | j < i}).sup fun j => row D W x z w (J j) t

/-- Leading contribution for row i, floor z, schedule r. -/
def lead (z : V → ℝ) (i : ι) (r : V → ℝ) : ℝ :=
  gap (row D W x z w (J i) r) (h.base z i)

lemma lead_translate (hi : i ∈ s) {y z} (hz : W.degree y = W.degree z) (r) :
    h.lead y i r = h.lead z i r :=
  h.valid.row_gap_translate h.width_nonneg hz h.order (h.short i hi)
    (fun j hj => h.short j (mem_filter.mp hj).1) r (fun _ => t)

lemma lead_mono (z i) : Monotone (h.lead z i) :=
  fun _ _ hr => gap_mono_left (h.valid.row_depth h.width_nonneg hr) _

lemma push_base {y z} (hz : y ≤ z) (i) :
    (D.shrink x y x z).push (h.base y i) ≤ h.base z i := by
  unfold base
  rw [push_sup_finset]
  exact sup_mono_fun fun j hj => h.valid.push_row_le le_rfl h.width_nonneg hz h.order
    (h.short j (mem_filter.mp hj).1) (add_le_add hz le_rfl)

/-- The row redundancy transfers to any replacement d of equal cost. -/
lemma transfer (hi : i ∈ s) {d} (hd : 0 ≤ d) (hd' : d ≤ b i + B)
    (he : W.dot d = W.dot (b i)) :
    h.lead a i (b i) - h.lead a i d ≤
      h.lead (a - B) i t - h.lead (a - B) i (b i + B) := by
  let z := a + b i - d
  have hz : a - B ≤ z := by
    dsimp [z]
    rwa [le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add, add_assoc, add_le_add_iff_left]
  have hdeg : W.degree a = W.degree z := by rw [W.degree_sub, W.degree_add, he, sub_add_cancel]
  rw [h.lead_translate hi hdeg, h.lead_translate hi hdeg d]
  let R y := row D W x y w (J i)
  let f := D.shrink x (a - B) x z
  have ed : f.push (R (a - B) (b i + B)) = R z d :=
    h.valid.push_row le_rfl h.width_nonneg hz h.order (h.short i hi) (fun _ => rfl) (by
      dsimp only [z]
      rw [sub_add_cancel, add_comm (b i), ← add_assoc, sub_add_cancel])
  have eb : R z (b i) ≤ f.push (R (a - B) t) := by
    have e : f.push (R (a - B) (b i + b i + B)) = R z (d + b i) :=
      h.valid.push_row le_rfl h.width_nonneg hz h.order (h.short i hi) (fun _ => rfl) (by
        dsimp only [z]
        rw [← add_assoc _ d, sub_add_cancel, add_comm (b i + b i),
          ← add_assoc, sub_add_cancel, add_assoc])
    calc
      _ ≤ R z (d + b i) := h.valid.row_depth h.width_nonneg (le_add_of_nonneg_left hd)
      _ ≤ _ := e.ge.trans (f.push_mono (h.valid.row_depth h.width_nonneg (h.depths i hi)))
  let X := R (a - B) (b i + B) ⊔ h.base (a - B) i
  have ex : f.push X ≤ R z d ⊔ h.base z i := by
    dsimp only [X]
    rw [Mor.push_sup]
    exact sup_le_sup ed.le (h.push_base hz i)
  calc
    _ ≤ gap (R z (b i)) (R z d ⊔ h.base z i) := gap_sub_le ..
    _ ≤ gap (f.push (R (a - B) t)) (f.push X) :=
      (gap_mono_left eb _).trans (gap_anti_right ex _)
    _ ≤ gap (R (a - B) t) X := f.gap_push ..
    _ = _ := by
      have e := gap_add (R (a - B) t) (R (a - B) (b i + B)) (h.base (a - B) i)
      rw [sup_eq_left.mpr (h.valid.row_depth h.width_nonneg (h.boosted_le hi))] at e
      exact eq_sub_of_add_eq e.symm

lemma deficit (hi : i ∈ s) {c} (hc : 0 ≤ c) (hc' : c ≤ B) :
    min (m i) (mass w (J i) * W.dot c) - h.lead a i c ≤
      (m i - h.lead a i (b i)) +
      (h.lead (a - B) i t - h.lead (a - B) i (b i + B)) +
      max (mass w (J i) * W.dot (b i) - m i) 0 := by
  have hb := h.aux i hi
  rcases le_total (W.dot (b i)) (W.dot c) with he | he
  · obtain ⟨d, hd, hdc, hd'⟩ := W.trim hc (W.dot_nonneg h.pos hb) he
    apply le_add_of_le_of_nonneg _ (le_max_right ..)
    refine (sub_le_sub (min_le_left ..) (h.lead_mono a i hdc)).trans ?_
    rw [← sub_add_sub_cancel (m i) (h.lead a i (b i)) (h.lead a i d)]
    exact add_le_add le_rfl (h.transfer hi hd
      (hdc.trans (hc'.trans (le_add_of_nonneg_left hb))) hd')
  · obtain ⟨r, hr, hrb, hr'⟩ := W.trim hb (sub_nonneg.mpr he)
      (sub_le_self _ (W.dot_nonneg h.pos hc))
    have hd : W.dot (r + c) = W.dot (b i) := by rw [W.dot_add, hr', sub_add_cancel]
    have j := h.transfer hi (add_nonneg hr hc) (add_le_add hrb hc') hd
    have k : h.lead a i (r + c) ≤
        mass w (J i) * W.dot (b i) - mass w (J i) * W.dot c + h.lead a i c := by
      rw [← hd]
      apply (gap_triangle _ (row D W x a w (J i) c) _).trans
      exact add_le_add (h.valid.row_gap h.width_nonneg h.order le_rfl le_rfl (h.short i hi)
        hc (le_add_of_nonneg_left hr)) le_rfl
    refine le_trans ?_ (add_le_add le_rfl (le_max_left ..))
    refine (sub_le_sub (min_le_right ..) le_rfl).trans ?_
    linarith only [j, k]

lemma sum_lead (z) {r : ι → V → ℝ} (hr : ∀ i ∈ s, r i ≤ t) :
    (∑ i ∈ s, h.lead z i (r i)) ≤ rk (s.sup fun i => row D W x z w (J i) (r i)) :=
  (isRank_rk (Sb.rk_bot _)).sum_prior_le (V := fun i => row D W x z w (J i) t)
    (fun i hi => h.valid.row_depth h.width_nonneg (hr i hi))

lemma le_sum_lead {z} {r : ι → V → ℝ} (hr : ∀ i ∈ s, r i ≤ t) {n : ι → ℝ}
    (hl : (∑ i ∈ s, n i) - e ≤ rk (s.sup fun i => row D W x z w (J i) (r i)))
    (hu : ∀ u ⊆ s, rk (u.sup fun i => row D W x z w (J i) t) ≤ (∑ i ∈ u, n i) + e) :
    (∑ i ∈ s, n i) - 7 * e ≤ ∑ i ∈ s, h.lead z i (r i) := by
  let X i := row D W x z w (J i) t
  let Y i := row D W x z w (J i) (r i)
  have hy : ∀ i ∈ s, Y i ≤ X i := fun i hi => h.valid.row_depth h.width_nonneg (hr i hi)
  have g := isRank_rk (Sb.rk_bot (D.box x z))
  have gn := g.nuisance_le hu (hl.trans (rk_mono (sup_mono_fun hy)))
  rw [show 7 * e = e + 6 * e by ring, ← sub_sub, sub_le_iff_le_add]
  exact hl.trans ((g.le_sum_prior hy).trans (add_le_add le_rfl gn))

end lead

/-- Rectangular principle: lower bound on joint rank by throughput. -/
theorem throughput [Fintype ι] {c : ι → V → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (hc' : ∀ i ∈ s, c i ≤ B) :
    (∑ i ∈ s, min (m i) (mass w (J i) * W.dot (c i))) - 16 * e ≤
      rk (s.sup fun i => row D W x a w (J i) (c i)) := by
  let := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have j := h.le_sum_lead (fun i hi =>
    (le_add_of_nonneg_right h.boost).trans (h.boosted_le hi)) h.lower h.upper
  have k := h.le_sum_lead (fun _ hi => h.boosted_le hi) h.boosted_lower h.boosted
  have l := (h.sum_lead (a - B) (r := fun _ => t) (fun _ _ => le_rfl)).trans
    (h.boosted s Subset.rfl)
  refine le_trans ?_ (h.sum_lead a fun i hi => (hc' i hi).trans (h.B_le hi))
  rw [sub_le_comm, ← sum_sub_distrib]
  refine (sum_le_sum (fun i hi => h.deficit hi (hc i hi) (hc' i hi))).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib]
  linarith only [j, k, l, h.fee]

/-- In particular full capacities imply near saturation. -/
theorem full [Fintype ι] {c : ι → V → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (hc' : ∀ i ∈ s, c i ≤ B)
    (hp : ∀ i ∈ s, m i ≤ mass w (J i) * W.dot (c i)) :
    gap (s.sup fun i => row D W x a w (J i) t)
      (s.sup fun i => row D W x a w (J i) (c i)) ≤ 17 * e := by
  rw [gap_of_ge (sup_mono_fun fun i hi =>
    h.valid.row_depth h.width_nonneg ((hc' i hi).trans (h.B_le hi)))]
  refine (sub_le_sub (h.upper s Subset.rfl) (h.throughput hc hc')).trans ?_
  rw [sum_congr rfl (fun i hi => min_eq_left (hp i hi))]
  exact le_of_eq (by ring)

end Rectangle

/-- Throughput upper bound: use capacity or price, whichever is cheaper. -/
theorem throughput_upper {X : C} {s : Finset ι} {Y Z : ι → Sb X} {m p : ι → ℝ} {e : ℝ}
    (hm : ∀ u ⊆ s, rk (u.sup Z) ≤ (∑ i ∈ u, m i) + e)
    (hy : ∀ i ∈ s, Y i ≤ Z i) (hp : ∀ i ∈ s, rk (Y i) ≤ p i) :
    rk (s.sup Y) ≤ (∑ i ∈ s, min (m i) (p i)) + e := by
  have g := isRank_rk (Sb.rk_bot X)
  let P i := m i ≤ p i
  classical
  rw [← sum_filter_add_sum_filter_not s P, add_right_comm _ _ e]
  conv_lhs => rw [← filter_union_filter_not_eq P s, sup_union]
  refine (g.sup_le ..).trans (add_le_add ?_ ?_)
  · rw [sum_congr rfl (fun _ hi => min_eq_left (mem_filter.mp hi).2)]
    exact (g.mono (sup_mono_fun (fun i hi => hy i (mem_filter.mp hi).1))).trans
      (hm _ (filter_subset ..))
  · refine (g.finset_sup_le ..).trans (sum_le_sum fun i hi => ?_)
    rw [min_eq_right (le_of_not_ge (mem_filter.mp hi).2)]
    exact hp i (mem_filter.mp hi).1

variable {D W x a w s J}

theorem Rectangle.estimate [Fintype ι] {m b B t e} (h : Rectangle D W x a w s J m b B t e)
    {c : ι → V → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) (hc' : ∀ i ∈ s, c i ≤ B) :
    |rk (s.sup fun i => row D W x a w (J i) (c i)) -
      ∑ i ∈ s, min (m i) (mass w (J i) * W.dot (c i))| ≤ 16 * e := by
  have he : 0 ≤ e := (sum_nonneg fun _ _ => le_max_right ..).trans h.fee
  rw [abs_sub_le_iff]
  refine ⟨?_, sub_le_comm.mp (h.throughput hc hc')⟩
  rw [sub_le_iff_le_add']
  refine le_trans ?_ (add_le_add le_rfl (show e ≤ 16 * e by linarith only [he]))
  exact throughput_upper h.upper
    (fun i hi => h.valid.row_depth h.width_nonneg ((hc' i hi).trans (h.B_le hi)))
    (fun i hi => h.valid.row_rank h.order (h.short i hi) (hc i hi))

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
