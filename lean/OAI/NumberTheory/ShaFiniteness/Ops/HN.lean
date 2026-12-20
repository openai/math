module

public import OAI.NumberTheory.ShaFiniteness.Tape.Delay
public import OAI.NumberTheory.ShaFiniteness.Ops.Paving
import Mathlib.Topology.Algebra.Group.Order

/-!
# Pairing support from optimizer cuts

Calibrate a cut-level degree at its Harder–Narasimhan flag. Here we need
only the cut optimizer problem; we do **not** assume a minimizer of an
objective over flags as in the cone-cost calibration theory.

* Pairing any admissible cut against the flag dominates its degree.
* Equality holds on every optimizer (thus on all cuts of the flag).

The key step is that when we pave the HN flag and grade a cut to each
bin, the total relative degree has only increased (the same argument
will work for a *different* charged degree). Within each bin the HN
degree is bounded via optimality.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Delay
open Ops OAI.NumberTheory.HeckeWeil.AR

variable {X : Type*} [Flags X]

/-- A bounded HN flag of a delay problem. -/
structure AtPrice (D : Delay (Obj X)) (x : X) : Prop extends D.Good where
  capped : Capped x
  cut_eq (t : ℝ) : cut x t = D.leader (-t)
  deg_bot : D.deg ⊥ = 0

variable {D : Delay (Obj X)} {x : X} {W : Obj X}

/-- Degree increases on grading, by repeated supermodularity.
Here `x` is arbitrary; only its chain of cuts is used. -/
lemma Good.le_sum_gr (h : D.Good) (hbot : D.deg ⊥ = 0) (p : Paving x)
    (chain : ∀ i, D.Small (p.chain i)) (hW : D.Small W) :
    D.deg W ≤ ∑ i, (D.deg (p.gr i W) - D.deg (p.lo i)) := by
  calc
    D.deg W = ∑ i, (D.deg (W ⊓ p.hi i) - D.deg (W ⊓ p.lo i)) := by
      simpa [hbot] using (p.sum_through (fun U => D.deg (W ⊓ U))).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have k : D.Small (p.lo i) := chain _
      have l : D.Small (p.hi i) := chain _
      have u := h.super (h.inf hW l) k
      rw [p.slice] at u
      unfold Paving.gr
      linarith

lemma Good.sub_le_of_opt (h : D.Good) {s : ℝ} (hW : D.Opt (-s) W)
    {U} (hU : D.Small U) :
    D.deg U - D.deg W ≤ s * (len U - len W) := by
  linarith [hW.2, h.bound hU (-s)]

namespace AtPrice
variable (h : D.AtPrice x)
include h

lemma opt_cut (t) : D.Opt (-t) (cut x t) := by
  rw [h.cut_eq]
  exact h.toGood.opt_leader _

lemma le_upper (p : Paving x) (hW : D.Small W) :
    D.deg W ≤ pair p.upper (ind W) := by
  rw [p.pair_upper]
  refine (h.toGood.le_sum_gr h.deg_bot p (fun i => (h.opt_cut _).1) hW).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  exact h.toGood.sub_le_of_opt (h.opt_cut (p.right i))
    (h.sup (h.inf hW (h.opt_cut (p.left i)).1) (h.opt_cut (p.right i)).1)

lemma lower_le (p : Paving x) {s : ℝ} (hW : D.Opt s W) :
    pair p.lower (ind W) ≤ D.deg W := by
  rw [p.pair_lower]
  calc
    _ ≤ ∑ i, (D.deg (W ⊓ p.hi i) - D.deg (W ⊓ p.lo i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : D.Opt (-p.left i) (p.hi i) := h.opt_cut _
      have hu : D.Small (W ⊓ p.lo i) := h.inf hW.1 (h.opt_cut (p.right i)).1
      rcases lt_or_ge (-p.left i) s with ht|ht
      · rw [p.mass_eq, inf_eq_right.mpr (h.toGood.opt_mono hi hW ht)]
        linarith [h.toGood.sub_le_of_opt hi hu]
      · have hw : W ≤ p.hi i := by
          change W ≤ cut x (p.left i)
          rw [h.cut_eq]
          exact (Good.le_leader hW).trans (h.toGood.mono ht)
        refine (mul_le_mul_of_nonneg_right (le_neg.mpr ht) (p.mass_nonneg i W)).trans ?_
        rw [p.mass_eq, inf_eq_left.mpr hw]
        linarith [hW.2, h.bound hu s]
    _ = _ := by simpa [h.deg_bot] using p.sum_through (fun U => D.deg (W ⊓ U))

private lemma exists_tight (W : Obj X) {ε : ℝ} (he : 0 < ε) :
    ∃ p : Paving x, pair p.upper (ind W) ≤ pair p.lower (ind W) + ε := by
  have hw : 0 < len W + 1 := add_pos_of_nonneg_of_pos (len_nonneg _) one_pos
  obtain ⟨p,hp⟩ := Paving.exists_of_capped h.capped (div_pos he hw)
  use p
  rw [Paving.upper, pair_shift_left, len_ind]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    p.grid.mesh_nonneg).trans ((le_div_iff₀ hw).mp hp))

/-- Degree support inequality. -/
lemma support (hW : D.Small W) : D.deg W ≤ pair x (ind W) := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨p,hp⟩ := exists_tight h W he
  exact (h.le_upper p hW).trans (hp.trans (add_le_add
    (pair_mono_left p.lower_le (ind_nonneg W)) le_rfl))

lemma eq_pair {s : ℝ} (hW : D.Opt s W) : D.deg W = pair x (ind W) := by
  refine (h.support hW.1).antisymm (le_of_forall_pos_le_add fun ε he => ?_)
  obtain ⟨p,hp⟩ := exists_tight h W he
  exact (pair_mono_left p.le_upper (ind_nonneg W)).trans
    (hp.trans (add_le_add (h.lower_le p hW) le_rfl))

lemma eq_pair_cut (t) : D.deg (cut x t) = pair x (ind (cut x t)) :=
  h.eq_pair (h.opt_cut t)

lemma deg_top : D.deg ⊤ = len x := by
  obtain ⟨a,b,ha,_⟩ := h.capped
  have k := h.eq_pair_cut a
  rw [anchor_le_iff.mp ha, ind_top, pair_anchor, one_mul] at k
  exact k

variable {E : Delay (Obj X)} {y : X}

/-- Compare prices by increasing differences of degrees (allowing offsets). -/
lemma compare (k : E.AtPrice y) (a b : ℝ) (small : ∀ U, D.Small U ↔ E.Small U)
    (inc : ∀ ⦃U V⦄, D.Small U → D.Small V → U ≤ V →
      D.deg V + a * len V - (D.deg U + a * len U) ≤
        E.deg V + b * len V - (E.deg U + b * len U)) :
    shift x a ≤ shift y b := by
  apply le_iff_cut.mpr
  intro t
  rw [cut_shift, cut_shift]
  let U := cut x (t - a)
  let V := cut y (t - b)
  have hu : D.Opt (-(t-a)) U := h.opt_cut _
  have hv : E.Opt (-(t-b)) V := k.opt_cut _
  have hvs := (small V).mpr hv.1
  have hs := (small _).mp (h.sup hu.1 hvs)
  rw [k.cut_eq]
  refine (le_sup_left (a := U) (b := V)).trans (Good.le_leader
    ⟨hs, (k.bound hs _).antisymm ?_⟩)
  linear_combination
    h.super hu.1 hvs + h.bound (h.inf hu.1 hvs) (-(t-a)) - hu.2 -
    hv.2 + inc hvs (h.sup hu.1 hvs) le_sup_right + (t-a) * len_val U V

lemma congr (k : E.AtPrice y) (a b : ℝ) (small : ∀ U, D.Small U ↔ E.Small U)
    (eqn : ∀ ⦃U⦄, D.Small U → D.deg U + a * len U = E.deg U + b * len U) :
    shift x a = shift y b := by
  apply le_antisymm
  · exact h.compare k a b small fun U V hU hV _ => by rw [eqn hU, eqn hV]
  · exact k.compare h b a (fun U => (small U).symm) fun U V hU hV _ => by
      rw [eqn ((small U).mpr hU), eqn ((small V).mpr hV)]

end AtPrice

lemma Good.atPrice (h : D.Good) (z : D.deg ⊥ = 0)
    {a b : ℝ} (ha : D.Opt a ⊥) (hb : D.Opt b ⊤) :
    D.AtPrice (assemble X fun t => D.leader (-t)) := by
  have low (t) (ht : t ≤ -b) : D.leader (-t) = ⊤ :=
    top_unique ((le_leader hb).trans (h.mono (le_neg.mpr ht)))
  have high (t) (ht : -a < t) : D.leader (-t) = ⊥ :=
    bot_unique (h.opt_mono (h.opt_leader _) ha (neg_lt.mp ht))
  have H : IsFil (fun t => D.leader (-t)) := by
    refine isFil_bounded _ (fun _ _ e => h.mono (neg_le_neg e)) (fun t => ?_) _ _ low high
    have e : Set.Iic t = insert t (Set.Iio t) := by
      ext; simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_Iio, le_iff_eq_or_lt]
    rw [e, continuousWithinAt_insert_self]
    exact (h.right _).comp tendsto_neg_nhdsLT
  refine ⟨h, ⟨-b,-a,?_⟩, congrFun (cut_assemble H), z⟩
  rw [anchor_le_iff, le_anchor_iff, cut_assemble H]
  exact ⟨low _ le_rfl, high⟩

end OAI.NumberTheory.ShaFiniteness.Delay
