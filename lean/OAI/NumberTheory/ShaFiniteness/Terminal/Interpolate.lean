module

public import OAI.NumberTheory.ShaFiniteness.Terminal.Winnable
public import OAI.NumberTheory.ShaFiniteness.Terminal.Renew
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox

/-!
# Interpolation of witnesses

* Bad-leaf fallback: one can use the projected background itself
  (up to discretization) provided symmetry under all moves and
  orthogonality to the signal.
* Interpolation, via concavity of the merit using convexity of cost.
* These pass to a family of asymptotic isometries, using small
  geodesic defect.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Terminal
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u

variable [FlagTheory.{u}]
variable {n k : ℕ} {L M : Type u} [RankLat L] [RankLat M] {m : Meter (F L)}
variable {moves : Moves n k} {d : ℝ} {S H : F L}

open Filter Topology

namespace Projection
variable {p : Projection m moves M d}

/-- Witness for the bad (or any) leaf. -/
lemma fallback (p : Projection m moves M d) (hd : 0 < d)
    (h : Invariant m moves H) (hS : pair H S = 0) {v : ℝ} (hv : v < 0) :
    p.Won S H v := by
  have win : v * d < n * pair (p.showFlag H) (p.showFlag S) := by
    refine lt_of_lt_of_le (mul_neg_of_neg_of_pos hv hd)
      (mul_nonneg (Nat.cast_nonneg _) ?_)
    have e := p.grade.le_pair_push (Y := F M) H S
    rw [hS, mul_zero] at e
    exact e
  have ht := Levels.tendsto_round_approx (p.showFlag H)
  obtain ⟨i,hi,hi'⟩ := (((ht.pair tendsto_const_nhds).const_mul (n : ℝ)).eventually_const_lt win
    |>.and (Metric.tendsto_nhds.mp ht (√d) (Real.sqrt_pos.mpr hd))).exists
  let x := (Levels.approx i).round (p.showFlag H)
  have supp : (Levels.approx i).Supports x := Levels.supports_round ..

  have me : SimpleOn p.dom x := by
    refine ⟨supp.simple, supp.cases_cut (X := F M) (P := (· ∈ p.dom)) p.top_mem p.bot_mem ?_⟩
    intro j
    unfold x
    rw [Levels.cut_round, p.grade.toPush.cut_push]
    exact p.mem _
  have costs (step b) : (p.link step b).cost x x = 0 := by
    apply Link.Match.cost
    refine supp.cases_cut (X := F M) (P := fun a => (p.link step b).Free a a)
      (p.link step b).free_top (p.link step b).free_bot ?_
    intro j
    unfold x
    rw [Levels.cut_round]
    exact p.matched step b (h step b) _
  refine ⟨x, fun _ => x, me, fun _ => me, hi'.le, ?_⟩
  simp only [merit, costs, Finset.sum_const_zero, mul_zero, sub_zero]
  exact hi.le

variable {r v : ℝ} {a : F M}

lemma Carries.change (h : p.Carries S a r v)
    {a' : F M} {r' v' : ℝ} (ha : r + dist a a' ≤ r') (hv : v' ≤ v) :
    p.Carries S a' r' v' := by
  obtain ⟨x,y,hx,hy,gap,credit⟩ := h
  exact ⟨x,y,hx,hy,(dist_triangle ..).trans ((add_le_add gap le_rfl).trans ha), hv.trans credit⟩


lemma Carries.interpolate {a' : F M} {v' : ℝ}
    (h : p.Carries S a r v) (h' : p.Carries S a' r v') (t : I) :
    p.Carries S (chord a a' t) r ((1 - (t : ℝ)) * v + t * v') := by
  obtain ⟨x,y,hx,hy,gap,credit⟩ := h
  obtain ⟨x',y',hx',hy',gap',credit'⟩ := h'
  have hl := sub_nonneg.mpr t.prop.2
  have hr := t.prop.1
  refine ⟨_, _, hx.chord hx' p.lattice t, fun step => (hy step).chord (hy' step) p.lattice t, ?_, ?_⟩
  · apply (dist_chord_le ..).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left gap hl)
      (mul_le_mul_of_nonneg_left gap' hr)).trans
    exact le_of_eq (by ring)
  · apply (add_le_add (mul_le_mul_of_nonneg_left credit hl)
      (mul_le_mul_of_nonneg_left credit' hr)).trans
    have cost := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun step _ =>
        Finset.sum_le_sum (s := Finset.univ) fun b _ =>
        (p.link step b).cost_chord hx (hy step) hx' (hy' step) t) width_pos.le
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at cost
    have sig := mul_le_mul_of_nonneg_left (pair_chord x x' (p.showFlag S) t) (Nat.cast_nonneg n)
    unfold merit
    linarith only [sig,cost]

end Projection


namespace Family
variable (f : Family m moves)

lemma pair_limit (x y) :
    Tendsto (fun q => pair ((f.proj q).showFlag x) ((f.proj q).showFlag y))
      cofinite (𝓝 (f.d * pair x y)) := by
  simp_rw [pair, ← mul_div_assoc, mul_sub, mul_add]
  have e (q z) : size ((f.proj q).showFlag z) ^ 2 = f.d * size z ^ 2 :=
    (f.proj q).grade.size_push_sq z
  simp_rw [e]
  exact ((f.limit x y).const_sub _).div_const _

lemma chord_limit (x y : F L) (t : I) :
    Tendsto (fun q => dist (chord ((f.proj q).showFlag x) ((f.proj q).showFlag y) t)
      ((f.proj q).showFlag (chord x y t))) cofinite (𝓝 0) := by
  have hi := (((f.limit x y).const_sub (f.d * dist x y ^ 2)).const_mul
    ((1 - (t : ℝ)) * t)).sqrt
  rw [sub_self, mul_zero, Real.sqrt_zero] at hi
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) hi
  rw [dist_comm]
  exact Real.le_sqrt_of_sq_le (chord_defect (f.proj q).grade.toPush.dist_push_sq_le x y t)

/-- Winning with infinitesimal radius slack in the family. -/
def Won (S H : F L) (v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q in cofinite, (f.proj q).Carries S ((f.proj q).showFlag H)
    (√f.d + ε) (v * f.d)

variable {f} {v : ℝ}


lemma won_of_eventually (h : ∀ᶠ q in cofinite, (f.proj q).Won S H v) :
    f.Won S H v := by
  intro ε hε
  filter_upwards [h] with q hq
  exact Projection.Carries.change hq (by simpa using hε.le) le_rfl

lemma Won.interpolate {H' : F L} {v' : ℝ} (h : f.Won S H v) (h' : f.Won S H' v') (t : I) :
    f.Won S (chord H H' t) ((1 - (t : ℝ)) * v + t * v') := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε),
    (f.chord_limit H H' t).eventually_lt_const (half_pos hε)] with q a b c
  exact (a.interpolate b t).change (by linarith) (le_of_eq (by ring))

end Family
end Terminal
end OAI.NumberTheory.ShaFiniteness
