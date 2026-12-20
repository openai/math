module

public import OAI.NumberTheory.ShaFiniteness.Ops.CutMatch
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox

/-!
# Two ways to produce flag limits

* All levels match and there's a common score distribution.
* The scores are uniformly capped and levels match outside the
  discontinuities of the limiting filtration.

Both allow uniform approximation on fixed grids.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Filter Topology Set MeasureTheory

namespace Levels

variable {X Y : Type*} [Flags X] [Flags Y]

lemma displ_round (g : Levels) (x : X) :
    displ (g.round x) x = (displ 0 x).map (fun t => t - g.snap t) := by
  obtain ⟨S, h, hy, hx⟩ := exists_maxFlat_pair (g.round x) x
  obtain ⟨μ, k⟩ := h.scores
  have ex : μ.map (fun ω => ω x) = displ 0 x := by simpa using k.map_eval hx
  have ey : μ.map (fun ω => ω x - ω (g.round x)) = displ (g.round x) x := by
    simpa using k.map_diff hy hx
  have hm : Measurable (fun t => t - g.snap t) := measurable_id.sub g.monotone_snap.measurable
  rw [← ey, ← ex, Measure.map_map hm
    (measurable_pi_apply _)]
  apply Measure.map_congr
  filter_upwards [g.round_score k hx hy] with ω he
  rw [he]
  rfl

lemma dist_round_congr (g : Levels) {x : X} {y : Y} (h : displ 0 x = displ 0 y) :
    dist (g.round x) x = dist (g.round y) y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [← displ_second (bt_tight _) (bt_tight _), displ_round, h]

lemma exists_avoiding (a b : ℝ) {S : Set ℝ} (h : S.Countable)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : Levels, g.lo ≤ a ∧ b ≤ g.hi ∧ g.mesh ≤ ε ∧ ∀ i, g i ∉ S := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / ε)
  let E := ⋃ i : ℕ, (fun y : ℝ => y - i * ε) '' S
  have hE : E.Countable := countable_iUnion (fun _ => h.image _)
  obtain ⟨x, hx, hx'⟩ :=
    (Measure.dense_of_ae (hE.ae_notMem volume)).exists_between
      (show b - n * ε < a by linarith [(div_lt_iff₀ he).mp hn])
  refine ⟨uniform n x ε he, (uniform_lo ..).trans_le hx'.2.le, ?_,
    mesh_le _ he.le (fun i => (uniform_jump ..).le), fun i hi => hx ?_⟩
  · rw [uniform_hi]; exact (sub_lt_iff_lt_add.mp hx'.1).le
  · exact mem_iUnion.mpr ⟨i.val, _, hi, add_sub_cancel_right ..⟩

lemma dist_round_unit {x : X} {g : Levels}
    (h : InCap g.lo g.hi x) (hr : rate X = 1) :
    dist (g.round x) x ≤ g.mesh := by
  simpa only [hr, Real.sqrt_one, one_mul] using g.dist_round h

end Levels

namespace CutMatch

variable {ι : Type*} {l : Filter ι} {X : ι → Type*} {Y : Type*}
  [∀ i, Flags (X i)] [Flags Y]
  (M : CutMatch l X Y) {x : ∀ i, X i} {y : Y}

lemma lim_of_common_law
    (h : ∀ t, M.Rel (fun i => cut (x i) t) (cut y t))
    (k : ∀ i, displ 0 (x i) = displ 0 y) :
    M.Lim x y := by
  intro ε he
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (Levels.tendsto_round_approx y) ε he).exists
  exact ⟨_,_, M.step_round (Levels.approx n) (fun _ => h _),
    fun i => (Levels.dist_round_congr _ (k i)).trans_lt hn, hn⟩

lemma lim_of_cap {a b : ℝ}
    (r : ∀ i, rate (X i) = 1) (s : rate Y = 1)
    (p : ∀ i, InCap a b (x i)) (q : InCap a b y)
    (h : ∀ t, ContinuousAt (cut y) t → M.Rel (fun i => cut (x i) t) (cut y t)) :
    M.Lim x y := by
  intro ε he
  obtain ⟨g,l,u,m,c⟩ := Levels.exists_avoiding a b (countable_cut y) (half_pos he)
  have lt := m.trans_lt (half_lt_self he)
  exact ⟨_,_, M.step_round g (fun j => h _ (not_not.mp (c _))),
    fun i => (Levels.dist_round_unit ((p i).mono l u) (r i)).trans_lt lt,
    (Levels.dist_round_unit (q.mono l u) s).trans_lt lt⟩

end CutMatch
end OAI.NumberTheory.ShaFiniteness
