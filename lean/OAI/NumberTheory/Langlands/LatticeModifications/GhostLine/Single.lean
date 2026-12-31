module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostLine.Wing
public import OAI.NumberTheory.Langlands.Plaques.Stone
public import OAI.NumberTheory.Langlands.Plaques.PlaqueWeight
public import OAI.NumberTheory.Langlands.Plaques.WeightFD

/-!
# The single-occurrence setting for bare charge

The bare marked orbit: occurrences at the identity, and their transports, with no other
occurrences. For chamber finite readings after any level shrinking, the center coin always
works, and gives **exactly** the original event upon flooding back to issue level.

We also check the scope of continuous weights for this supplement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.GhostLine

open Topology.Langlands

open MeasureTheory Function Set Filter TopologicalSpace MulOpposite _root_.Topology
open scoped Pointwise
open Wall Plaques

/-- For bare markings, bounded label sets = compactly contained sets in the change group.
Thus on the orbit all smooth compact opens are small plaques (only those). -/
def singleScope (R : Roster) : Scope R.JAll R.JAll where
  ok s := ∃ t, IsCompact t ∧ s ⊆ t
  empty := ⟨∅, isCompact_empty, Subset.rfl⟩
  union := by
    rintro s t ⟨_, cs, hs⟩ ⟨_, ct, ht⟩
    exact ⟨_, cs.union ct, union_subset_union hs ht⟩
  mono := by
    rintro s t h ⟨_, ct, ht⟩
    exact ⟨_, ct, h.trans ht⟩
  pull := by
    rintro s ⟨t, ct, ht⟩ g
    refine ⟨_, ct.image (continuous_id'.mul (continuous_const (y:=g⁻¹))), ?_⟩
    exact fun x hx => ⟨x*g, ht hx, mul_inv_cancel_right _ _⟩

def Single (R : Roster) := Wing R (singleScope R)

theorem single (R : Roster) [R.Valid] : Nonempty (Single R) :=
  wing R _

variable {R : Roster}

namespace Single
variable (w : Single R)

lemma portrait_ok : w.A.Portrait := w.portrait fun _ _ _ e => mul_eq_left.mp e

def cent (U : Subgroup R.JAll) : Set w.A.D := w.put '' (U : Set R.JAll)

lemma shift (x g : R.JAll) : op g • w.put x = w.put (x*g) :=
  (w.act g x).symm

variable {U V : Subgroup R.JAll}

/-- Exactly one occurrence modulo U on the orbit and none off it. -/
lemma visit (d : w.A.D) (g : R.JAll) :
    op g • d ∈ w.cent U ↔ ∃ x, w.put x = d ∧ x*g ∈ U := by
  constructor
  · rintro ⟨y, hy, e⟩
    exact ⟨y*g⁻¹, by rw [← w.shift, e]; simp, by simpa⟩
  · rintro ⟨x, rfl, h⟩
    exact ⟨_, h, (w.shift ..).symm⟩

lemma coin (h : IsCO U) (O : Set R.JAll) :
    w.A.plaques.Coin U O (w.cent U) where
  small := by
    refine w.small ?_ ⟨_, h.isCompact, Subset.rfl⟩
    filter_upwards [h.mem_nhds] with g hg
    exact Set.ext (fun x => U.mul_mem_cancel_right hg)
  fixed g hg := by
    ext d
    simp only [mem_preimage, w.visit, U.mul_mem_cancel_right hg]
    exact exists_congr fun _ => and_comm
  indep g hg := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ hy
    obtain ⟨y, e, hy⟩ := (w.visit _ _).mp hy
    cases w.inj e
    exact hg.2 ((U.mul_mem_cancel_left hx).mp hy)

lemma flood_cent (le : V ≤ U) : flood U (w.cent V) = w.cent U := by
  ext
  simp only [mem_flood, w.visit]
  constructor
  · rintro ⟨g, hg, x, rfl, h⟩
    exact ⟨_, (U.mul_mem_cancel_right hg).mp (le h), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, U.inv_mem hx, x, rfl, by simp⟩

lemma stone (h : IsCO U) :
    w.A.plaques.extend (w.cent U) = w.A.plaques.diagram '' w.cent U := by
  have c : Continuous (w.A.plaques.diagram ∘ w.put) := by
    refine (continuous_op.smul
      (continuous_const (y := w.A.plaques.diagram (w.put 1)))).congr ?_
    intro x
    change op x • w.A.plaques.diagram (w.put 1) = w.A.plaques.diagram (w.put x)
    rw [← w.A.plaques.diagram_smul, w.shift, one_mul]
  rw [Plaques.extend, cent, ← image_comp]
  exact (h.isCompact.image c).isClosed.closure_eq

end Single

namespace Wing
variable {D : Type} [MulAction R.JAllᵐᵒᵖ D] {b : Scope R.JAll D}
  (w : Wing R b) (f : BFun D)

/-- Weight, asleep on the ghosts. -/
def awake : BFun w.A.D :=
  mkFun (Function.extend w.put f 0) ‖f‖ (fun d => by
    by_cases h : d ∈ range w.put
    · obtain ⟨x, rfl⟩ := h
      rw [w.inj.extend_apply]
      exact norm_apply_le f x
    · rw [extend_apply' _ _ _ h]; simp)

lemma awake_put (x) : w.awake f (w.put x) = f x :=
  w.inj.extend_apply f 0 x

lemma awake_zero {d} (h : d ∉ range w.put) : w.awake f d = 0 :=
  extend_apply' (f := w.put) f 0 d h

/-- Includes the C₀ case on the regular orbit (continuous vanishing at infinity
implies uniform continuity under small translations), no topology needed here. -/
theorem awake_closure [R.Valid] (van : ∀ r : ℝ, 0 < r → b.ok {x | r ≤ ‖f x‖})
    (unif : ∀ r : ℝ, 0 < r → ∀ᶠ g : R.JAll in 𝓝 1, ∀ x, dist (f x) (f (op g • x)) ≤ r) :
    w.awake f ∈ w.A.plaques.simple.topologicalClosure := by
  classical
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let r := ε / 4
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨K, hK, m⟩ := exists_isCO_le (unif r hr)
  let O := MulAction.orbit (↥K.op) (α := D)
  have ne x : (O x).Nonempty := ⟨x, 1, one_smul _ _⟩
  let get (s : Set D) (h : s.Nonempty) := h.choose
  let rep x := get (O x) (ne x)
  have close x : dist (f x) (f (rep x)) ≤ r := by
    obtain ⟨g, e⟩ := (ne x).choose_spec
    change g • x = rep x at e
    rw [← e]
    exact m (show g.val.unop ∈ K from g.property) x
  obtain ⟨T, -, ft, cover⟩ := (isCompact_closedBall (0 : ℂ) ‖f‖).finite_cover_balls hr
  let := ft.fintype
  have ex x : ∃ c : T, dist (f x) c.val ≤ r := by
    obtain ⟨c, hc, h⟩ := mem_iUnion₂.mp (cover (show f x ∈ Metric.closedBall 0 ‖f‖ by
      simpa using norm_apply_le f x))
    exact ⟨⟨c, hc⟩, (Metric.mem_ball.mp h).le⟩
  choose color near using ex
  let patch c := {x | color (rep x) = c ∧ 2*r ≤ ‖f (rep x)‖}
  have small c : w.put '' patch c ∈ w.A.plaques.small := by
    refine w.small ?_ (b.mono ?_ (van r hr))
    · filter_upwards [hK.mem_nhds] with g hg
      ext x
      have : rep (op g • x) = rep x := by
        unfold rep; congr 1
        exact MulAction.orbit_smul (⟨op g, hg⟩ : K.op) x
      simp [patch, this]
    · rintro x ⟨_, h⟩
      show r ≤ ‖f x‖
      have k := dist_triangle 0 (f x) (f (rep x))
      rw [dist_zero_left, dist_zero_left] at k
      linarith [close x]
  refine ⟨∑ c : T, c.val • ind (w.put '' patch c),
    Submodule.sum_mem _ (fun c _ => Submodule.smul_mem _ _
      (w.A.plaques.ind_mem_simple (small c))), ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Plaques.norm_le (show 0 ≤ 3*r by positivity) ?_)
    (by unfold r; linarith)
  intro d
  simp only [BFun.sub_apply, BFun.sum_apply, BFun.smul_apply, ind_apply, smul_eq_mul]
  by_cases h : d ∈ range w.put
  · obtain ⟨x, rfl⟩ := h
    rw [awake_put, Finset.sum_eq_single (color (rep x))]
    · rw [← dist_eq_norm]
      refine (dist_triangle _ (f (rep x)) _).trans ?_
      simp only [indicator, w.inj.mem_set_image, patch, mem_ofPred, true_and]
      split
      · rw [mul_one]; linarith [close x, near (rep x)]
      · rw [mul_zero, dist_zero_right]; linarith [close x]
    · intro c _ n
      simp [indicator, w.inj.mem_set_image, patch, n.symm]
    · simp
  · have k c : d ∉ w.put '' patch c := fun h' => h (image_subset_range _ _ h')
    simpa [awake_zero w f h, k] using (show (0 : ℝ) ≤ 3*r by positivity)

theorem awake_weights [R.Valid] (van : ∀ r : ℝ, 0 < r → b.ok {x | r ≤ ‖f x‖})
    (smooth : ∀ᶠ g : R.JAll in 𝓝 1, ∀ x, f (op g • x) = f x) :
    w.awake f ∈ w.A.plaques.weights := by
  refine ⟨w.awake_closure f van (fun r hr =>
    smooth.mono fun g eq x => by simpa [eq] using hr.le), ?_⟩
  filter_upwards [smooth] with g eq
  refine bfun_ext fun d => ?_
  rw [act_apply]
  by_cases h : d ∈ range w.put
  · obtain ⟨x, rfl⟩ := h
    rw [← w.act, awake_put, awake_put, eq]
  · rw [awake_zero w f h, awake_zero]
    rintro ⟨x, e⟩
    exact h ⟨_, by rw [w.act g⁻¹ x, e]; simp⟩

theorem awake_cocompact [R.Valid] [TopologicalSpace D] [ContinuousSMul R.JAllᵐᵒᵖ D]
    (ok : ∀ K, IsCompact K → b.ok K)
    (c : Continuous f) (h : Tendsto f (cocompact D) (𝓝 0)) :
    w.awake f ∈ w.A.plaques.simple.topologicalClosure := by
  apply awake_closure
  · intro r hr
    obtain ⟨K, hK, sub⟩ := mem_cocompact.mp (h (Metric.ball_mem_nhds _ hr))
    refine b.mono (fun x hx => ?_) (ok K hK)
    by_contra hn
    exact (show ‖f x‖ < _ by simpa using Metric.mem_ball.mp (sub hn)).not_ge hx
  · intro r hr
    obtain ⟨K, hK, sub⟩ := mem_cocompact.mp (h (Metric.ball_mem_nhds _ (half_pos hr)))
    have u : ∀ᶠ g : R.JAll in 𝓝 1, ∀ x ∈ K, dist (f x) (f (op g • x)) < r := by
      refine hK.eventually_forall_of_forall_eventually (fun x _ => ?_)
      exact (isOpen_lt ((c.comp continuous_snd).dist (c.comp
        ((continuous_op.comp continuous_fst).smul continuous_snd))) continuous_const).mem_nhds
          (by simpa)
    have t := continuous_inv.tendsto (1 : R.JAll); rw [inv_one] at t
    filter_upwards [u, t.eventually u] with g a d x
    by_cases hx : x ∈ K
    · exact (a x hx).le
    by_cases hy : op g • x ∈ K
    · rw [dist_comm]; simpa using (d _ hy).le
    exact (dist_triangle _ 0 _).trans (by
      rw [dist_comm 0]; exact (add_lt_add (Metric.mem_ball.mp (sub hx))
        (Metric.mem_ball.mp (sub hy))).le.trans_eq (add_halves r))

end Wing

end OAI.NumberTheory.Langlands.LatticeModifications.GhostLine
