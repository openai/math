module

import Mathlib.Analysis.Normed.Affine.AddTorsor

public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Comparison
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize

/-! # Kirszbraun extension with auxiliary constraints

Here is a simple proof from CAT(0) comparison. For one more point, first
allow its majorizing Euclidean position to vary. Feasible positions form a
closed set. For an active constraint we can move the position *towards*
that site by moving the added metric point along a geodesic; this follows
from CAT(0) comparison. At a position closest to a given target, therefore,
the squared distances to all active sites have nonnegative directional
derivative towards target. Thus if we are not at target we can move
a little towards target (with no change to the metric), contradiction.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set Filter Topology AffineMap

variable {F : Family} {A : Type} (C : Constraint F A)
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem dist_move (x y z : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (lineMap x y t) z ^ 2 =
      (1-t) * dist x z ^ 2 + t * dist y z ^ 2 - t * (1-t) * dist x y ^ 2 := by
  rw [dist_comm, dist_comm x z, dist_comm y z, dist_comm x y]
  simp only [dist_eq_norm]
  rw [show z - lineMap x y t = z - x - t • (y - x) by
        simp [lineMap_apply]; abel, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg ht, show z - y = z - x - (y - x) by abel]
  rw [norm_sub_sq_real (x := z - x)]
  ring

theorem min_flip (x y z : E)
    (h : ∀ t ∈ Icc (0:ℝ) 1, dist x z ≤ dist (lineMap x y t) z)
    {t : ℝ} (ht : 0 ≤ t) : dist x y ≤ dist (lineMap x z t) y := by
  have he : dist x y ^ 2 ≤ dist y z ^ 2 - dist x z ^ 2 := by
    have ha : Continuous (fun t : ℝ => (1-t) * dist x y ^ 2) := by fun_prop
    simpa using le_of_tendsto (ha.continuousWithinAt (x := 0) (s := Ioi 0)) (b := dist y z ^ 2 - dist x z ^ 2) (by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      apply le_of_mul_le_mul_left _ hs.1
      have := pow_le_pow_left₀ dist_nonneg (h s ⟨hs.1.le, hs.2⟩) 2
      rw [dist_move _ _ _ hs.1.le] at this
      linarith only [this])
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_move _ _ _ ht, dist_comm z y]
  linarith only [mul_le_mul_of_nonneg_left he ht, mul_nonneg (sq_nonneg t) (sq_nonneg (dist x z))]

section Insert

-- just a predicate on positions and metrics
def feasible (i : A → I) (d : Distance I) (p : I → E)
    (x : E) (e : Distance (Option I)) : Prop :=
  C.holds (some ∘ i) e ∧ e.pull some = d ∧
  ∀ a, e none (some a) ≤ dist x (p a)

variable {C} {i : A → I} {d : Distance I} {p : I → E}

theorem feasible.compact [FiniteDimensional ℝ E] (z : E) (R : ℝ) :
    IsCompact {P : E × Distance (Option I) | dist P.1 z ≤ R ∧ feasible C i d p P.1 P.2} := by
  let b : Distance (Option I)
    | none, none => 0
    | some a, none => R + dist z (p a)
    | none, some a => R + dist z (p a)
    | some a, some b => d a b
  let := FiniteDimensional.proper_real E
  apply ((isCompact_closedBall z R).prod
    (isCompact_Icc (a := 0) (b := b))).of_isClosed_subset
  · refine (isClosed_le (by fun_prop) continuous_const).and
      (((C.closed _).preimage continuous_snd).and
      ((isClosed_eq ((Distance.continuous_pull _).comp continuous_snd) continuous_const).and
        ?_))
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le (by fun_prop) (by fun_prop)
  · rintro ⟨x, e⟩ ⟨hx, he, hed, hr⟩
    change dist x z ≤ R at hx
    have hl : WireLaws e := F.laws (C.good he)
    refine ⟨hx, hl.nonneg, ?_⟩
    change e ≤ b
    have hub (a : I) : e none (some a) ≤ R + dist z (p a) :=
      (hr a).trans ((dist_triangle _ z _).trans (by gcongr))
    rintro (_|a) (_|c)
    · exact (hl.self _).le
    · exact hub _
    · rw [hl.comm]
      exact hub _
    · exact (Distance.of_pull_eq hed _ _).le

/-- We can move towards any active site. -/
theorem feasible.move (hd : ∀ a b, d a b ≤ dist (p a) (p b))
    {x : E} {e : Distance (Option I)} (h : feasible C i d p x e)
    {a : I} (ha : e none (some a) = dist x (p a))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ e', feasible C i d p (lineMap x (p a) t) e' := by
  obtain ⟨e', he', he, hb⟩ := C.insert h.1 none (some a) _ ht
  let g : Option I → Option (Option I) := Option.map some
  refine ⟨e'.pull g, C.pull _ _ he', ?_, ?_⟩
  · change (e'.pull some).pull some = d
    rw [he, h.2.1]
  · intro b
    have hc := F.cat (C.good he') ht hb (some (some b))
    simp only [Distance.of_pull_eq he] at hc
    rw [ha] at hc
    apply le_of_sq_le_sq (hc.trans _) dist_nonneg
    rw [dist_move _ _ _ ht.1]
    have hpos := (F.laws (C.good h.1)).nonneg
    have ht' := sub_nonneg.mpr ht.2
    have ht0 := ht.1
    gcongr
    · exact hpos _ _
    · exact h.2.2 b
    · exact hpos _ _
    · rw [Distance.of_pull_eq h.2.1]
      exact hd _ _

theorem insert [FiniteDimensional ℝ E] (hc : C.holds i d)
    (hd : ∀ a b, d a b ≤ dist (p a) (p b)) (z : E) :
    ∃ e, feasible C i d p z e := by
  let a₀ : I := Classical.ofNonempty
  let g : Option I → I := (·.getD a₀)
  have hf : feasible C i d p (p a₀) (d.pull g) := ⟨C.pull _ _ hc, rfl, hd _⟩
  obtain ⟨⟨x,e⟩, ⟨hx, h⟩, hmin⟩ := (feasible.compact z (dist (p a₀) z)).exists_isMinOn
    ⟨(p a₀, _), le_rfl, hf⟩ (continuous_fst.dist (continuous_const (y := z))).continuousOn
  change feasible C i d p x e at h
  have hm {y e'} (hy : feasible C i d p y e') : dist x z ≤ dist y z := by
    rcases le_total (dist y z) (dist (p a₀) z) with hy' | hy'
    · exact @hmin (y,e') ⟨hy',hy⟩
    · exact hx.trans hy'
  have hr : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a, e none (some a) ≤ dist (lineMap x z t) (p a) := by
    rw [eventually_all]
    intro a
    rcases (h.2.2 a).lt_or_eq with ha | ha
    · have ct : Continuous (fun t : ℝ => dist (lineMap x z t) (p a)) := by fun_prop
      exact ct.continuousWithinAt.eventually (le_mem_nhds (by simpa))
    · rw [ha]
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply min_flip x _ _ _ (le_of_lt ht)
      intro s hs
      obtain ⟨_, hf'⟩ := h.move hd ha hs
      exact hm hf'
  obtain ⟨t, hr, ht⟩ := (hr.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one))).exists
  have hle := hm ⟨h.1, h.2.1, hr⟩
  rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at hle
  have he : x = z := by
    by_contra hne
    linarith only [hle, mul_pos ht.1 (dist_pos.mpr hne)]
  rw [← he]
  exact ⟨_, h⟩

end Insert

variable [FiniteDimensional ℝ E]
open Function

theorem extend (p : J → E) {I : Type} [Fintype I] [Nonempty I]
    {i : A → I} {d : Distance I} (hc : C.holds i d)
    (f : I → J) (hf : Injective f)
    (hd : ∀ a b, d a b ≤ dist (p (f a)) (p (f b))) :
    ∃ e : Distance J, C.holds (f ∘ i) e ∧ e.pull f = d ∧
      ∀ a b, e a b ≤ dist (p a) (p b) := by
  by_cases hs : Surjective f
  · obtain ⟨g, hg⟩ := hs.hasRightInverse
    have hl := hg.leftInverse_of_injective hf
    refine ⟨d.pull g, C.pull _ _ ?_, ?_, ?_⟩
    · simpa only [← comp_assoc, hl.id, id_comp]
    · funext a b; simp [Distance.pull, hl a, hl b]
    · intro a b; simpa only [Distance.pull, hg a, hg b] using hd (g a) (g b)
  simp only [Surjective, not_forall, not_exists] at hs
  obtain ⟨y, hy⟩ := hs
  let g : Option I → J := Option.elim' y f
  have hg : Injective g := by
    rintro (_|a) (_|b) h
    · rfl
    · exact (hy _ h.symm).elim
    · exact (hy _ h).elim
    · exact congrArg some (hf h)
  obtain ⟨e, he, heq, hr⟩ := insert hc (p := p ∘ f) hd (p y)
  have hl := F.laws (C.good he)
  have hd' : ∀ a b, e a b ≤ dist (p (g a)) (p (g b)) := by
    rintro (_|a) (_|b)
    · rw [hl.self]; exact dist_nonneg
    · exact hr _
    · rw [hl.comm, dist_comm]; exact hr _
    · rw [Distance.of_pull_eq heq]; exact hd _ _
  obtain ⟨e', he', he'e, hr'⟩ := extend p he g hg hd'
  refine ⟨e', he', ?_, hr'⟩
  change (e'.pull g).pull some = _
  rw [he'e, heq]
termination_by Fintype.card J - Fintype.card I
decreasing_by
  have := Fintype.card_le_of_injective _ hg
  rw [Fintype.card_option] at this ⊢
  omega

public theorem MetricResults.assemblyStep : MetricResults where
  plane := by intro F _ _ _ _ hd hnt _ _ _ p; exact F.plane hd hnt p
  extend := by
    intro F A C I J _ _ _ _ d i h f hf p s hs hd
    simpa only [dist_smul₀, Real.norm_of_nonneg hs] using
      WireGeometry.extend C (fun j => s • p j) h f hf (fun a b => by
        simpa only [dist_smul₀, Real.norm_of_nonneg hs] using hd a b)

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
