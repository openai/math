module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.Barycenter

/-!
# Averaging and projecting

Tools for use in *Arithmetic estimates* §§D–E. Decreasing intersections and finite orbits,
including unions of permutation pools. Background: §D.1;
OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic, §C.1 (barycenters). Cf. also
OAI.NumberTheory.Transcendence.Schanuel.Recurrence.Core (joint projection by orbit trees),
and D.Grading for a related Cauchy argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds

open OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology SurfaceEnergy
open scoped Classical

variable {X : Type*} [MetricSpace X]

lemma eq_project {s : Set X} {x p : X} (hp : Projects s x p) :
    p = project s x := by
  have h : ∃ q, Projects s x q := ⟨p, hp⟩
  rw [project, dite_eq_left h]
  exact h.choose_spec.unique hp.mem (hp.dist_le h.choose_spec.mem)

section Decreasing

variable {I : Type*} [SemilatticeSup I] [Nonempty I]

/-- A nested-family estimate in terms of projection radii. -/
theorem cauchy_of_radii (p : I → X) (r : I → ℝ) (hb : BddAbove (Set.range r))
    (h : ∀ ⦃i j⦄, i ≤ j → r i + dist (p i) (p j) ^ 2 ≤ r j) :
    CauchySeq p := by
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_lt_of_lt_csSup (Set.range_nonempty r)
    (sub_lt_self _ (pow_pos hε 2))
  refine ⟨i, fun j hij => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  rw [dist_comm]
  linarith only [hi, h hij, le_csSup hb (Set.mem_range_self j)]

/-- If squared projection radii are bounded the intersection is nonempty;
the projections converge to projection on it. -/
theorem project_decreasing {s : I → Set X} (hs : Antitone s)
    (hc : ∀ i, IsComplete (s i)) {x : X} {p : I → X}
    (hp : ∀ i, Projects (s i) x (p i))
    (hb : BddAbove (Set.range fun i => dist x (p i) ^ 2)) :
    Projects (⋂ i, s i) x (project (⋂ i, s i) x) ∧
    Tendsto p atTop (𝓝 (project (⋂ i, s i) x)) := by
  have h : CauchySeq p := cauchy_of_radii _ _ hb fun i j hij =>
    (hp i).sq_le (hs hij (hp j).mem)
  have he (i) : ∀ᶠ j in atTop, p j ∈ s i :=
    (eventually_ge_atTop i).mono fun j hij => hs hij (hp j).mem
  obtain ⟨y, -, hy⟩ := hc (Classical.arbitrary I) _ h (le_principal_iff.mpr (he _))
  change Tendsto p atTop (𝓝 y) at hy
  have hpy : Projects (⋂ i, s i) x y := by
    refine ⟨Set.mem_iInter.mpr fun i => (hc i).isClosed.mem_of_tendsto hy (he i), ?_⟩
    exact fun z hz => le_of_tendsto'
      (((tendsto_const_nhds.dist hy).pow _).add ((hy.dist tendsto_const_nhds).pow _)) fun i =>
        (hp i).sq_le (Set.mem_iInter.mp hz i)
  rw [← eq_project hpy]
  exact ⟨hpy, hy⟩

theorem tendsto_project_iInter [Space X] {s : I → Set X} (hs : Antitone s)
    (hc : ∀ i, IsComplete (s i)) (hg : ∀ i, Geoconvex (s i))
    (hne : (⋂ i, s i).Nonempty) (x : X) :
    Tendsto (fun i => project (s i) x) atTop (𝓝 (project (⋂ i, s i) x)) := by
  obtain ⟨y, hy⟩ := hne
  rw [Set.mem_iInter] at hy
  have hp (i) := (hg i).projects (hc i) ⟨_, hy i⟩ x
  refine (project_decreasing hs hc hp ⟨dist x y ^ 2, ?_⟩).2
  rintro _ ⟨i, rfl⟩
  exact pow_le_pow_left₀ dist_nonneg ((hp i).dist_le (hy i)) _

end Decreasing

section Fixed

variable {G I : Type*}

-- cf. Recur.Core `Stable.closedFixed` and `Stable.geoFixed` (adapted).
theorem closed_fixed (T : G → X → X) (hT : ∀ g, Isometry (T g)) :
    IsClosed {x | ∀ g, T g x = x} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_eq (hT g).continuous continuous_id

variable [Space X]

theorem convex_fixed (T : G → X → X) (hT : ∀ g, Isometry (T g)) :
    Geoconvex {x | ∀ g, T g x = x} :=
  fun _ hx _ hy t g => Geoconvex.fixed (hT g).lipschitzWith (hx g) (hy g) t

variable [CompleteSpace X]

theorem av_fixed [Finite I] [Nonempty I] (v : I → X)
    (T : X → X) (hT : Isometry T)
    (hstable : ∃ e : Equiv.Perm I, ∀ i, T (v i) = v (e i)) :
    T (av v) = av v := by
  obtain ⟨e, he⟩ := hstable
  rw [isometry_av hT, show (fun i => T (v i)) = (fun i => v (e i)) from funext he, av_equiv]

/-- A finite orbit, enumerated as a stable list, projects to its barycenter.
Useful for enumerations with or without repetitions. -/
theorem av_projects [Finite I] [Nonempty I] {x : X} {v : I → X}
    (T : G → X → X) (hT : ∀ g, Isometry (T g))
    (horbit : ∀ i, ∃ g, v i = T g x)
    (hstable : ∀ g, ∃ e : Equiv.Perm I, ∀ i, T g (v i) = v (e i)) :
    Projects {y | ∀ g, T g y = y} x (av v) := by
  have hm (g) := av_fixed v _ (hT g) (hstable g)
  have hd (y : X) (hy : ∀ g, T g y = y) (i) : dist (v i) y = dist x y := by
    obtain ⟨g, hg⟩ := horbit i
    simpa only [hg, hy] using (hT g).dist_eq x y
  refine ⟨hm, fun y hy => ?_⟩
  let := Fintype.ofFinite I
  have h := av_variance v y
  simp [hd y hy, hd _ hm] at h
  linarith only [h]

/-- Group-action version. -/
theorem orbit_projects [Group G] [Finite G] (T : G → X → X)
    (hT : ∀ g, Isometry (T g))
    (hmul : ∀ g k x, T (g * k) x = T g (T k x))
    (x : X) :
    Projects {y | ∀ g, T g y = y} x (av fun g => T g x) :=
  av_projects T hT (fun _ => ⟨_, rfl⟩)
    fun g => ⟨Equiv.mulLeft g, fun k => (hmul g k x).symm⟩

end Fixed

section Remove

variable [Space X] [CompleteSpace X]
variable {L R : Type*} [Finite L] [Finite R] [Nonempty L]

/-- Padding with copies of one's own average. -/
lemma av_pad_sum (f : L → X) :
    av (Sum.elim f (fun _ : R => av f)) = av f := by
  let := Fintype.ofFinite L
  let := Fintype.ofFinite R
  symm
  apply eq_av
  intro y
  rw [Finset.expect_eq_sum_div_card]
  apply div_nonneg _ (by positivity)
  rw [Fintype.sum_sum_type]
  have h := (sq_nonneg _).trans (av_variance f y)
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ,
    le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), zero_mul] at h
  exact add_nonneg h (Finset.sum_nonneg fun r _ => by simp)

lemma dist_av_delete (f : L ⊕ R → X)
    (d : ℝ) (hd : ∀ r l, dist (f (.inr r)) (f (.inl l)) ≤ d) :
    dist (av f) (av fun l => f (.inl l)) ≤ Nat.card R * d / Nat.card (L ⊕ R) := by
  let := Fintype.ofFinite L
  let := Fintype.ofFinite R
  let f' : L → X := fun l => f (.inl l)
  rw [← av_pad_sum (R := R) f']
  apply (dist_av ..).trans
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Nat.card_eq_fintype_card (α := L ⊕ R)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, f', Sum.elim_inr, dist_self, Finset.sum_const_zero, zero_add]
  rw [show (Nat.card R : ℝ) * d = ∑ _ : R, d from by simp [Nat.card_eq_fintype_card]]
  apply Finset.sum_le_sum
  intro r _
  change dist (f (.inr r)) (av f') ≤ d
  rw [← av_const (K := L) (f (.inr r))]
  exact (dist_av ..).trans (Finset.expect_le Finset.univ_nonempty fun _ _ => hd ..)

end Remove

open scoped unitInterval in
lemma av_spike [Space X] [CompleteSpace X]
    {L : Type*} [Finite L] [Nonempty L] (l : L)
    {a b : X} (v : L → X) (hv : v l = b) (ha : ∀ k ≠ l, v k = a)
    (t : I) (ht : t.val = (Nat.card L : ℝ)⁻¹) :
    av v = chord a b t := by
  let := Fintype.ofFinite L
  have h (x : X) : dist (av v) x ≤ dist a x + t.val * (dist b x - dist a x) := by
    calc
      _ ≤ Finset.univ.expect (fun k => dist (v k) x) := by
        simpa only [av_const] using dist_av v (fun _ => x)
      _ = _ := by
        have he : (fun k => dist (v k) x) = fun k =>
            dist a x + if k = l then dist b x - dist a x else 0 := by
          funext k
          by_cases hk : k = l
          · rw [ite_eq_left hk, hk, hv]
            ring
          rw [ite_eq_right hk, ha k hk, add_zero]
        rw [he, Finset.expect_add_distrib, ht, Finset.expect_const Finset.univ_nonempty,
          Finset.expect_eq_sum_div_card]
        simp [Nat.card_eq_fintype_card, div_eq_inv_mul]
  apply eq_chord
  · simpa [dist_comm] using h a
  · have := h b
    rw [dist_self] at this
    linarith only [this]

end OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds
