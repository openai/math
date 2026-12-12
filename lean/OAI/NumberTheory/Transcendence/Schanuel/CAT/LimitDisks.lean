module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.LimitCenters
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Disk property and exact lifting of disks
-/

@[expose] public section
noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Set Metric Real Filter
open scoped Topology unitInterval

namespace UL

variable {ι : Type*} {U : Ultrafilter ι}
    {X : ι → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}

open InnerProductSpace

variable [Free U] [∀ i, Space (X i)] [∀ i, WSpace (X i)]

/-- Passing W-holomorphy to the limit via continuous convergence. -/
theorem LimC.wHolo {s : Set ℂ} {u : ∀ i, ℂ → X i} {a : ℂ → UL U o}
    (h : LimC (fun i => s.domRestrict (u i)) (s.domRestrict a))
    (hu : ∀ i, WHolo (u i) s) :
    WHolo a s where
  continuousOn := continuousOn_iff_continuous_domRestrict.mpr h.continuous
  center φ hφ hs b hb := by
    let g : Circle → s := fun z => ⟨φ z, hs (sphere_subset_closedBall z.property)⟩
    have hg : Continuous g :=
      (hφ.1.comp_continuous continuous_subtype_val (fun z : Circle =>
        sphere_subset_closedBall z.property)).subtype_mk _
    let v (i) : C(Circle, X i) := ⟨_,
      (continuousOn_iff_continuous_domRestrict.mp (hu i).continuousOn).comp hg⟩
    have hv : LimC (fun i => v i) b := by
      rw [show ⇑b = s.domRestrict a ∘ g from funext hb]
      exact h.comp hg
    exact (hv.wCenter.congr (Eventually.of_forall fun i =>
      (hu i).center φ hφ hs (v i) (fun _ => rfl))).unique
      (h.point ⟨_, hs (mem_closedBall_self zero_le_one)⟩)

variable [∀ i, DiskSpace (X i)]

local notation "D" => closedBall (0 : ℂ) 1
local notation "B" => ball (0 : ℂ) 1

variable {u : ∀ i, C(Circle, X i)} {a : C(Circle, UL U o)}

private lemma boundary (h : LimC (fun i => u i) a)
    (r : ι → D) (t : Circle) (hr : Tendsto (fun i => (r i : ℂ)) U (𝓝 t)) :
    Lim (fun i => fill (u i) (r i)) (a t) := by
  let g := fun z => dist (a t) (fill a z)
  have hg : ContinuousOn g (sphere 0 1) :=
    fun _ hz => tendsto_const_nhds.dist ((continuousOn_fill a).mono sphere_subset_closedBall _ hz)
  apply (h.point t).congr_dist
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨p, hp, hp'⟩ := poisson.exists_analytic zero_lt_one hg hε
  have hdom : ∀ᶠ i in (U : Filter ι), ∀ z : Circle,
      dist (u i t) (fill (u i) z) ≤ (p z).re :=
    compact_test fun s z hz => by
      simp_rw [fill_circle]
      have hpz : Tendsto (fun i => (p (s i)).re) U (𝓝 (p z).re) :=
        Complex.continuous_re.continuousAt.tendsto.comp <|
          (hp _ (sphere_subset_closedBall z.property)).continuousAt.tendsto.comp
            ((continuous_subtype_val.tendsto z).comp hz)
      exact (((h.point t).dist (h hz)).eventually_lt hpz
        (by simpa [g] using (hp' z z.property).1)).mono fun _ => le_of_lt

  have hpr : Tendsto (fun i => (p (r i)).re) U (𝓝 (p t).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp <|
      (hp _ (sphere_subset_closedBall t.property)).continuousAt.tendsto.comp hr
  have hpt : (p t).re < ε := by simpa [g] using (hp' t t.property).2
  filter_upwards [hdom, hpr.eventually_lt_const hpt] with i hi hl
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg]
  exact (((WHolo.const (u i t) D).psh_dist (wholo_fill (u i))).le_analytic zero_lt_one hp
    (fun z hz => hi ⟨z, hz⟩) _ (r i).property).trans_lt hl

theorem LimC.fill (h : LimC (fun i => u i) a) :
    LimC (fun i => (D).domRestrict (fill (u i))) ((D).domRestrict (fill a)) := by
  classical
  rintro r ⟨t, ht⟩ hr
  have hr' := (continuous_subtype_val.tendsto _).comp hr
  change Lim (fun i => CAT.fill (u i) (r i)) (CAT.fill a t)
  rcases disk_cases ht with htb|⟨w, rfl⟩
  · let s : ι → B := fun i =>
      if h : (r i : ℂ) ∈ B then ⟨r i, h⟩ else ⟨t, htb⟩
    have hrs : ∀ᶠ i in (U : Filter ι), (r i : ℂ) = s i := by
      filter_upwards [hr'.eventually (isOpen_ball.mem_nhds htb)] with i hi
      rw [show s i = ⟨_, hi⟩ from dite_eq_left hi]
      rfl
    have hs : Tendsto s U (𝓝 ⟨t, htb⟩) := tendsto_subtype_rng.mpr (hr'.congr' hrs)
    have hv : LimC (fun i => ((u i).comp (discMove.circle _ (s i).property)))
        (a.comp (discMove.circle t htb)) :=
      fun _ _ hw => h
        (((discMove.continuous_circle.tendsto _).comp hs).eval hw)
    rw [fill_eq htb]
    exact hv.wCenter.congr <| hrs.mono fun i hi => by
      rw [hi, fill_eq (s i).property]
  · rw [fill_circle]
    exact boundary h r w hr'

instance : DiskSpace (UL U o) :=
  DiskSpace.iff.mpr fun a => by
    obtain ⟨u, hu⟩ := exists_limC a
    exact hu.fill.wHolo fun i => wholo_fill (u i)

theorem exists_limC_wHolo {f : ℂ → UL U o} (hf : WHolo f D) :
    ∃ x : ∀ i, ℂ → X i,
      LimC (fun i => (D).domRestrict (x i)) ((D).domRestrict f) ∧ ∀ i, WHolo (x i) D := by
  let a : C(Circle, UL U o) := ⟨_, hf.continuousOn.comp_continuous continuous_subtype_val
    (fun z : Circle => sphere_subset_closedBall z.property)⟩
  obtain ⟨u, hu⟩ := exists_limC a
  refine ⟨fun i => fill (u i), ?_, fun i => wholo_fill _⟩
  rw [show (D).domRestrict f = (D).domRestrict (fill a) from
    funext fun z => hf.eq_fill a (fun _ => rfl) z.property]
  exact hu.fill

end UL
end OAI.NumberTheory.Transcendence.Schanuel.CAT
