module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.DBar

/-!
# Local ∂̄ solver. Čech–Dolbeault vanishing equivalence.

Using Čech vanishing on the cover itself after ∂̄ solvability.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
open scoped ContDiff ComplexConjugate Manifold
open Analytic.Wirtinger

namespace Line

variable [IsSurface S] {L M : Line S} {f g h s t e : S → ℂ} {x : S} {z : ℂ}
variable {a b : S → ℂ} {c : Tile S}

/-- A workspace containing a large closed disk with frame. -/
structure Desk (L : Line S) (c : Tile S) (e : S → ℂ) : Prop where
  mem {z : ℂ} (hz : ‖z‖ ≤ 6) : z ∈ c.source
  frame {z : ℂ} (hz : ‖z‖ ≤ 6) : L.Frame e (c z)

omit [IsSurface S] in
lemma Desk.zero (d : L.Desk c e) : 0 ∈ c.source := d.mem (by norm_num)

lemma exists_desk (L : Line S) (x : S) : ∃ c e, L.Desk c e ∧ c 0 = x := by
  obtain ⟨c,hc,hx,ht⟩ := Tile.exists_disk (L.near x) (show (0 : ℝ) < 7 by norm_num)
  have hm : ∀ {z : ℂ}, ‖z‖ ≤ 6 → z ∈ c.source := by
    rw [hc]
    exact fun hz => mem_ball_zero_iff.mpr (hz.trans_lt (by norm_num))
  exact ⟨c,_,⟨hm,fun hz => L.basis_frame (ht (c.map_source (hm hz)))⟩,hx⟩

lemma Desk.solve (d : L.Desk c e) (ha : ∀ x, L.Clean a x) :
    ∃ s, (∀ z : ℂ, ‖z‖ < 5 → L.Draw s a (c z)) ∧
      ∀ B : ℝ, (∀ z, ‖z‖ ≤ 6 → ‖(a / dyed c e) (c z)‖ ≤ B) →
      ∀ z : ℂ, ‖z‖ < 5 → ‖(s / e) (c z)‖ ≤ 24 * B := by
  obtain ⟨r,hr,ho⟩ := cutoff (S := ℂ) isClosed_closedBall isOpen_ball
    (closedBall_subset_ball (x := 0) (show (5:ℝ) < 6 by norm_num))
  let v := (a / dyed c e) ∘ c
  have off (z : ℂ) (hz : 6 ≤ ‖z‖) : r * v =ᶠ[𝓝 z] 0 := by
    filter_upwards [hr.off (show z ∉ ball 0 6 by simpa using hz)] with w hw
    simp [hw]
  have soft_rv (z : ℂ) : ContDiffAt ℝ ∞ (r * v) z := by
    rcases le_total 6 ‖z‖ with hz | hz
    · exact contDiffAt_const.congr_of_eventuallyEq (off _ hz)
    exact (contMDiffAt_iff_contDiffAt.mp (hr.soft _)).mul
      ((read_soft c (d.mem hz)).mp (ha _ c (c.map_source (d.mem hz)) e (d.frame hz)))
  obtain ⟨u,hu,hdu,hb⟩ := current_plane (by norm_num : (0:ℝ) < 6)
    soft_rv (fun z hz => (off z hz).eq_of_nhds)
  let s := (u ∘ c.symm) * e
  have read (z : ℂ) (hz : ‖z‖ ≤ 6) : (s / e) (c z) = u z := by
    rw [Pi.div_apply, show s = _ * e from rfl, Pi.mul_apply,
      mul_div_cancel_right₀ _ (d.frame hz).2, Function.comp_apply, c.left_inv (d.mem hz)]
  refine ⟨s, fun z hz => ?_, fun B h z hz => ?_⟩
  · have hz' : ‖z‖ < 6 := hz.trans (by norm_num)
    have ev : ∀ᶠ w in 𝓝 z, ‖w‖ < 6 := (isOpen_lt continuous_norm continuous_const).eventually_mem hz'
    have eq : (s / e) ∘ c =ᶠ[𝓝 z] u := ev.mono fun w hw => read w hw.le
    rw [(d.frame hz'.le).read_draw c (d.mem hz'.le)]
    filter_upwards [ev, eq.eventuallyEq_nhds, ho z (by simpa using hz.le)] with w hw he h
    refine ⟨(hu w).congr_of_eventuallyEq he, ?_⟩
    rw [dm_of_eq he, hdu w hw, Pi.mul_apply, h, Pi.one_apply, one_mul]
  · rw [read z (hz.le.trans (by norm_num)), show (24 : ℝ) = 4 * 6 from by norm_num]
    refine hb B (fun y => ?_) z
    rcases le_total 6 ‖y‖ with hy | hy
    · rw [(off y hy).eq_of_nhds, Pi.zero_apply, norm_zero]
      exact (norm_nonneg _).trans (h 0 (by norm_num))
    · rw [Pi.mul_apply, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hr.bound _)).trans (h _ hy)

lemma HOneVanishes.clear (he : L.HOneVanishes) : L.Clear := by
  intro a ha
  let u (s : S → ℂ) : Set S := {x | L.Draw s a x}
  have ho (s) : IsOpen (u s) := isOpen_iff_mem_nhds.mpr (fun _ hx => Draw.eventually hx)
  have hc (x) : ∃ s, x ∈ u s := by
    obtain ⟨c,e,d,rfl⟩ := exists_desk L x
    obtain ⟨s,hs,-⟩ := d.solve ha
    exact ⟨s,hs 0 (by norm_num)⟩
  obtain ⟨κ,p,v,hv,cv,hp,t,ht,eq⟩ := he _ u ho hc (fun i j => j - i)
    (fun _ _ _ hx => Draw.diff hx.2 hx.1) (fun i j k x _ => by simp)
  choose q hq using cv
  refine ⟨fun x => p (q x) x - t (q x) x, fun x => ?_⟩
  obtain ⟨i,hx⟩ : ∃ i, x ∈ v i := ⟨_,hq x⟩
  have hd : L.Draw (p i - t i) a x := by
    simpa using Draw.sub (hp i hx) (ht i x hx).draw
  refine hd.left ?_
  filter_upwards [(hv i).eventually_mem hx] with y hy
  exact sub_eq_sub_iff_sub_eq_sub.mpr (eq (q y) i ⟨hq y,hy⟩)

lemma Clear.split [CompactSpace S] (he : L.Clear)
    {ι : Type} {u : ι → Set S} (ho : ∀ i, IsOpen (u i)) (hc : ∀ x, ∃ i, x ∈ u i)
    (g : ι → ι → S → ℂ) (hg : ∀ i j, ∀ x ∈ u i ∩ u j, L.Regular (g i j) x)
    (h : ∀ i j k, ∀ x ∈ u i ∩ u j ∩ u k, g i j x + g j k x = g i k x) :
    ∃ t : ι → S → ℂ, (∀ i, ∀ x ∈ u i, L.Regular (t i) x) ∧
      ∀ i j, EqOn (g i j) (t j - t i) (u i ∩ u j) := by
  obtain ⟨d,ρ,hρ,sum⟩ := cuts ho hc
  let v (i : ι) := ∑ j : d, ρ j * g j i
  have hv (i) : ∀ x ∈ u i, L.Smooth (v i) x := by
    intro x hx
    refine smooth_sum (fun j _ => ?_)
    by_cases hj : x ∈ u j
    · exact (hg j i x ⟨hj,hx⟩).smooth.mul ((hρ j).soft x)
    · exact regular_zero.smooth.congr ((hρ j).off hj |>.mono fun _ hy => by simp [hy])
  have eq (i j) : EqOn (v i + g i j) (v j) (u i ∩ u j) := by
    intro x hx
    unfold v
    rw [← one_mul (g i j), ← sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← mul_add, Pi.mul_apply, Pi.add_apply, Pi.mul_apply]
    by_cases hk : x ∈ u k
    · rw [h k i j x ⟨⟨hk,hx.1⟩,hx.2⟩]
    · simp [((hρ k).off hk).eq_of_nhds]
  choose p hp using hc
  let a : S → ℂ := fun x => L.D (v (p x)) x
  have agree (i x) (hx : x ∈ u i) : L.D (v i) x = a x := by
    have hm : x ∈ u i ∩ u (p x) := ⟨hx,hp x⟩
    have hy := hg _ _ x hm
    unfold a
    rw [← D_congr ((eq i (p x)).eventuallyEq_of_mem
      (((ho _).inter (ho _)).mem_nhds hm)),
      (hv i _ hx).D_add hy.smooth, hy.D, add_zero]
  have hd (i x) (hx : x ∈ u i) : L.Draw (v i) a x :=
    ((ho i).eventually_mem hx).mono fun _ hy => ⟨hv i _ hy,agree i _ hy⟩
  obtain ⟨s,hs⟩ := he a (fun x => (hd _ _ (hp x)).clean)
  exact ⟨fun i => v i - s, fun _ _ hx => (hd _ _ hx).diff (hs _),
    fun i j x hx => by
      rw [sub_sub_sub_cancel_right, Pi.sub_apply, ← eq i j hx, Pi.add_apply, add_sub_cancel_left]⟩

lemma Clear.h1 [CompactSpace S] (he : L.Clear) : L.HOneVanishes :=
  fun ι u ho hc g hg h => ⟨ι,id,u,ho,hc,fun _ => Subset.rfl,he.split ho hc g hg h⟩

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
