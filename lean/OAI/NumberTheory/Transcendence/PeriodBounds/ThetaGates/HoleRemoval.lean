module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomains
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PlaneCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.DirichletProblem
import Mathlib.Topology.Homotopy.Lifting

/-!
# Removing islands

Connectivity helper and completion of the bay package.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open Set Metric Filter MeasureTheory

/-- If two opens have connected union and connected overlap,
each is connected (connectivity in empty-OK sense). -/
public lemma isPreconnected_of_union_inter {X : Type*} [TopologicalSpace X]
    {s t : Set X} (hs : IsOpen s) (ht : IsOpen t)
    (hu : IsPreconnected (s ∪ t)) (hi : IsPreconnected (s ∩ t)) :
    IsPreconnected s := by
  -- Partition s into opens; overlap is all on one side; attach t there.
  intro u v ou ov sub nu nv
  by_contra no
  have meet (p q : Set X) (op : IsOpen p) (oq : IsOpen q)
      (sub : s ⊆ p ∪ q) (np : (s ∩ p).Nonempty) (nq : (s ∩ q).Nonempty)
      (n : ¬ (s ∩ (p ∩ q)).Nonempty) : (s ∩ t ∩ p).Nonempty := by
    have cover : s ∪ t ⊆ s ∩ p ∪ (q ∪ t) := by
      rintro x (a|a)
      · exact (sub a).elim (fun b => .inl ⟨a, b⟩) (fun b => .inr (.inl b))
      · exact .inr (.inr a)
    obtain ⟨x, -, ⟨xs, xp⟩, r⟩ := hu _ _ (hs.inter op) (oq.union ht) cover
      (np.mono fun _ hx => ⟨.inl hx.1, hx⟩)
      (nq.mono fun _ hx => ⟨.inl hx.1, .inl hx.2⟩)
    exact ⟨x, ⟨xs, r.resolve_left (fun xq => n ⟨x, xs, xp, xq⟩)⟩, xp⟩
  obtain ⟨x, ⟨xs, -⟩, both⟩ := hi u v ou ov (inter_subset_left.trans sub)
    (meet _ _ ou ov sub nu nv no)
    (meet _ _ ov ou (by rwa [union_comm]) nv nu (by rwa [inter_comm v]))
  exact no ⟨x, xs, both⟩

variable {Ω : Set ℂ} {r : ℝ}

-- Overlap = annulus. Short translated adaptation of SurfaceEnergy.MeromorphicJets.Hoop's conn_hoop,
-- here to avoid dependencies.
lemma remove_disk (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hr : 0 ≤ r)
    {z : ℂ} (sub : closedBall z r ⊆ Ω) :
    IsPreconnected (Ω \ closedBall z r) := by
  obtain ⟨δ, d, inside⟩ := (isCompact_closedBall ..).exists_thickening_subset_open ho sub
  rw [thickening_closedBall d hr] at inside
  let R := δ + r
  have expand : closedBall z r ⊆ ball z R := closedBall_subset_ball (lt_add_of_pos_left r d)
  apply isPreconnected_of_union_inter (ho.sdiff isClosed_closedBall)
    (t := ball z R) isOpen_ball
  · rwa [show (Ω \ closedBall z r) ∪ ball z R = Ω by
      change ball z R ⊆ Ω at inside; grind]
  let f (p : ℝ × ℝ) := (p.1:ℂ) * Complex.exp (p.2 * Complex.I) + z
  have eq : Ω \ closedBall z r ∩ ball z R = f '' (Ioo r R ×ˢ univ) := by
    ext w
    constructor
    · rintro ⟨⟨-, hw⟩, b⟩
      refine ⟨(‖w-z‖, (w-z).arg), ⟨?_, trivial⟩, ?_⟩
      · change ‖w-z‖ ∈ _
        rw [← dist_eq_norm]
        exact ⟨lt_of_not_ge hw, b⟩
      · simp [f, Complex.norm_mul_exp_arg_mul_I]
    · rintro ⟨⟨a, t⟩, ⟨⟨ha, hR⟩, -⟩, rfl⟩
      have e : dist (f (a, t)) z = a := by
        simp [dist_eq_norm, f, abs_of_pos (hr.trans_lt ha)]
      exact ⟨⟨inside (e.trans_lt hR), not_le_of_gt (ha.trans_eq e.symm)⟩, e.trans_lt hR⟩
  rw [eq]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by unfold f; fun_prop)

lemma isles (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    {P} (hp : Set.Finite P) (hr : 0 < r)
    (sub : ∀ p ∈ P, closedBall p r ⊆ Ω)
    (sep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2*r < dist p q) :
    IsPreconnected (holes Ω P r) := by
  induction P, hp using Set.Finite.induction_on with
  | empty => simpa [holes] using hc
  | @insert p P np hp ih =>
    have e : holes Ω (insert p P) r = holes Ω P r \ closedBall p r := by
      ext
      simp [holes]
      tauto
    rw [e]
    refine remove_disk (holes_open ho hp.isClosed) (ih ?_ ?_) hr.le ?_
    · exact fun _ h => sub _ (.inr h)
    · exact fun _ h _ g => sep _ (.inr h) _ (.inr g)
    · intro x hx
      refine ⟨sub _ (.inl rfl) hx, fun q hq => ?_⟩
      have s := sep p (.inl rfl) q (.inr hq) (fun e => np (e.symm ▸ hq))
      rw [mem_closedBall, dist_comm] at hx
      linarith only [dist_triangle p x q, s, hx]

public theorem holeRemoval_holds : Archipelago where
  connected ho hc _ hp _ hr := isles ho hc hp hr
  surj {Ω} ho hc _ _ hf w hw := by
    have := ho.locallyPathConnectedSpace
    have : PathConnectedSpace Ω := pathConnectedSpace_iff_connectedSpace.mpr
      (isConnected_iff_connectedSpace.mp ⟨⟨w, hw⟩, hc⟩)
    let o : ball (0:ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
    let path := PathConnectedSpace.somePath (hf.maps.restrict _ _ _ o) ⟨w, hw⟩
    obtain ⟨v, hv⟩ := hf.cover.monodromy ⟦path⟧ ⟨o, rfl⟩
    exact ⟨v, v.2, congrArg Subtype.val hv⟩
  simply := by
    have := (convex_ball (0:ℂ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
    exact inferInstanceAs (SimplyConnectedSpace _)

public theorem holeBounds_holds (p : Perron) (s : Sail) (a : Archipelago) : PlanarBoundaryLaws where
  perron := p
  sail := s
  archipelago := a
  represent hs _ _ law _ hf :=
    ⟨law.integrable hs hf, fun _ c u v eq =>
      (integral_congr_ae (law.support.mono fun _ hw => (eq hw).symm)).trans
        (law.mean c u v)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
