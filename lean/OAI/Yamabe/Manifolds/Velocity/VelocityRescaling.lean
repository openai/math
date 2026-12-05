module

public import OAI.Yamabe.Manifolds.Velocity.PathDevelopment
public import OAI.Yamabe.Manifolds.Currying
public import Mathlib.Analysis.Convex.Segment

namespace OAI

/-!
Time rescaling for prescribed-velocity problems.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff unitInterval

namespace Yamabe.Manifolds.Velocity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def stretch (v : ℝ → E) (a b : ℝ) : C(I, E) :=
  toContinuousMap fun t => (b - a) • v (AffineMap.lineMap a b (t : ℝ))

@[simp] theorem stretch_same (v : ℝ → E) (a : ℝ) : stretch v a a = 0 := by
  simp only [stretch, sub_self, zero_smul]
  exact toContinuousMap_coe (0 : C(I,E))

theorem line_mem (a b : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap a b t ∈ uIcc a b := by
  rw [← segment_eq_uIcc, segment_eq_image_lineMap]
  exact mem_image_of_mem _ ht

theorem stretch_eval {v : ℝ → E} {a b : ℝ} (hv : ContinuousOn v (uIcc a b)) (t : I) :
    stretch v a b t = (b - a) • v (AffineMap.lineMap a b (t : ℝ)) := by
  have hc : Continuous fun t : I => AffineMap.lineMap a b (t : ℝ) := by
    simp only [AffineMap.lineMap_apply_ring']
    fun_prop
  exact toContinuousMap_eval ((continuous_const (y := b-a)).smul <|
    hv.comp_continuous hc (fun t => line_mem _ _ t.2)) t

theorem solve_segment [CompleteSpace E] {w : E → E →L[ℝ] E}
    (hw : ContDiff ℝ ∞ w) (h₀ : w 0 = ContinuousLinearMap.id ℝ E) :
    ∃ finish : C(I, E) → E, ∃ V ∈ 𝓝 0,
      (∀ z ∈ V, ContDiffAt ℝ ∞ finish z) ∧
      ∀ (v : ℝ → E) (a b : ℝ), ContinuousOn v (uIcc a b) →
        stretch v a b ∈ V →
        ∃ y : ℝ → E, ContDiff ℝ 1 y ∧ y a = 0 ∧
          (a ≠ b → y b = finish (stretch v a b)) ∧
          ∀ t ∈ uIcc a b, w (y t) (deriv y t) = v t := by
  obtain ⟨finish,h⟩ := solve hw h₀
  refine ⟨finish, _, h, fun _ h => h.1, ?_⟩
  intro v a b hv hz
  obtain ⟨_, y, hy, hy0, hy1, hd⟩ := hz
  rcases eq_or_ne a b with rfl | hab
  · refine ⟨fun t => (t - a) • v a, by fun_prop, by simp, by simp, ?_⟩
    simp only [uIcc_self, mem_singleton_iff]
    rintro _ rfl
    rw [(((hasDerivAt_id' _).sub_const _).smul_const _).deriv]
    simp [h₀]
  have hn := sub_ne_zero.mpr hab.symm
  let r (t : ℝ) := (t-a)/(b-a)
  have hr : ContDiff ℝ 1 r := (contDiff_id.sub contDiff_const).div_const _

  refine ⟨y ∘ r, hy.comp hr, by simp [r,hy0], fun _ => by simp [r,hn,hy1], ?_⟩
  intro t ht
  have hd' := ((hy.differentiable (by simp)) (r t)).hasDerivAt
  have hr' : HasDerivAt r (1 / (b-a)) t := ((hasDerivAt_id' t).sub_const _).div_const _
  rw [(hd'.scomp t hr').deriv, map_smul, Function.comp_apply]
  rw [← segment_eq_uIcc, segment_eq_image_lineMap] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  rw [show r (AffineMap.lineMap a b u) = u by simp [r, AffineMap.lineMap_apply_ring', hn]]
  rw [show w (y u) (deriv y u) = stretch v a b ⟨u,hu⟩ from hd ⟨u, hu⟩, stretch_eval hv]
  rw [smul_smul, one_div, inv_mul_cancel₀ hn, one_smul]

theorem stretch_continuousOn {s : Set ℝ} (hs : Convex ℝ s)
    {v : ℝ → E} (hv : ContinuousOn v s) :
    ContinuousOn (fun p : ℝ × ℝ => stretch v p.1 p.2) (s ×ˢ s) := by
  have hc : Continuous (fun p : (ℝ × ℝ) × I =>
      AffineMap.lineMap p.1.1 p.1.2 (p.2 : ℝ)) := by
    simp only [AffineMap.lineMap_apply_ring']
    fun_prop
  exact continuousOn_toContinuousMap ((continuous_fst.snd.sub continuous_fst.fst).continuousOn.smul
    (hv.comp hc.continuousOn (fun p hp =>
      hs.ordConnected.uIcc_subset hp.1.1 hp.1.2 (line_mem _ _ p.2.2))))

private theorem cover_point {s : Set ℝ} {x} (hx : x ∈ s) :
    ∃ a ∈ s, ∃ b ∈ s, uIcc a b ∈ 𝓝[s] x := by
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ s, ∀ᶠ y in 𝓝[s] x, a ≤ y := by
    by_cases h : ∃ a ∈ s, a < x
    · obtain ⟨a,ha,h⟩ := h
      exact ⟨a,ha,mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds h)⟩
    · exact ⟨x,hx,(eventually_mem_nhdsWithin.mono fun y hy =>
        le_of_not_gt fun h' => h ⟨y,hy,h'⟩)⟩

  obtain ⟨b, hb, hb'⟩ : ∃ b ∈ s, ∀ᶠ y in 𝓝[s] x, y ≤ b := by
    by_cases h : ∃ b ∈ s, x < b
    · obtain ⟨b,hb,h⟩ := h
      exact ⟨b,hb,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h)⟩
    · exact ⟨x,hx,(eventually_mem_nhdsWithin.mono fun y hy =>
        le_of_not_gt fun h' => h ⟨y,hy,h'⟩)⟩
  exact ⟨a, ha, b, hb, (ha'.and hb').mono fun _ h => Icc_subset_uIcc h⟩

theorem exists_stretch_mem {s : Set ℝ} (hs : Convex ℝ s) {x} (hx : x ∈ s)
    {v : ℝ → E} (hv : ContinuousOn v s) {V : Set C(I, E)} (hV : V ∈ 𝓝 0) :
    ∃ a b, uIcc a b ⊆ s ∧ uIcc a b ∈ 𝓝[s] x ∧ stretch v a b ∈ V := by
  have hc := stretch_continuousOn hs hv (x := (x,x)) ⟨hx,hx⟩
  rw [ContinuousWithinAt, stretch_same, nhdsWithin_prod_eq] at hc
  obtain ⟨s₁,h₁,s₂,h₂,h⟩ := mem_prod_iff.mp (hc hV)
  have m := inter_mem (inter_mem h₁ h₂) self_mem_nhdsWithin
  obtain ⟨a, ha, b, hb, hm⟩ := cover_point (mem_of_mem_nhdsWithin hx m)
  exact ⟨a,b,hs.ordConnected.uIcc_subset ha.2 hb.2,
    nhdsWithin_le_of_mem m hm, h (a := (a,b)) ⟨ha.1.1,hb.1.2⟩⟩

end Yamabe.Manifolds.Velocity

end

end

end OAI
