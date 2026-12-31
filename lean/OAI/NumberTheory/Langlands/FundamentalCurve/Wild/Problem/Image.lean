module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wild.Problem.Product

/-!
# Image of recovered filtration
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Wild

open WeilDegree UpperRam _root_.MeasureTheory Set Topology Function
open scoped ENNReal Pointwise

variable {V : Type} [Group V] [TopologicalSpace V] [WeilDegree V]
  [MeasurableSpace V] [BorelSpace V] [T2Space V] [SecondCountableTopology V]
  [LocallyCompactSpace V] [UpperRam V]

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
  [MeasurableSpace W] [BorelSpace W] [T2Space W] [SecondCountableTopology W]
  [LocallyCompactSpace W]

namespace Problem

open MeasureTheory.Langlands

variable (p : Problem W V)

/-- Topological version of left continuity. -/
lemma step_near {a r : ℝ} (har : a < r) {U : Set W} (hU : IsOpen U)
    (hr : (p.step r : Set W) ⊆ U) :
    ∃ s ∈ Ico a r, (p.step s : Set W) ⊆ U := by
  let f (s : Iio r) := (p.step s : Set W)
  have hK : IsCompact ((inertia W : Set W) \ U) :=
    (show IsCompact (inertia W : Set W) from compact_ker).diff hU
  have e : ((inertia W : Set W) \ U) ∩ (⋂ s, f s) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨-,hx⟩,hx'⟩
    apply hx
    apply hr
    change x ∈ p.step r
    rw [p.left_step r]
    simp only [Subgroup.mem_iInf]
    exact fun s hs => mem_iInter.mp hx' ⟨s,hs⟩
  obtain ⟨s,hs⟩ := hK.elim_directed_family_closed f (fun _ => p.closed_step _)
    (disjoint_iff_inter_eq_empty.mpr e)
    (fun i j => ⟨max i j,p.anti_step (le_max_left ..),p.anti_step (le_max_right ..)⟩)
  refine ⟨max a s,⟨le_max_left ..,max_lt har s.2⟩,?_⟩
  intro x hx
  by_contra hn
  exact disjoint_left.mp hs ⟨p.step_le _ hx,hn⟩ (p.anti_step (le_max_right ..) hx)

private lemma weak_image {a r : ℝ} (ha : 0 ≤ a) (har : a < r) :
    ram r ≤ (p.step a).map p.π.toMonoidHom := by
  intro y hy
  let S := (p.step a).map p.π.toMonoidHom
  have hS : MeasurableSet (S : Set V) :=
    ((p.compact_step a).image (map_continuous p.π)).measurableSet
  have h : ∀ᵐ x ∂p.stripe a r, p.π x ∈ S :=
    (p.ae_stripe_step _ _).mono fun x hx => ⟨x,hx,rfl⟩
  have h' : ∀ᵐ x ∂p.stripe a r, y * p.π x ∈ S := by
    rw [ae_iff]
    change p.stripe a r (p.π ⁻¹' ((y * ·) ⁻¹' (S : Set V)ᶜ)) = 0
    have he : p.stripe a r (p.π ⁻¹' (S : Set V)ᶜ) = 0 := ae_iff.mp h
    rw [← he,p.stripe_preimage ha r (measurable_const_mul _ hS.compl),
      p.stripe_preimage ha r hS.compl]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [← Measure.map_apply (by fun_prop) hS.compl,
      map_mul_subHaar (UpperRam.antitone ht.2.le hy)]
  have : NeZero (p.stripe a r) := ⟨by
    intro hc
    have hm := p.stripe_mass ha r
    rw [hc] at hm
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr har)).ne hm⟩
  obtain ⟨x,hx,hx'⟩ := (h.and h').exists
  exact (S.mul_mem_cancel_right hx).mp hx'

lemma step_image (r : ℝ) : (p.step r).map p.π.toMonoidHom = ram r := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (p.mem_step.mp hx).1
  intro y hy
  rcases le_or_gt r 0 with hr|hr
  · obtain ⟨x,rfl⟩ := p.law.surj y
    rw [p.step_nonpos hr]
    exact ⟨x,p.step_inertia_iff.mp (ram_le _ _ hy),rfl⟩
  by_contra h
  have hU := (isClosed_singleton (x := y)).isOpen_compl.preimage (map_continuous p.π)
  obtain ⟨s,hs,e⟩ := p.step_near hr hU (fun x hx hx' => h ⟨x,hx,hx'⟩)
  obtain ⟨x,hx,hx'⟩ := p.weak_image hs.1 hs.2 hy
  exact e hx hx'

end Problem

end OAI.NumberTheory.Langlands.FundamentalCurve.Wild
