module

public import OAI.NumberTheory.Langlands.Profile.StrictCover
public import OAI.NumberTheory.Langlands.Profile.Thin
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.Profile.Mass

/-! Profiles concentrated near a point. -/

public section
namespace OAI.NumberTheory.Langlands.Profile

open Set Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]

theorem mem_shadow_slide {A : Profile G} {p} (hp : p ∈ A.shadow) (z) :
    (p.1 * z, p.2) ∈ (A.right z).shadow := by
  have hc : Continuous (fun p : TimeGroup G × ℝ => (p.1 * z, p.2)) := by fun_prop
  refine (closure_minimal ?_ (isClosed_closure.preimage hc) hp :
    p ∈ (fun p => (p.1 * z, p.2)) ⁻¹' (A.right z).shadow)
  intro x hx
  apply subset_closure (s := (A.right z).subgraph)
  simpa [subgraph] using hx

theorem shadow_right_grow (A : Profile G) (z) :
    (A.right z).shadow = grow A.shadow {(z, 0)} := by
  apply Subset.antisymm
  · intro p hp
    have h := mem_shadow_slide hp z⁻¹
    rw [right_inv_cancel] at h
    exact ⟨_, h, _, rfl, by simp [rise]⟩
  · rintro _ ⟨x,hx,y,(rfl : y = _),rfl⟩
    simpa [rise] using mem_shadow_slide hx z

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem isRoof_spot (z : TimeGroup G) : IsRoof {(z,0)} where
  compact := isCompact_singleton
  nonneg := by simp
  shrink := by simp

variable {A : ℕ → Profile G} {P : Profile G → Prop}

theorem StrictCover.spot_right (h : StrictCover P {(1, 0)} A) (z : TimeGroup G) :
    ShrinksTo (fun n => ((A n).right z).shadow) atTop {(z, 0)} := by
  simp only [shadow_right_grow]
  simpa [grow, rise] using h.shrinks.grow (.const _ {(z, (0 : ℝ))})
    isCompact_singleton isCompact_singleton

theorem StrictCover.spot_upper (h : StrictCover P {(1, 0)} A) (z : TimeGroup G) :
    ShrinksTo (fun n => upper (A n) ((A n).right z)) atTop {(z, 0)} := by
  have hadj : ShrinksTo (fun n => (A n).adjoint.shadow) atTop {(1, 0)} := by
    simp only [shadow_adjoint]
    simpa [reflect] using h.shrinks.image continuous_reflect
  simpa [upper, grow, rise] using hadj.grow (h.spot_right z) isCompact_singleton isCompact_singleton

omit [BorelSpace G] [IsTopologicalGroup G] in
theorem StrictCover.thin_one (h : StrictCover P {(1,0)} A) {U} (hU : U ∈ 𝓝 1)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, (A n).Thin U c 1 := by
  filter_upwards [h.shrinks _ (isOpen_interior.prod isOpen_Iio)
    (singleton_subset_iff.mpr (show (1, 0) ∈ interior U ×ˢ Iio c from
      ⟨mem_interior_iff_mem_nhds.mpr hU, hc⟩))] with n hn
  constructor
  · intro x hx
    simp only [mem_ofPred_eq, inv_one, mul_one]
    exact interior_subset (hn ((A n).shadow_mem ((A n).nonneg x |>.lt_of_ne hx.symm))).1
  · intro x
    by_cases hx : 0 < A n x
    · exact le_of_lt (hn ((A n).shadow_mem hx)).2
    exact le_trans (not_lt.mp hx) hc.le

theorem StrictCover.mass_pos [CompactSpace G] {z} (h : StrictCover P {(z,0)} A) (n) :
    0 < (A n).mass := by
  have ho : IsOpen {x | 0 < A n x} := (h.lsc n).isOpen_preimage _
  refine (A n).mass_nonneg.lt_of_ne' fun he => ?_
  apply (ho.measure_pos (TimeGroup.kappa G) ⟨z, h.covers n _ rfl⟩).ne'
  refine (MeasureTheory.measure_congr (t := ∅) ?_).trans ?_
  swap
  · simp
  · filter_upwards [(A n).mass_eq_zero_iff.mp he] with x hx
    change (0 < A n x) = False
    simp [hx]

theorem Covers.upper_inf {A C b : Profile G} (h : b.Covers (upper A C))
    (hb : b 1 = 0) : A ⊓ C = 0 := by
  ext x
  refine le_antisymm ?_ ((A ⊓ C).nonneg x)
  by_contra! hp
  have ha : 0 < A x := hp.trans_le inf_le_left
  have hc : 0 < C x := hp.trans_le inf_le_right
  have ht := h _ ((A.mem_upper C).mpr ⟨_, A.shadow_mem ha, _, C.shadow_mem hc, rfl⟩)
  simp only [inv_mul_cancel, hb] at ht
  exact ht.not_ge (mul_nonneg (TimeGroup.scale_pos _).le (add_nonneg ha.le hc.le))

end OAI.NumberTheory.Langlands.Profile
