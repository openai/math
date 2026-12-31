module

public import OAI.NumberTheory.Langlands.Profile.Basic

/-! Operations preserving Jordan profiles. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.Langlands.Profile

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace Jordan

variable {f g : Profile G}

theorem of_continuous (hf : Continuous f) : f.Jordan :=
  .of_forall fun _ ↦ hf.continuousAt

@[simp] theorem zero : (0 : Profile G).Jordan := of_continuous continuous_const

theorem add (hf : f.Jordan) (hg : g.Jordan) : (f + g).Jordan :=
  (hf.and hg).mono fun _ h ↦ h.1.add h.2

theorem smul (hf : f.Jordan) (c : ℝ≥0) : (c • f).Jordan :=
  hf.mono fun _ h ↦ h.const_mul (c : ℝ)

theorem sup (hf : f.Jordan) (hg : g.Jordan) : (f ⊔ g).Jordan :=
  (hf.and hg).mono fun _ h ↦ h.1.sup h.2

theorem inf (hf : f.Jordan) (hg : g.Jordan) : (f ⊓ g).Jordan :=
  (hf.and hg).mono fun _ h ↦ h.1.inf h.2

theorem sub (hf : f.Jordan) (hg : g.Jordan) : (f - g).Jordan :=
  (hf.and hg).mono fun _ h ↦ (h.1.sub h.2).sup continuousAt_const

theorem weight (hf : f.Jordan) (s : ℝ) : (f.weight s).Jordan := by
  refine hf.mono fun _ h ↦ ?_
  show ContinuousAt (fun z ↦ Real.exp (s * z.1.toAdd) * f z) _
  exact ContinuousAt.mul (by fun_prop) h

theorem signal (hf : f.Jordan) : f.signal.Jordan := hf.weight _
theorem profile (hf : f.Jordan) : f.profile.Jordan := hf.weight _

theorem left (hf : f.Jordan) (z : TimeGroup G) : (f.left z).Jordan :=
  ((measurePreserving_mul_left _ z⁻¹).quasiMeasurePreserving.ae hf).mono fun _ h ↦
    h.comp (continuousAt_const.mul continuousAt_id)

theorem right (hf : f.Jordan) (z : TimeGroup G) : (f.right z).Jordan :=
  ((measurePreserving_mul_right _ z⁻¹).quasiMeasurePreserving.ae hf).mono fun _ h ↦
    h.comp (f := fun x ↦ x * z⁻¹) (continuousAt_id.mul continuousAt_const)

theorem check (hf : f.Jordan) : f.check.Jordan :=
  ((Measure.measurePreserving_inv _).quasiMeasurePreserving.ae hf).mono fun _ h ↦
    h.comp continuous_inv.continuousAt

theorem sum {ι : Type*} {s : Finset ι} {F : ι → Profile G} (h : ∀ i ∈ s, (F i).Jordan) :
    (∑ i ∈ s, F i).Jordan :=
  Finset.sum_induction F Jordan (fun _ _ ↦ add) zero h

end Jordan
end OAI.NumberTheory.Langlands.Profile
