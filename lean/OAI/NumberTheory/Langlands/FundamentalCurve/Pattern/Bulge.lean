module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks
public import Mathlib.Topology.ContinuousMap.CompactlySupported

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Display TopologicalSpace
open scoped CompactlySupported

variable {X : Type} [TopologicalSpace X]
variable {s t : Compacts X} {f g : C_c(X, ℝ)}

namespace Pattern

/-- Continuous pattern: positive part of f, designating s and support of f. -/
def bulge (s : Compacts X) (f : C_c(X, ℝ)) : Pattern X where
  carrier := (s : Set X) ∪ tsupport f
  height x := max (f x) 0
  nonneg _ := le_max_right ..
  upper := (f.continuous.max continuous_const).upperSemicontinuous
  isCompact := s.isCompact.union f.hasCompactSupport
  support_subset x h := Or.inr (subset_closure fun e => h (by simp [e]))

@[simp] theorem carrier_bulge (s : Compacts X) (f) :
    (bulge s f).carrier = (s : Set X) ∪ tsupport f := rfl

theorem foot_bulge (hf : tsupport f ⊆ (s : Set X)) : (bulge s f).foot = s :=
  SetLike.coe_injective (Set.union_eq_self_of_subset_right hf)

theorem bulge_apply (s : Compacts X) (f x) :
    bulge s f x = max (f x) 0 := rfl

theorem bulge_of_nonneg (s) (hf : 0 ≤ f) (x) : bulge s f x = f x :=
  max_eq_left (hf x)

theorem continuous_bulge (s : Compacts X) (f) : Continuous (bulge s f) :=
  f.continuous.max continuous_const

variable {a b c d : Pattern X}

theorem foot_add (a b : Pattern X) : (a + b).foot = a.foot ⊔ b.foot := rfl


/-- Continuous with prescribed designation. -/
structure Profile (s : Compacts X) (a : Pattern X) : Prop where
  foot : a.foot = s
  continuous : Continuous a

theorem profile_baseOn (s : Compacts X) : Profile s (.baseOn s) :=
  ⟨rfl, continuous_const⟩

theorem profile_bulge (hf : tsupport f ⊆ (s : Set X)) : Profile s (.bulge s f) :=
  ⟨foot_bulge hf, continuous_bulge ..⟩

theorem Profile.add' (ha : Profile s a) (hb : Profile t b) : Profile (s ⊔ t) (a + b) :=
  ⟨by rw [foot_add, ha.foot, hb.foot], ha.continuous.add hb.continuous⟩

theorem Profile.add (ha : Profile s a) (hb : Profile s b) : Profile s (a + b) :=
  sup_idem s ▸ ha.add' hb

theorem Profile.carrier (ha : Profile s a) : a.carrier = s :=
  congrArg SetLike.coe ha.foot

theorem exists_diff (hf : tsupport f ⊆ (s : Set X)) :
    ∃ a b, Profile s a ∧ Profile s b ∧ ∀ x, f x = a x - b x := by
  have h : tsupport ⇑(-f) ⊆ (s : Set X) := by
    change tsupport (-⇑f) ⊆ _
    simpa using hf
  refine ⟨_, _, profile_bulge hf, profile_bulge h, fun x => ?_⟩
  rw [bulge_apply, bulge_apply]
  exact (posPart_sub_negPart (f x)).symm

end Pattern
end OAI.NumberTheory.Langlands.FundamentalCurve
