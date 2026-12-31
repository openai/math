module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Mass
public import OAI.NumberTheory.Langlands.Profile.Pull
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Patterns as profiles

`Profile` is a more general notion of profile than in
`fc:gates:pattern`: it consists of nonnegative bounded measurable
functions of compact support. Thus even patterns in general induce
profiles, forgetting the designation. We record also the pullback
of a pattern along a level projection.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands
open Set TimeGroup Function
open scoped NNReal

variable {K : Type*} [TopologicalSpace K]

namespace Profile

variable [MeasurableSpace K]

/-- USC profile as a pattern. -/
def pattern (f : Profile K) (h : UpperSemicontinuous f.toFun) : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Pattern (TimeGroup K) where
  carrier := tsupport f
  height := f
  isCompact := f.hasCompactSupport
  nonneg := f.nonneg
  upper := h
  support_subset := subset_closure

@[simp] theorem pattern_apply (f : Profile K) (h) (x) : f.pattern h x = f x := rfl

@[simp] theorem pattern_carrier (f : Profile K) (h) : (f.pattern h).carrier = tsupport f := rfl

theorem isCutoff_pattern (f : Profile K) (h : Continuous f) :
    (f.pattern h.upperSemicontinuous).IsCutoff :=
  ⟨h, rfl⟩

end Profile

namespace FundamentalCurve.Pattern

section

variable [MeasurableSpace K] [BorelSpace K] [T2Space K]
variable (a b : Pattern (TimeGroup K))

/-- Forget the designation. -/
def toProfile : Profile K where
  toFun := a
  isSignal :=
    { measurable := a.measurable
      hasCompactSupport := .of_support_subset_isCompact a.isCompact a.support_subset
      bdd := by
        obtain ⟨C, -, h⟩ := a.bdd
        refine ⟨C, fun x => ?_⟩
        rw [Real.norm_of_nonneg (a.nonneg x)]
        exact h _ }
  nonneg := a.nonneg

@[simp] theorem toProfile_apply (x) : a.toProfile x = a x := rfl

@[simp] theorem toProfile_zero : (0 : Pattern (TimeGroup K)).toProfile = 0 := rfl
@[simp] theorem toProfile_add : (a + b).toProfile = a.toProfile + b.toProfile := rfl
@[simp] theorem toProfile_smul (r : ℝ≥0) : (r•a).toProfile = r•a.toProfile := rfl

theorem toProfile_mono : Monotone (toProfile (K := K)) := fun _ _ h => h.2

@[simp] theorem toProfile_pattern (f : Profile K) (h) : (f.pattern h).toProfile = f := rfl

theorem pattern_toProfile (h : a.IsCutoff) : a.toProfile.pattern a.upper = a :=
  Pattern.ext h.tsupport_eq rfl

variable [Group K] [IsTopologicalGroup K]

@[simp] theorem toProfile_right (z : TimeGroup K) :
    (a.shift 1 z).toProfile = a.toProfile.right z := by
  ext
  simp [div_eq_mul_inv]

@[simp] theorem toProfile_mass [CompactSpace K] : a.toProfile.mass = a.mass := rfl

end

/-! ## Pattern inflation -/

variable {H : Type*} [Group H] [TopologicalSpace H] [Group K]
theorem onto (φ : H →ₜ* K) (h : Surjective φ) : Surjective (TimeGroup.map φ) :=
  surjective_id.prodMap h

variable [T2Space K] [CompactSpace H] (a b : Pattern (TimeGroup K)) (φ : H →ₜ* K)

def pull : Pattern (TimeGroup H) where
  carrier := TimeGroup.map φ ⁻¹' a.carrier
  height := a.height ∘ TimeGroup.map φ
  isCompact := (isProperMap_id.prodMap φ.continuous.isProperMap).isCompact_preimage a.isCompact
  nonneg := fun _ => a.nonneg _
  upper := a.upper.comp (map_continuous _)
  support_subset := fun _ h => a.support_subset h

@[simp] theorem pull_apply (z) : a.pull φ z = a (TimeGroup.map φ z) := rfl
@[simp] theorem pull_carrier : (a.pull φ).carrier = TimeGroup.map φ ⁻¹' a.carrier := rfl

@[simp] theorem pull_add : (a + b).pull φ = a.pull φ + b.pull φ := rfl
@[simp] theorem pull_zero : (0 : Pattern (TimeGroup K)).pull φ = 0 := rfl
@[simp] theorem pull_smul (r : ℝ≥0) : (r•a).pull φ = r • a.pull φ := rfl

theorem guard_pull_iff (h : Surjective φ) (c : Pattern (TimeGroup K)) :
    (a.pull φ).Guard (b.pull φ) (c.pull φ) ↔ a.Guard b c := by
  simp only [Guard, (onto φ h).forall, pull_carrier, mem_preimage, pull_apply, map_mul]
  rfl

variable [IsTopologicalGroup H] [IsTopologicalGroup K]

theorem flip_pull : (a.pull φ).flip = a.flip.pull φ := by
  refine ext' ?_ (fun z => ?_)
  · ext
    simp
  · simp

theorem shift_pull (x y) :
    (a.pull φ).shift x y = (a.shift (TimeGroup.map φ x) (TimeGroup.map φ y)).pull φ := by
  refine ext' ?_ (fun z => ?_)
  · ext
    simp
  · simp

variable [CompactSpace K]

theorem IsCutoff.pull {a : Pattern (TimeGroup K)} (ha : a.IsCutoff) (h : Surjective φ) :
    (a.pull φ).IsCutoff := by
  have op : IsOpenMap (map φ) :=
    (map φ).toMonoidHom.isOpenMap_of_sigmaCompact (onto φ h) (map_continuous (map φ))
  refine ⟨ha.continuous.comp (map_continuous _), ?_⟩
  rw [pull_carrier, ← ha.tsupport_eq]
  exact (op.preimage_closure_eq_closure_preimage (map_continuous _) (support a.height)).symm

variable [MeasurableSpace K] [BorelSpace K] [MeasurableSpace H] [BorelSpace H] [T2Space H]

omit [IsTopologicalGroup K] [CompactSpace K] in
@[simp] theorem toProfile_pull :
    (a.pull φ).toProfile = a.toProfile.pull φ := rfl

omit [T2Space H] in
theorem mass_pull (h : Surjective φ) : (a.pull φ).mass = a.mass :=
  Profile.mass_pull a.toProfile φ h

end FundamentalCurve.Pattern
end OAI.NumberTheory.Langlands
