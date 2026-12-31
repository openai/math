module

public import OAI.NumberTheory.Langlands.PeriodRegular
public import OAI.NumberTheory.Langlands.RingFacts
public import OAI.NumberTheory.Langlands.FRep
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Fields of constants in the period rings

For actions through the absolute Galois group with open image.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {i : G →* Gp p}

theorem mem_fixedBase {x : QpBar p} : x ∈ fixedBase i ↔ ∀ g, i g x = x := by
  rw [fixedBase, IntermediateField.mem_fixedField_iff]
  constructor
  · exact fun h g => h _ ⟨g, rfl⟩
  · rintro h _ ⟨g, rfl⟩; exact h g

variable (i) in
/-- Field of unramified constants. -/
def fixedUnram := fixedBase i ⊓ periodUnram p

theorem fixedBase.fixing (hi : IsOpen (Set.range i)) :
    (fixedBase i).fixingSubgroup = i.range :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨i.range, i.range.isClosed_of_isOpen hi⟩

theorem fixedBase.finite (hi : IsOpen (Set.range i)) :
    FiniteDimensional ℚ_[p] (fixedBase i) := by
  rw [← InfiniteGalois.isOpen_iff_finite, fixedBase.fixing hi]
  exact hi

theorem fixedUnram.finite (hi : IsOpen (Set.range i)) :
    FiniteDimensional ℚ_[p] (fixedUnram i) := by
  have := fixedBase.finite hi
  let f := IntermediateField.inclusion (show fixedUnram i ≤ fixedBase i from inf_le_left)
  exact FiniteDimensional.of_injective f.toLinearMap f.injective

variable [PeriodRings]

namespace BdR

variable (i) in
/-- Constants. -/
def base : fixedBase i →ₐ[ℚ_[p]] BdR p :=
  (IsScalarTower.toAlgHom ℚ_[p] (QpBar p) (BdR p)).comp (fixedBase i).val

theorem base_apply (x : fixedBase i) :
    base i x = algebraMap (QpBar p) (BdR p) x := rfl

variable (i) in
theorem action : PeriodAction (rep i) :=
  ⟨fun g => smul_one (i g), fun g => smul_mul' (i g)⟩

theorem base_fixed [PeriodRingModel] (x : fixedBase i) (g : G) : i g • base i x = base i x := by
  rw [base_apply, smul_bar]
  exact congrArg _ (mem_fixedBase.mp x.prop g)

theorem regular [PeriodRingFacts] (hi : IsOpen (Set.range i)) : RegularAction (rep i) (base i) := by
  refine ⟨action i, inferInstance, base_fixed, fun a b hb h => ?_⟩
  have hf (g) : i g • (a / b) = a / b := by
    let e := MulSemiringAction.toRingEquiv (Gp p) (BdR p) (i g)
    change e _ = _
    rw [map_div₀, div_eq_div_iff ((map_ne_zero e).mpr hb) hb, mul_comm, mul_comm a]
    exact h g
  have h1 : 1 ∈ Set.range i := ⟨1, map_one _⟩
  obtain ⟨x, hx⟩ := smooth (a / b) (by
    filter_upwards [hi.mem_nhds h1]
    rintro _ ⟨g, rfl⟩
    exact hf g)
  have hm : x ∈ fixedBase i := by
    refine mem_fixedBase.mpr fun g => (algebraMap (QpBar p) (BdR p)).injective ?_
    change algebraMap _ _ (i g • x) = _
    rw [← smul_bar, hx, hf]
  exact ⟨⟨x, hm⟩, ((eq_div_iff hb).mp hx).symm⟩

end BdR

private theorem regular_transfer [PeriodRingFacts] (hi : IsOpen (Set.range i))
    {A : Type} [CommRing A] [Algebra ℚ_[p] A] [Algebra A (BdR p)]
    {σ : Representation ℚ_[p] G A} {e : fixedUnram i →ₐ[ℚ_[p]] A}
    (hs : PeriodAction σ) (hf : Function.Injective (algebraMap A (BdR p)))
    (hg : ∀ g x, BdR.rep i g (algebraMap A (BdR p) x) = algebraMap A _ (σ g x))
    (he : ∀ x, algebraMap A (BdR p) (e x) = algebraMap (QpBar p) _ x)
    (hu : ∀ x a b, b ≠ 0 →
      algebraMap (QpBar p) (BdR p) x * algebraMap A _ b = algebraMap A _ a → x ∈ periodUnram p) :
    RegularAction σ e := by
  refine ⟨hs, Function.Injective.isDomain _ hf, fun x g => hf ?_, fun a b hb h => ?_⟩
  · rw [← hg, he]
    exact BdR.base_fixed (i := i) ⟨_, x.prop.1⟩ g
  · obtain ⟨x, hx⟩ := (BdR.regular hi).frac (algebraMap _ _ a) (algebraMap _ _ b)
      ((map_ne_zero_iff _ hf).mpr hb) (fun g => by rw [hg, hg, ← map_mul, ← map_mul, h])
    have hm := hu x a b hb hx.symm
    refine ⟨⟨_, x.prop, hm⟩, hf ?_⟩
    rw [map_mul, he]
    exact hx

namespace BCris

variable (i) in
theorem action : PeriodAction (rep i) :=
  ⟨fun g => smul_one (i g), fun g => smul_mul' (i g)⟩

variable [PeriodRingFacts]

variable (i) in
/-- Constants. -/
def base : fixedUnram i →ₐ[ℚ_[p]] BCris p :=
  (unram p).comp (IntermediateField.inclusion (show fixedUnram i ≤ _ from inf_le_right))

theorem base_apply (x : fixedUnram i) : base i x = unram p ⟨x, x.prop.2⟩ := rfl

theorem map_base (x : fixedUnram i) :
    algebraMap _ (BdR p) (base i x) = algebraMap (QpBar p) _ x := by
  rw [base_apply, map_unram]

theorem regular (hi : IsOpen (Set.range i)) : RegularAction (rep i) (base i) :=
  regular_transfer hi (action i) (injective p) (fun g => BdR.smul_cris (i g)) map_base
    unram_of_fraction

end BCris

namespace BSt

variable (i) in
theorem action : PeriodAction (rep i) :=
  ⟨fun g => smul_one (i g), fun g => smul_mul' (i g)⟩

variable [PeriodRingFacts]

variable (i) in
/-- Constants. -/
def base : fixedUnram i →ₐ[ℚ_[p]] BSt p :=
  (unram p).comp (IntermediateField.inclusion (show fixedUnram i ≤ _ from inf_le_right))

theorem base_apply (x : fixedUnram i) : base i x = unram p ⟨x, x.prop.2⟩ := rfl

theorem map_base (x : fixedUnram i) :
    algebraMap _ (BdR p) (base i x) = algebraMap (QpBar p) _ x := by
  rw [base_apply, map_unram]

theorem regular (hi : IsOpen (Set.range i)) : RegularAction (rep i) (base i) :=
  regular_transfer hi (action i) (injective p) (fun g => BdR.smul_st (i g)) map_base
    unram_of_fraction

end BSt

end OAI.NumberTheory.Langlands
