module

public import OAI.NumberTheory.Langlands.PeriodRegular
public import Mathlib.Order.Filter.AtTopBot.Finite
import OAI.NumberTheory.Langlands.FRep.Subrep

/-!
# Exactness for period spaces

For an action whose invariant fractions form the indicated constant field in A:
* The period span is hereditary for subobjects.
* Admissibility passes to subquotients.
* Periods preserve surjections from admissible representations.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open Function Filter Module
open scoped TensorProduct

variable {k E G A K : Type} [Field k] [Field E] [Algebra k E] [Group G]
  [CommRing A] [Algebra k A] [Field K] [Algebra k K]
  {X Y : FRep E G} {σ : Representation k G A}

namespace PeriodAux

public theorem eventually_sum_coord {M I : Type} [AddCommGroup M] [Module K M]
    (b : Basis I K M) (x : M) :
    ∀ᶠ s : Finset I in atTop, ∑ i ∈ s, b.coord i x • b i = x := by
  classical
  filter_upwards [eventually_ge_atTop (b.repr x).support] with s hs
  exact ((b.repr x).sum_of_support_subset hs (fun i a => a • b i)
    (fun i _ => zero_smul ..)).symm.trans (b.linearCombination_repr x)

public theorem exists_linear_one (K A : Type) [Field K] [CommRing A] [Nontrivial A]
    [Algebra K A] : ∃ L : A →ₗ[K] K, L 1 = 1 := by
  obtain ⟨L, hL⟩ := (Algebra.linearMap K A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K A).injective)
  refine ⟨L, ?_⟩
  have := LinearMap.congr_fun hL 1
  rwa [LinearMap.comp_apply, Algebra.linearMap_apply, map_one] at this

end PeriodAux

namespace RegularAction

variable [Algebra K A] [IsScalarTower k K A]
variable (h : RegularAction σ (IsScalarTower.toAlgHom k K A))

/-- Expansion in coefficient operators corresponding to a basis. -/
public theorem expansion {I : Type} (b : Basis I K A) {x : PT k E X A}
    (hx : x ∈ X.periodSpan σ) :
    ∀ᶠ s : Finset I in atTop,
      ∑ i ∈ s, PT.rmul k E X (b i) (h.operator X (b.coord i) x) = x := by
  classical
  let := PT.rightModule k E X A
  refine FRep.periodSpan_induction x hx ?_ ?_
  · intro a y hy
    filter_upwards [PeriodAux.eventually_sum_coord b a] with s hs
    have e : (∑ i ∈ s, (b.coord i a • b i) • y) = a • y := by rw [← Finset.sum_smul, hs]
    refine (Finset.sum_congr rfl ?_).trans e
    intro i _
    rw [h.operator_apply X _ hy, Algebra.smul_def, mul_comm, mul_smul]
    rfl
  · intro y z ih ih'
    filter_upwards [ih, ih'] with s hy hz
    simp only [map_add, Finset.sum_add_distrib, hy, hz]

/-- If an element of the period span has every coefficient projection
in a given submodule then it too lies there. -/
public theorem mem_of_operator {x : PT k E X A} (hx : x ∈ X.periodSpan σ)
    {S : Submodule (E ⊗[k] A) (PT k E X A)}
    (hS : ∀ L : A →ₗ[K] K, h.operator X L x ∈ S) : x ∈ S := by
  classical
  obtain ⟨s, hs⟩ := (h.expansion (Free.chooseBasis K A) hx).exists
  rw [← hs]
  exact S.sum_mem (fun _ _ => by rw [← PT.one_tmul_smul]; exact S.smul_mem _ (hS _))

include h

private theorem hereditary (f : X.Hom Y) (hf : Injective f)
    {x : PT k E X A} (hx : PT.map f.toLinearMap LinearMap.id x ∈ Y.periodSpan σ) :
    x ∈ X.periodSpan σ := by
  let y := PT.map f.toLinearMap (LinearMap.id : A →ₗ[k] A) x
  let g := Y.mkQ f.range
  have he := PT.exact_left k A (f := f.toLinearMap) (g := g.toLinearMap)
    (FRep.Hom.shortExact_range f hf).exact
  have hy : y ∈ (X.periodSpan σ).map (f.toLinearMap.baseChange (E ⊗[k] A)) := by
    apply h.mem_of_operator hx
    intro L
    have hz : PT.map g.toLinearMap LinearMap.id y = 0 := (he y).mpr ⟨x, rfl⟩
    obtain ⟨u, hu⟩ := (he (h.operator Y L y)).mp (by
      rw [← h.operator_map L g hx, hz, map_zero])
    refine ⟨u, FRep.mem_periodSpan ?_, by rw [← PT.map_id_right_apply]; exact hu⟩
    rw [← FRep.map_left_mem_periods_iff f hf, hu]
    exact h.operator_mem L hx
  obtain ⟨u, hu, hu'⟩ := hy
  rw [← PT.map_id_right_apply] at hu'
  have : u = x := PT.map_injective (f := f.toLinearMap) hf injective_id hu'
  exact this ▸ hu

private theorem span_lift (f : X.Hom Y) {x : PT k E X A} (hx : x ∈ X.periodSpan σ)
    (hy : PT.map f.toLinearMap LinearMap.id x ∈ Y.periods σ) :
    ∃ u ∈ X.periods σ,
      PT.map f.toLinearMap LinearMap.id u = PT.map f.toLinearMap LinearMap.id x := by
  have := h.domain
  obtain ⟨L, hL⟩ := PeriodAux.exists_linear_one K A
  exact ⟨_, h.operator_mem L hx,
    (h.operator_map L f hx).symm.trans (h.operator_fixed L hL hy)⟩

end RegularAction

variable {ι : K →ₐ[k] A}

public theorem RegularAction.hereditary_iff (h : RegularAction σ ι)
    (f : X.Hom Y) (hf : Injective f) {x : PT k E X A} :
    PT.map f.toLinearMap LinearMap.id x ∈ Y.periodSpan σ ↔ x ∈ X.periodSpan σ := by
  let := ι.toAlgebra
  exact ⟨RegularAction.hereditary (K := K) h f hf, FRep.map_left_mem_periodSpan f⟩

namespace FRep.Admissible

public theorem of_injective (hy : Y.Admissible σ) (h : RegularAction σ ι)
    (f : X.Hom Y) (hf : Injective f) : X.Admissible σ :=
  admissible_iff.mpr fun _ => (h.hereditary_iff f hf).mp (admissible_iff.mp hy _)

/-- Lift any period in the PT image. -/
public theorem periods_lift (hx : X.Admissible σ) (h : RegularAction σ ι)
    (f : X.Hom Y) {y : PT k E Y A} (hy : y ∈ Y.periods σ)
    (hy' : ∃ x, PT.map f.toLinearMap LinearMap.id x = y) :
    ∃ x ∈ X.periods σ, PT.map f.toLinearMap LinearMap.id x = y := by
  let := ι.toAlgebra
  obtain ⟨x, rfl⟩ := hy'
  exact RegularAction.span_lift (K := K) h f (admissible_iff.mp hx x) hy

public theorem periodsMap_surjective (hx : X.Admissible σ) (h : RegularAction σ ι)
    (f : X.Hom Y) (hf : Surjective f) : Surjective (periodsMap σ f) := by
  intro y
  obtain ⟨x, hx', hf'⟩ := hx.periods_lift h f y.prop
    (PT.map_surjective (f := f.toLinearMap) hf surjective_id _)
  exact ⟨⟨x, hx'⟩, Subtype.ext hf'⟩

/-- Exactness at Y if X is admissible (no injectivity assumption on f). -/
public theorem exact {Z : FRep E G} (hx : X.Admissible σ) (h : RegularAction σ ι)
    (f : X.Hom Y) (g : Y.Hom Z) (he : Exact f g) : Exact (periodsMap σ f) (periodsMap σ g) := by
  intro y
  rw [Subtype.ext_iff, periodsMap_coe, ZeroMemClass.coe_zero,
    PT.exact_left k A (f := f.toLinearMap) (g := g.toLinearMap) he]
  constructor
  · intro h'
    obtain ⟨x, hx', hf⟩ := hx.periods_lift h f y.prop h'
    exact ⟨⟨x, hx'⟩, Subtype.ext hf⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩

public theorem sub (hx : X.Admissible σ) (h : RegularAction σ ι) (S : X.Subrep) :
    (X.sub S).Admissible σ :=
  hx.of_injective h (X.subtype S) (X.subtype_injective S)

public theorem of_isSubquotient (hy : Y.Admissible σ) (h : RegularAction σ ι)
    (hxy : X.IsSubquotient Y) : X.Admissible σ := by
  obtain ⟨S, f, hf⟩ := hxy
  exact (hy.sub h S).of_surjective f hf

end FRep.Admissible

open FRep in
public theorem FRep.ShortExact.admissible_iff {Z : FRep E G} {f : X.Hom Y} {g : Y.Hom Z}
    (he : ShortExact f g) (h : RegularAction σ ι) :
    Y.Admissible σ ↔ X.Admissible σ ∧ Z.Admissible σ ∧ Surjective (periodsMap σ g) :=
  ⟨fun hy => ⟨hy.of_injective h f he.injective, hy.of_surjective g he.surjective,
    hy.periodsMap_surjective h g he.surjective⟩,
    fun ⟨hx, hz, hg⟩ => admissible_of_periods_lift f g he.exact hx hz hg⟩

end OAI.NumberTheory.Langlands
