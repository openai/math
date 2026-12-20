module

public import OAI.RingTheory.LogValuation.Abhyankar
public import OAI.RingTheory.ValueField.Scale

/-!
# Induction principle on scales

For a valuation of finite rational rank, its last nontrivial scale survives quotienting
by smaller orders of magnitude. Collapsing that scale decreases the rational rank,
giving induction on the rank for properties preserved by coarsening.
-/

open OAI.RingTheory.Dimension
open OAI.RingTheory.Dimension.Submodule

public section

namespace OAI.RingTheory.LogValuation
open Set ValueField

open ArchimedeanClass in
/-- Last scale for a nontrivial finite-rational-rank valuation. Modulo
little-o there is no change in the value order, but modulo big-O the
rational rank drops. -/
theorem exists_last_scale {K : Type*} [Field K] (v : LogValuation K ValueField)
    (h : v.rationalRank < ⊤) (hne : ¬ v.Trivial K) :
    ∃ R : ValueField, 0 < R ∧ InjOn (atScale R) v.valueGroup ∧
      ((v.map (atScale R)).map (aboveScale R)).rationalRank < v.rationalRank := by
  rw [v.trivial_iff_rationalRank_zero, ← v.enatRank_rationalSpan, Dimension.enatRank_zero_iff,
    not_subsingleton_iff_nontrivial] at hne
  have hfin : Dimension.enatRank ℚ v.rationalSpan < ⊤ := v.enatRank_rationalSpan.symm ▸ h
  -- Find x of smallest archimedean scale by minimizing dimension of O(x).
  let O (x : v.rationalSpan) :=
    LinearMap.ker (((aboveScale x).toAddMonoidHom.toRatLinearMap).domRestrict v.rationalSpan)
  have hO (x y : v.rationalSpan) : y ∈ O x ↔
      ArchimedeanClass.mk x.val ≤ ArchimedeanClass.mk y.val := aboveScale_eq_zero
  obtain ⟨x, hx, hx'⟩ :=
    (wellFounded_lt.onFun (f := fun x ↦ enatRank ℚ (O x))).has_min {x | x ≠ 0} (exists_ne 0)
  have hx0 : x.val ≠ 0 := fun h ↦ hx (Subtype.ext h)
  refine ⟨|x.val|, abs_pos.mpr hx0, ?_, ?_⟩
  · intro a ha b hb hab
    let y : v.rationalSpan :=
      ⟨a - b, v.rationalSpan.sub_mem (v.valueGroup_subset_rationalSpan ha)
        (v.valueGroup_subset_rationalSpan hb)⟩
    have hsmall : atScale |x.val| y.val = 0 := (map_sub _ a b).trans (sub_eq_zero.mpr hab)
    apply sub_eq_zero.mp
    change y.val = 0
    by_contra hy
    have hlt := (atScale_eq_zero.mp hsmall).resolve_right hy
    rw [mk_abs] at hlt
    have hle : O y ≤ O x := fun z hz ↦ (hO x z).mpr (hlt.le.trans ((hO y z).mp hz))
    have eqO : O y = O x :=
      Submodule.eq_of_le_of_enatRank_le hle
        (not_lt.mp (hx' y (fun h ↦ hy (congrArg Subtype.val h))))
        ((enatRank_le (O x)).trans_lt hfin)
    apply hlt.not_ge
    rw [← hO, eqO, hO]
  · rw [v.map_map, ← enatRank_rationalSpan, v.rationalSpan_map, ← v.enatRank_rationalSpan,
      ← LinearMap.range_domRestrict]
    by_contra! hle
    apply hx
    apply LinearMap.injective_of_enatRank_range _ hle hfin
    rw [map_zero]
    change aboveScale |x.val| (atScale |x.val| x.val) = 0
    rw [aboveScale_atScale, aboveScale_eq_zero, BigO, mk_abs]

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem isAbhyankar_of_trivial (v : LogValuation K ValueField) [v.Trivial k] (ht : v.Trivial K) :
    v.IsAbhyankar k := by
  apply v.isAbhyankar_of_le
  let f : K →ₐ[k] v.AssociatedGraded :=
    { algebraMap K v.AssociatedGraded with commutes' := fun _ => rfl }
  exact Dimension.enatTrdeg_le_of_injective f f.injective

/-- With a predicate stable under coarsening, show that it implies
Abhyankar by reducing to the case where there is a *last scale*
with the coarsening preceding it already Abhyankar. -/
theorem isAbhyankar_last_induction (P : LogValuation K ValueField → Prop)
    (hfinite : Dimension.enatTrdeg k K < ⊤)
    (map : ∀ v, P v → ∀ f : ValueField →+o ValueField, P (v.map f))
    (step : ∀ (v : LogValuation K ValueField) [v.Trivial k], P v →
      ∀ R : ValueField, 0 < R → (∀ f, atScale R (v.value f) = v.value f) →
        (v.map (aboveScale R)).IsAbhyankar k → v.IsAbhyankar k)
    (v : LogValuation K ValueField) :
    ∀ [v.Trivial k], P v → v.IsAbhyankar k := by
  induction v using (wellFounded_lt.onFun (f := rationalRank)).induction with
  | _ v ih =>
    intro _ h
    by_cases ht : v.Trivial K
    · exact isAbhyankar_of_trivial v ht
    obtain ⟨R, hR, hinj, hlt⟩ := exists_last_scale v (v.rationalRank_lt_top hfinite) ht
    have hs := map v h (atScale R)
    have hb := ih _ hlt (map _ hs (aboveScale R))
    have ha := step _ hs R hR (fun f => by rw [map_value, atScale_atScale]) hb
    exact (v.enatTrdeg_graded_map k hinj).symm.trans ha

end OAI.RingTheory.LogValuation
end
