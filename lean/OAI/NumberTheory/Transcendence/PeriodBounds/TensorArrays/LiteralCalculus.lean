module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.LiteralRules
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.BinaryGrowth
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.VolumeSubmodularity
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Calculus for literal presentations

See also those ingredients for provenance and further credits.
Stacking adapts the elementary one-way complex-case lemma in TensorArrays.Basic
to generic fields as well. For row choice we use Mathlib's linear independence
lemma directly (as in Shared.Rank; compare CurvePeriods.Geometry.Greedy
and MumfordTate.H.CIAlgCriterion for the rank conversion).
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open Matrix Filter
open scoped Classical

private theorem prep : Promise.Prep where
  stacked R S := by
    constructor
    · intro h
      constructor
      · intro r
        obtain ⟨v,e⟩ := h (Sum.elim r 0)
        exact ⟨v, funext fun i => congrFun e (.inl i)⟩
      · intro x
        obtain ⟨v,e⟩ := h (Sum.elim 0 x)
        exact ⟨v, funext fun i => congrFun e (.inl i), funext fun i => congrFun e (.inr i)⟩
    · rintro ⟨h,g⟩ w
      obtain ⟨v,hv⟩ := h (w ∘ Sum.inl)
      obtain ⟨u,a,b⟩ := g (w ∘ Sum.inr - S *ᵥ v)
      refine ⟨u + v, ?_⟩
      rw [fromRows_mulVec, mulVec_add, mulVec_add, a, b, sub_add_cancel, zero_add, hv]
      ext (i|i) <;> rfl
  discard R := by
    obtain ⟨J,e,inj,span,li⟩ := exists_linearIndependent' ℂ R.row
    let := li.finite
    let := Fintype.ofFinite J
    refine ⟨J, ⟨e,inj⟩, li.finite,
      (Matrix.surjective_mulVec_iff_rank _).mpr
        (show LinearIndependent ℂ (R.submatrix e id).row from li).rank_matrix, ?_⟩
    intro v
    let D := (dotProductBilin ℂ ℂ).flip v
    have eq {L : Type} (A : Matrix L _ ℂ) :
        A *ᵥ v = 0 ↔ Submodule.span ℂ (Set.range A.row) ≤ LinearMap.ker D := by
      rw [Submodule.span_le, Set.range_subset_iff, funext_iff]
      rfl
    rw [eq,eq,← span]; rfl

section

variable {X : Type}

private abbrev live (p : Tablet X) : Tablet X :=
  Tablet.fresh p.clay p.output (p.surj.rows Sum.inr_injective)

private lemma live_sol (p : Tablet X) [IsEmpty p.K] :
    HEq p.Sol (live p).Sol :=
  heq_of_eq (funext fun v => funext fun x => propext (by
    unfold live
    rw [Tablet.sol_fresh p.clay p.output (p.surj.rows Sum.inr_injective) v x, Tablet.sol_iff]
    exact and_iff_right (Subsingleton.elim ..)))

variable [Fintype X]

private lemma weight_bare [Hot] (p : Tablet X) (a) [IsEmpty p.K] (o : Wheel) :
    p.weight o a = o.total (p.bare a) :=
  (Tablet.weight_congr o (p := p) (q := live p) rfl (live_sol p) .rfl).trans
    (o.tally_pp (p.bare a))

private lemma scale_literal [DecidableEq X] (p : Tablet X) (c : ℂ) (hc : c ≠ 0)
    (d : ℂ) (hd : d ≠ 0) (f : ValuationType) {L} (b : f.v c / f.v d ≤ L) :
    (p.scale c hc).Literal (p.scale d hd) 1 f L := by
  refine ⟨_,p.clay.tinted_scalar (show f.v (c/d) ≤ L by rw [map_div₀]; exact b),?_⟩
  intro v x h
  rw [p.sol_scale] at h ⊢
  rw [smul_mulVec, one_mulVec, one_mulVec, Tablet.Sol, mulVec_smul, h]
  ext (i|i)
  · exact mul_zero (c/d)
  · change (c/d) * (c⁻¹ * x i) = d⁻¹ * x i
    field_simp
end

private theorem fixed [Hot] : Promise.Fixed where
  weights o _ _ _ p a := {
    congr _ hc he _ hab := Tablet.weight_congr o hc he hab
    perm _ _ e := p.weight_reindex o e a
    act M h := p.weight_push o M h a
    scalar c h := p.weight_scale o c h a
    bare _ := weight_bare p a o
    flag := p.weight_flag o a
  }
  split o _ _ _ _ _ p := Tablet.weight_head o p
  single o _ _ := Tablet.weight_single o
  scale_literal := scale_literal

variable {ι : Type}

private theorem growth (m : ValuedScale ι) : Promise.Growth m where
  tray := Funded.tray
  covers := Funded.covers
  sum := Funded.sum
  prod := Budget.prod

variable [Hot] (C : PriceSystem ι) {d : Bulk ι} {X : Frame ι}
    {p : ∀ i, Tablet (X i)} (t : Tray C.mood d X p)

private theorem semantics : Promise.Semantics C d X p t where
  pack := t.lat_pack C
  weight := t.vol_weight C
  same_sol := t.lat_eq_of_sol C
  bare a h e := by
    let g : BoundedGenerator C.mood d X :=
      ⟨fun i => (p i).bare (a i), t.dim C, h.rad, h.sites, fun i =>
        ((t.pack h).field i).submatrix Sum.inr id⟩
    have u : Tray C.mood d X (fun i => live (p i)) :=
      ⟨t.clay, fun i => ((t.field i).submatrix Sum.inr id).submatrix _ _⟩
    exact ⟨g,fun _ => rfl,(t.lat_eq_of_sol C u
      (.of_forall fun i => ⟨rfl,live_sol _⟩)).trans (u.lat_pack C h).symm⟩
  literal := t.arrow_literal C
  le_literal := t.le_literal C
  submodular := t.submodular C

private theorem operations : Promise.Operations C d X p t where
  rescale := t.lat_rescale C
  push := t.lat_push C
  pull := t.lat_pull C
  sum := fun u => t.lat_sum C u
  merge := fun u => t.lat_merge C u
  guardAlong := fun u => t.lat_guardAlong C u
  join := fun u => t.lat_join C u
  meet := fun u => t.lat_meet C u
  shift := t.lat_scale C

private theorem limit : Promise.Limit C d X where
  reach _ t := ⟨t.strict C, t.good_lat C, t.dim C⟩
  full := ⟨strict_iff C, good_iff C, strict_funded, good_funded⟩
  semantics _ := semantics C
  operations _ := operations C
  fiber := fun t => t.lat_fiber C
  single := Tray.lat_single C

public theorem TabletCalculus.of_prerequisites : TabletCalculus :=
  ⟨inferInstance, prep, fixed, fun _ => growth, fun _ C _ _ => limit C⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
