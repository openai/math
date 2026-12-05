module

public import OAI.Yamabe.Degree.GaugeDegree
public import OAI.Yamabe.Gauge.ActionOperations
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Gauge.RegularAction
import OAI.Yamabe.Gauge.PairIndex
import OAI.Analysis.Fredholm.IndexAlgebra

namespace OAI

/-!
# Appending a finite-dimensional equation

Goodness and index shift follow by composing with the operator forgetting
the new equation.
-/

set_option autoImplicit false

public section
noncomputable section

open Filter Set
open scoped Topology ContDiff
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Degree

namespace Yamabe.TorusCap.Divisor

variable
  {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : X → Y} {i : ℤ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V]
  {c : SmoothRepresentation G V} {s : X → V}

open ContinuousLinearMap in
private theorem row_linear
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (P : OperatorPair Z X Y) (Q : OperatorPair Z X (Y × V))
    (hL : P.L = Q.L)
    (hD : ∀ v, P.D v = (Q.D v).1)
    (hc : IsCompactOperator (P.D ∘L P.L))
    (hc' : IsCompactOperator (Q.D ∘L Q.L)) :
    (P.IsFredholm ∧ P.index = i) ↔ (Q.IsFredholm ∧ Q.index = i - Module.finrank ℝ V) := by
  let π := (fst ℝ Y V).prodMap (ContinuousLinearMap.id ℝ Z)
  have hπ : π.IsFredholm := isFredholm_fst.prodMap isFredholm_id
  have hi : π.index = Module.finrank ℝ V := by
    rw [show π.index = (fst ℝ Y V).index + (ContinuousLinearMap.id ℝ Z).index
        from isFredholm_fst.index_prodMap isFredholm_id,
      index_fst, index_id, add_zero]
  have factor (B) : P.augment B = π ∘L Q.augment B := by
    ext v
    · exact hD v
    · rfl
  have adm (B) : P.Admissible B ↔ Q.Admissible B := by
    unfold OperatorPair.Admissible
    rw [hL]
  constructor
  · rintro ⟨hp, hp'⟩
    obtain ⟨B, hb, hf⟩ := hp.exists_fredholm_augmentation
    rw [factor] at hf
    have hf' := hπ.of_comp_left hf

    have hb' := (adm B).mp hb
    have hq : Q.IsFredholm := ⟨hc', B, hb', hf'⟩
    refine ⟨hq, ?_⟩
    rw [← hq.index_augment hb', ← hp', ← hp.index_augment hb, factor, hπ.index_comp hf', hi]
    omega
  · rintro ⟨hq, hq'⟩
    obtain ⟨B, hb', hf'⟩ := hq.exists_fredholm_augmentation
    have hb := (adm B).mpr hb'
    have hp : P.IsFredholm := ⟨hc, B, hb, by rw [factor]; exact hπ.comp hf'⟩
    refine ⟨hp, ?_⟩
    rw [← hp.index_augment hb, factor, hπ.index_comp hf', hi, hq.index_augment hb', hq']
    omega

private theorem global_row_aux (ha : a.Regular)
    (hb : b.CompactDerivative) (hc : (b.prod c).CompactDerivative)
    (he : Equivariant a b f)
    (he' : Equivariant a (b.prod c) (fun x => (f x, s x)))
    (hs : ContDiff ℝ ∞ (fun x => (f x, s x))) :
    FredholmEquation a b f i ↔
      FredholmEquation a (b.prod c) (fun x => (f x, s x)) (i - Module.finrank ℝ V) := by
  have hD (x v) : (linearization a f x).D v = ((linearization a (fun x => (f x, s x)) x).D v).1 := by
    have h := ((hs.differentiable (by simp) x).hasFDerivAt.fst).fderiv
    exact DFunLike.congr_fun h v
  have h (x) := row_linear (i := i) _ _ rfl (hD x) (he.compact hb x) (he'.compact hc x)

  constructor
  · intro hf
    have hh (x) := (h x).mp ⟨hf.fredholm x, hf.index x⟩
    exact ⟨ha, hc, he', hs, fun x => (hh x).1, fun x => (hh x).2⟩
  · intro hf
    have hh (x) := (h x).mpr ⟨hf.fredholm x, hf.index x⟩
    exact ⟨ha, hb, he, hs.fst, fun x => (hh x).1, fun x => (hh x).2⟩

theorem add_row (hf : FredholmEquation a b f i)
    (he : Equivariant a c s) (hs : ContDiff ℝ ∞ s) :
    FredholmEquation a (b.prod c) (fun x => (f x, s x)) (i - Module.finrank ℝ V) :=
  (global_row_aux hf.aGood hf.bGood ((SmoothRepresentation.compactDerivative_prod_iff ..).mpr ⟨hf.bGood, c.compactDerivative_of_fin'⟩) hf.equiv
    (fun g x => Prod.ext (hf.equiv g x) (he g x)) (hf.sm.prodMk hs)).mp hf

theorem del_row (h : FredholmEquation a (b.prod c) (fun x => (f x, s x)) i) :
    FredholmEquation a b f (i + Module.finrank ℝ V) := by
  rw [global_row_aux h.aGood ((SmoothRepresentation.compactDerivative_prod_iff ..).mp h.bGood).1 h.bGood
    (fun g x => congr_arg Prod.fst (h.equiv g x)) h.equiv h.sm, add_sub_cancel_right]
  exact h

end Yamabe.TorusCap.Divisor

end

end

end OAI
