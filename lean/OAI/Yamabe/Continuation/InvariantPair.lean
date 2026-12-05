module

public import OAI.Yamabe.Continuation.FixedDegree
public import OAI.Yamabe.Gauge.FredholmPair
import OAI.Yamabe.Gauge.PairIndex

namespace OAI

/-!
# Fredholm pairs and fixed points

Restricting to the fixed subspaces preserves the Fredholm condition.
We also track the one-unit index shift when removing a one-dimensional
gauge factor.
-/

public section
noncomputable section

namespace Yamabe.Continuation.PerturbedEquations.CentralQuotient

open Gauge ContinuousLinearMap

variable {L X Y : Type}
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {u : X →L[ℝ] X} {v : Y →L[ℝ] Y}
  {p : OperatorPair L X Y}

private theorem retract
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : X →L[ℝ] Y} {B : E →L[ℝ] F} (h : A.IsFredholm)
    (i : E →L[ℝ] X) (j : F →L[ℝ] Y) (p : X →L[ℝ] E) (q : Y →L[ℝ] F)
    (hp : ∀ x, p (i x) = x) (hq : ∀ y, q (j y) = y)
    (inc : ∀ x, A (i x) = j (B x)) (pr : ∀ x, B (p x) = q (A x)) :
    B.IsFredholm := by
  obtain ⟨_, _⟩ := h
  constructor
  · refine FiniteDimensional.of_surjective (A.kerMap B p).toLinearMap
      (fun y => ⟨B.kerMap A i y, ?_⟩)
    apply Subtype.ext
    rw [coe_coe, kerMap_apply pr, kerMap_apply inc, hp]
  · refine FiniteDimensional.of_surjective (A.cokMap B q).toLinearMap ?_
    intro y
    obtain ⟨y, rfl⟩ := B.range.mkQ_surjective y
    exact ⟨A.range.mkQ (j y), (cokMap_apply pr _).trans (by rw [hq])⟩

variable [CompleteSpace L] [CompleteSpace X] [CompleteSpace Y]

theorem fixed_good (hu : Function.Involutive u) (hv : Function.Involutive v)
    (hL : ∀ g, u (p.L g) = p.L g)
    (hD : ∀ x, p.D (u x) = v (p.D x))
    (hp : p.IsFredholm) : (fixedPair u v p).IsFredholm := by
  let r := fixedPair u v p
  have l (g) : (r.L g : X) = p.L g := coe_proj_of_fix hu (hL g)
  have ds (x : Fixed u) : (r.D x : Y) = p.D x := by
    apply coe_proj_of_fix hv
    change v (p.D x) = p.D x
    rw [← hD, x.property]
  obtain ⟨B, hb, _⟩ := hp.exists_fredholm_augmentation
  let b := B ∘L (Fixed u).subtypeL
  have e : b ∘L r.L = B ∘L p.L := ContinuousLinearMap.ext fun g => congrArg B (l g)
  have hm : r.Admissible b := by unfold OperatorPair.Admissible; rwa [e]
  change r.IsFredholm
  refine ⟨?_, b, hm, ?_⟩
  · rw [show r.D ∘L r.L = proj v ∘L p.D ∘L p.L from
      ContinuousLinearMap.ext fun g => congrArg (fun x => proj v (p.D x)) (l g)]
    exact hp.compact.clm_comp (proj v)
  · -- The new augmentation is a retract of a symmetrized old augmentation.
    have ha : p.Admissible (b ∘L proj u) := hm
    refine retract (hp.augmentation_fredholm ha)
      (Fixed u).subtypeL ((Fixed v).subtypeL.prodMap (.id ℝ L))
      (proj u) ((proj v).prodMap (.id ℝ L)) (proj_coe hu)
      (fun y => Prod.ext (proj_coe hv y.1) rfl) ?_ ?_
    · exact fun x => Prod.ext (ds x).symm (congrArg b (proj_coe hu x))
    · exact fun x => Prod.ext
        (Subtype.ext ((ds (proj u x)).trans (proj_natural hu hv p.D hD x))) rfl

variable {L' : Type} [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']

theorem remove_gauge (hp : p.IsFredholm) (p' : OperatorPair L' X Y)
    (ι : L' →L[ℝ] L) (π : L →L[ℝ] L') (split : ∀ x, π (ι x) = x)
    (rank : Module.finrank ℝ π.ker = 1)
    (hL : p'.L = p.L ∘L ι) (hD : p'.D = p.D) :
    p'.IsFredholm ∧ p'.index = p.index + 1 := by
  obtain ⟨B, hb, hf⟩ := hp.exists_fredholm_augmentation
  let b := π ∘L B
  have hm : p'.Admissible b := by
    unfold OperatorPair.Admissible at *
    have e : b ∘L p'.L - .id ℝ L' = π ∘L ((B ∘L p.L - .id ℝ L) ∘L ι) := by
      rw [hL]
      refine ContinuousLinearMap.ext fun x => ?_
      change π (B (p.L (ι x))) - x = π (B (p.L (ι x)) - ι x)
      rw [map_sub, split]
    rw [e]
    exact (hb.comp_clm ι).clm_comp π
  have aug : p'.augment b = ((ContinuousLinearMap.id ℝ Y).prodMap π) ∘L p.augment B := by
    unfold OperatorPair.augment
    rw [hD]
    exact ContinuousLinearMap.ext fun _ => rfl
  have surj : Function.Surjective π := fun x => ⟨_, split x⟩
  have fπ : π.IsFredholm :=
    (isFredholm_iff_of_surjective surj).mpr (.of_finrank_pos (by rw [rank]; exact zero_lt_one))
  have fM : ((ContinuousLinearMap.id ℝ Y).prodMap π).IsFredholm := isFredholm_id.prodMap fπ
  have good : p'.IsFredholm := by
    refine ⟨?_, b, hm, aug.symm ▸ fM.comp hf⟩
    rw [hD, hL]
    exact hp.compact.comp_clm ι
  refine ⟨good, ?_⟩
  rw [← good.index_augment hm, aug, fM.index_comp hf,
    hp.index_augment hb, isFredholm_id.index_prodMap fπ, index_id,
    index_of_surjective surj, rank, Nat.cast_one, zero_add, add_comm]

end Yamabe.Continuation.PerturbedEquations.CentralQuotient

end

end

end OAI
