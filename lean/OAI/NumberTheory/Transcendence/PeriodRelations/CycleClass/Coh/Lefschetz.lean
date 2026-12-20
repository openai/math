module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Degree
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Products
public import Mathlib.LinearAlgebra.Trace

/-!
# Lefschetz trace via Künneth
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open SFT

variable {k E : Type} [Field k] [Field E]
variable {X Y Z : SchFT k} {d : ℕ}
variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace}

/-- Action of a class on X×Y as correspondence, by
`a ↦ snd_* (fst^* a * z)`. -/
def corrAct (t : H.Trace) : H.Total (X.prod Y) →ₗ[E] (H.Total X →ₗ[E] H.Total Y) :=
  (((LinearMap.mul E _).compr₂ (H.push t (snd X Y))).comp (H.pullTotal (fst X Y))).flip

lemma corrAct_apply (t : H.Trace) (z : H.Total (X.prod Y)) (a) :
    corrAct t z a = H.push t (snd X Y) (H.pullTotal (fst X Y) a * z) := rfl

namespace Theory

variable {cl : H.Cl} (h : H.Theory c cl t) (hx : SP X)
include h hx

lemma corrAct_cross (hy : SP Y) (x : H.Total X) (y : H.Total Y) (a) :
    corrAct t (H.pullTotal (fst X Y) x * H.pullTotal (snd X Y) y) a =
      t X (a*x) • y := by
  rw [corrAct_apply, ← mul_assoc, ← h.pullTotal_mul (hx.prod hy) hx,
    h.push_snd h.toLaw hx hy (hx.prod hy) (fst X Y) (snd X Y) (prod_pb X Y)]

variable (hd : SmoothOfRelativeDimension d X.π)
include hd

lemma trace_rotate (x : H.Total X) (i : ℕ) (y : H.g X i) :
    (-1)^i * t X (H.incl X _ y * x) = t X (x * H.incl X _ y) := by
  let j := 2*(d : ℤ)-i
  rw [h.trace_incl_mul hx hd (show (i:ℤ)+j=2*d by omega),
    h.trace_mul_incl hx hd (show j+i=2*d by omega)]
  have s : (j*i).negOnePow = (i:ℤ).negOnePow := by
    -- as for the trace formula in Deep.Weil.TraceAlgebra
    rcases Int.even_or_odd (i:ℤ) with e|o
    · rw [Int.negOnePow_even _ e, Int.negOnePow_even _ (e.mul_left _)]
    · rw [Int.negOnePow_odd _ o, Int.negOnePow_odd _ (((even_two_mul _).sub_odd o).mul o)]
  rw [H.comm X _ (H.proj X j x), s, map_zsmul, map_zsmul, zsmul_eq_mul]
  rw [Int.cast_negOnePow_natCast]

lemma sum_range (y : H.Total X) :
    ∑ i ∈ Finset.range (2*d+1), H.incl X i (H.proj X i y) = y := by
  refine Total.ext fun j => ?_
  rcases lt_or_ge j 0 with hj | hj
  · exact (h.neg hx hj).elim _ _
  obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hj
  rcases lt_or_ge (2*d) i with hi | hi
  · exact (h.high hx hd (by exact_mod_cast hi)).elim _ _
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega)), proj_incl]
  intro j _ k; rw [H.proj_incl_ne _ (by omega)]

lemma lefschetz (z : H.Total (X.prod X)) :
    ∑ i ∈ Finset.range (2*d+1), (-1)^i *
      (LinearMap.trace E _) (H.proj X i ∘ₗ corrAct t z ∘ₗ H.incl X i) =
    t X (H.pullTotal (dbl X) z) := by
  obtain ⟨a,rfl⟩ := (h.kunneth hx hx _ _ (prod_pb X X)).2 z
  induction a with
  | add _ _ ih jh =>
    simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, mul_add, Finset.sum_add_distrib]
    exact congrArg₂ _ ih jh
  | tmul x y =>
    rw [cross_tmul, h.pullTotal_mul hx (hx.prod hx),
      h.pullTotal_pull hx (hx.prod hx) hx, h.pullTotal_pull hx (hx.prod hx) hx,
      dbl, pair_fst, pair_snd, h.pullTotal_id hx,
      LinearMap.id_apply, LinearMap.id_apply]
    conv_rhs =>
      rw [← h.sum_range hx hd y, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := h.finite_g hx i
    let l : H.g X i →ₗ[E] E :=
      t X ∘ₗ (LinearMap.mul E _).flip x ∘ₗ H.incl X i
    have e : H.proj X i ∘ₗ corrAct t
        (H.pullTotal (fst X X) x * H.pullTotal (snd X X) y) ∘ₗ H.incl X i =
        l.smulRight (H.proj X i y) := by
      refine LinearMap.ext fun _ => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h.corrAct_cross hx hx, map_smul]
      rfl
    rw [e, LinearMap.trace_smulRight]
    exact h.trace_rotate hx hd ..

end Theory

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
