module

public import OAI.NumberTheory.Langlands.OC.PrimeSector
public import OAI.NumberTheory.Langlands.OC.PrimeAct.PrimeGlue
import OAI.NumberTheory.Langlands.OC.Mat.BudgetSize
import OAI.NumberTheory.Langlands.OC.SmallBasic
import OAI.NumberTheory.Langlands.OC.ResLoc

/-!
The explicit glue matches local sectors.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


namespace PrimeAct

variable {T : PlaceTower} {p : Nat.Primes} {n : ℕ}

private lemma switch (v w : Key T p n) (x : v.K) : v.read x ∈ Set.range w.read := by
  refine v.pl.denseRange.induction_on x
    ((T.isometry_castComp _ w).isClosedEmbedding.isClosed_range.preimage
      (T.isometry_castComp _ v).continuous) ?_
  intro y
  rw [Key.read, T.castComp_algebraMap]
  exact T.mem_range_castComp _ w _ _

private lemma always (v : Key T p n) :
    ∀ᶠ E in stages p, ∀ x, v.read x ∈ E := by
  let b := Module.finBasis ℚ (T.K n)
  have h : ∀ᶠ E in stages p, ∀ i, T.emb p n v (b i) ∈ E :=
    eventually_all.mpr fun _ => stages_eventually_mem ..
  filter_upwards [h, stages_eventually_finite p] with E e hE
  have : FiniteDimensional ℚ_[p.val] E.toSubmodule := hE
  have c : IsClosed (E : Set (QpBar p)) := E.toSubmodule.closed_of_finiteDimensional
  intro x
  refine v.pl.denseRange.induction_on x (c.preimage (T.isometry_castComp _ v).continuous) ?_
  intro y
  rw [Key.read, T.castComp_algebraMap, ← b.sum_repr y, map_sum]
  apply sum_mem
  intro i _
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact E.mul_mem (by rw [← map_ratCast (algebraMap ℚ_[p.val] (QpBar p))]; exact E.algebraMap_mem _) (e i)

variable [PathAPI] [AdeleBoxBound] [LocalAPI] {s : Scale} {B : Base} [B.Regular]
    [B.R.Grouping] [B.R.SlopeTensor] (r : Realization s B)
    [(B.prime p).Central] [∀ n (v : Key T p n), (v.place B).Central]

private theorem local_slot (v : Key T p n) (A C : Wire s)
    (M : Mat A.space C.space v.K) (hm : M.Tame) :
    (M.map v.read).Small ∧
    (B.prime p).resL (v.place B) ((glue T p r).map A C (M.map v.read)) =
      r.loc v.pl A C M := by
  have h := (Mat.tame_iso _ v.norm_read ..).mpr hm
  refine ⟨⟨h, (always v).mono fun _ e => .of_forall fun _ _ _ => e _⟩, ?_⟩
  have k := Stage.of_parse r A C fun w => Parse.exists_of_range h
    (.of_forall fun _ _ _ => switch v w _)
  exact k.resL ⟨hm,.of_forall fun _ => rfl⟩

private theorem global_slot (v : Key T p n) (A C : Wire s)
    (M : Mat A.space C.space (T.K n)) (hm : M.Admissible) :
    (M.map (T.emb p n v).toRingHom).Small ∧
    (B.prime p).resL (v.place B) ((glue T p r).map A C (M.map (T.emb p n v).toRingHom)) =
      Arith.Rendering.showArrow (v.place B).atL _ _ (r.map A C M) := by
  have l := local_slot r v A C (M.atPlace v.pl) (hm.tame _)
  have e : (M.atPlace v.pl).map v.read = M.map (T.emb p n v).toRingHom :=
    funext fun _ => Matrix.ext fun _ _ => T.castComp_algebraMap ..
  rw [e, r.loc_global _ A C hm] at l
  exact l

theorem glue_slots : (glue T p r).SectorMatch T := by
  refine ⟨fun _ v => local_slot r v, fun _ v => global_slot r v, ?_⟩
  intro n v x
  have e := (global_slot r v .one .one _ (Mat.budget_scalar_const s x).admissible).2
  rw [r.scalar, Arith.Rendering.showArrow_integral] at e
  exact e

end PrimeAct
end OAI.NumberTheory.Langlands.OC
