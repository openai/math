module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Chart
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.Module

/-!
# Properness for flag spaces

Contraction along a valuation ring.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile

open Auditorium

namespace Reach

variable (A : Type) [CommRing A] {K : Type} [Field K] [Algebra A K] {m : ℕ}

def pull (P : Submodule K (Fin m → K)) : Submodule A (Fin m → A) :=
  P.comap (row (algebraMap A K))

open scoped nonZeroDivisors

variable [IsFractionRing A K] (P : Submodule K (Fin m → K))

lemma span_pull :
    spanMap (row (algebraMap A K)) (pull A P) = P := by
  unfold spanMap
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  intro y hy
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰ y
  choose x hx using hb
  have h : row (algebraMap A K) x = algebraMap A K b • y := by
    ext i
    exact (hx i).trans (Algebra.smul_def _ _)
  apply (Submodule.smul_mem_iff_of_isUnit _ (IsLocalization.map_units K b)).mp
  apply Submodule.subset_span
  refine ⟨x, ?_, h⟩
  change row (algebraMap A K) x ∈ P
  rw [h]
  exact P.smul_mem _ hy

open Module
open scoped RingTheory

lemma free_pull [IsDomain A] [ValuationRing A] :
    Free A ((Fin m → A) ⧸ pull A P) := by
  suffices Flat A ((Fin m → A) ⧸ pull A P) from free_of_flat_of_isLocalRing
  rw [Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  apply IsTorsionFree.of_smul_eq_zero
  intro a x
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
  intro h
  refine or_iff_not_imp_left.mpr (fun ha => ?_)
  change row (algebraMap A K) x ∈ P
  apply (P.smul_mem_iff ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha)).mp
  rw [← (row (algebraMap A K)).map_smulₛₗ]
  exact h

variable [IsDomain A] [ValuationRing A]

lemma rank_pull {r : ℕ} (h : HasRank K ((Fin m → K) ⧸ P) r) :
    HasRank A ((Fin m → A) ⧸ pull A P) r := by
  have := free_pull A P
  have b := HasRank.of_basis (finBasis A ((Fin m → A) ⧸ pull A P))
  have c := b.baseChange ((rowBC (algebraMap A K)).mapQ _)
  rw [span_pull] at c
  rw [h.unique c]
  exact b

lemma flag {k : ℕ} {w : Fin k → ℕ} (x : FlagPoint K (Fin m → K) w) :
    ∃ y, FlagPoint.map (rowBC (algebraMap A K)) y = x := by
  refine ⟨{
    F i := pull A (x.F i)
    anti _ _ h := Submodule.comap_mono (x.anti h)
    zero := by rw [x.zero]; exact Submodule.comap_top _
    last := ?_
    hasRank i := rank_pull A _ (x.hasRank i) }, FlagPoint.ext (funext fun _ => span_pull A _)⟩
  rw [x.last]
  refine bot_unique ?_
  intro v hv
  change row (algebraMap A K) v = 0 at hv
  exact show v = 0 from funext fun i =>
    (map_eq_zero_iff _ (IsFractionRing.injective A K)).mp (congrFun hv i)

lemma wing {r : ℕ} (x : QuotientPoint K (Fin m → K) r) :
    ∃ y, QuotientPoint.map (rowBC (algebraMap A K)) y = x :=
  ⟨⟨_, rank_pull A _ x.hasRank⟩, QuotientPoint.ext (span_pull A _)⟩

end Reach

variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}

lemma Cast.map_surjective {A K : Type} [CommRing A] [Field K] [IsDomain A]
    [ValuationRing A] [Algebra A K] [IsFractionRing A K] :
    Function.Surjective (Cast.map (algebraMap A K) : P.Cast a A → _) := by
  intro x
  choose g hg using fun b => Reach.flag A (x.1 b)
  choose h hh using fun i => Reach.wing A (x.2 i)
  exact ⟨(g, h), Prod.ext (funext hg) (funext hh)⟩

lemma Chart.Full.proper {R : Type} [CommRing R] {s : P.Chart a R}
    (h : s.Full) : s.Proper := by
  intro A K _ _ _ _ _ _ f x _
  obtain ⟨y, rfl⟩ := Cast.map_surjective (A := A) x
  exact ⟨y, (h f).symm ▸ Set.mem_univ y, rfl⟩
