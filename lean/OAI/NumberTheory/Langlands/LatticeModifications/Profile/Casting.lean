module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Cast
import OAI.NumberTheory.Langlands.FlagPoint.Adapted
import OAI.NumberTheory.Langlands.HasRank.Spanning
import OAI.NumberTheory.Langlands.QuotientPoint.Kernel

/-!
# Realizing flags by poses
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile

set_option autoImplicit false

open Mosaic Module

variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

namespace Auditorium

lemma staff_surjective : Function.Surjective (staff : Mat n A → _) := by
  intro b
  obtain ⟨g, hg⟩ := Columns.lin.surjective b.equivFun.symm
  refine ⟨g, ?_⟩
  rw [staff, hg]
  ext : 1
  simp [Pi.single_apply]

open Submodule

def Unrestricted (A : Type) [CommRing A] : Prop :=
  ∀ {M I : Type} [AddCommGroup M] [Module A M] [Finite I],
    HasRank A M (Nat.card I) → Nonempty (Basis I A M)

lemma Unrestricted.of_free (fr : ∀ (M : Type) [AddCommGroup M] [Module A M],
    ∀ r, HasRank A M r → Module.Free A M) : Unrestricted A := by
  intro M I _ _ _ h
  cases subsingleton_or_nontrivial A
  · have := Module.subsingleton A M
    obtain ⟨b, _⟩ := h.basis_of_spanning (v := 0) (Subsingleton.elim ..)
    exact ⟨b⟩
  · have := fr M _ h
    have := h.finite
    exact ⟨(finBasis A M).reindex (Finite.equivFinOfCardEq h.finrank.symm).symm⟩

lemma Unrestricted.main (h : Unrestricted A) {m : ℕ} {w : Fin m → ℕ}
    (l : FlagShape.Level w (Fin n))
    (x : FlagPoint A (Fin n → A) w) :
    ∃ g, FlagPoint.split (staff g) l = x := by
  obtain ⟨b, hb⟩ := x.exists_split l (fun i => h (by
    rw [Nat.card_eq_fintype_card, l.card]; exact (x.grade i).hasRank))
  obtain ⟨g, rfl⟩ := staff_surjective b
  exact ⟨g, hb⟩

lemma Unrestricted.side (h : Unrestricted A)
    (x : QuotientPoint A (Fin (n+1) → A) 1) :
    ∃ g, wing (staff g) = x := by
  have ha := HasRank.pi A (Fin (n+1))
  obtain ⟨b⟩ := h (I := Fin n) (M := x.kernel) (by simpa using x.hasRank_kernel ha)
  obtain ⟨c⟩ := h (I := Fin 1) (M := _ ⧸ x.kernel) (by simpa using x.hasRank)
  obtain ⟨u, hu⟩ := x.kernel.mkQ_surjective (c 0)
  let v : Fin (n+1) → Fin (n+1) → A := Fin.cons u fun i => (b i).val
  have hx : span A (v '' {i | i ≠ 0}) = x.kernel := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      cases i using Fin.cases with
      | zero => exact (hi rfl).elim
      | succ i =>
        rw [show v i.succ = (b i).val by simp [v]]
        exact (b i).property
    · conv_lhs => rw [← map_subtype_top x.kernel, ← b.span_eq, map_span]
      apply span_mono
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i.succ, i.succ_ne_zero, by simp [v]⟩
  let s := span A (Set.range v)
  have hs : x.kernel ≤ s := hx ▸ span_mono (Set.image_subset_range ..)
  have hs' : s.map x.kernel.mkQ = ⊤ := by
    refine top_unique ?_
    rw [← c.span_eq, span_le]
    rintro _ ⟨i, rfl⟩
    rw [Subsingleton.elim i 0]
    exact ⟨u, subset_span ⟨0, rfl⟩, hu⟩
  have hs'' := congrArg (comap x.kernel.mkQ) hs'
  rw [comap_map_eq, ker_mkQ, sup_eq_left.mpr hs, comap_top] at hs''
  obtain ⟨d, hd⟩ := ha.basis_of_spanning hs''
  obtain ⟨g, rfl⟩ := staff_surjective d
  refine ⟨g, QuotientPoint.ext ?_⟩
  change span A (staff g '' _) = _
  rw [funext hd, hx]

lemma Unrestricted.cast (h : Unrestricted A) (l : a.Levels) :
    Function.Surjective (Pose.cast l : P.Pose a A → _) := by
  intro x
  choose g hg using fun b => h.main (l b) (x.1 b)
  choose u hu using fun i => h.side (x.2 i)
  exact ⟨(g, u), Prod.ext (funext hg) (funext hu)⟩

end Auditorium
open Auditorium

lemma Pose.cast_surjective (l : a.Levels) (fr : ∀ (M : Type) [AddCommGroup M] [Module A M],
    ∀ r, HasRank A M r → Module.Free A M) :
    Function.Surjective (Pose.cast l : P.Pose a A → _) :=
  Unrestricted.cast (Unrestricted.of_free fr) l

lemma Pose.cast_surjective_local [IsLocalRing A] (l : a.Levels) :
    Function.Surjective (Pose.cast l : P.Pose a A → _) :=
  Unrestricted.cast (fun h => h.local_basis) l
