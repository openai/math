module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Chart
import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Casting
import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Reach
import OAI.NumberTheory.Langlands.LatticeModifications.Sluice

/-!
# The full polynomial chart
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile

set_option autoImplicit false

open Mosaic Module

variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open Auditorium Sluice Submodule

theorem span_diagonal (g : Mat n A) (h : Done Finset.univ g) (s : Set (Fin n)) :
    span A (staff g '' s) = span A (staff 1 '' s) := by
  have e (i) : staff g i = g.val i i • staff (1 : Mat n A) i := by
    ext j
    rw [staff_apply, staff_apply]
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, h i (Finset.mem_univ _) j hj]
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    rw [e]
    exact smul_mem _ _ (subset_span ⟨i, hi, rfl⟩)
  apply span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  have hv : (g.inv * g.val) i i = 1 := by rw [g.inv_val, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hj => by rw [h i (Finset.mem_univ _) j hj, mul_zero])] at hv
  have h' := smul_mem (span A (staff g '' s)) (g.inv i i)
    (subset_span ⟨i, hi, rfl⟩)
  rw [e, smul_smul, hv, one_smul] at h'
  exact h'

lemma Pose.cast_of_diagonal (l : a.Levels) (p : P.Pose a A)
    (h : ∀ b, Done Finset.univ (p.1 b)) (h' : ∀ i, Done Finset.univ (p.2 i)) :
    Pose.cast l p = Pose.cast l (1 : P.Pose a A) := by
  apply Cast.ext
  · exact fun b v => span_diagonal _ (h b) _
  · exact fun i => span_diagonal _ (h' i) _

open Sluice Matrix

namespace Bare

abbrev paddle (n : ℕ) := (has_paddle (Finset.univ : Finset (Fin n))).some

variable (P a) in
abbrev Slots := (a.Block × (paddle n).I) ⊕ (Σ i : P.Aux, (paddle (P.dim i + 1)).I)

def leader (x : Slots P a → A) : P.Pose a A :=
  (fun b => (paddle n).poly (fun j => x (.inl (b, j))),
   fun i => (paddle _).poly (fun j => x (.inr ⟨i, j⟩)))

lemma map_leader (f : A →+* B) (x : Slots P a → A) :
    Pose.map f (leader x) = leader (f ∘ x) :=
  Prod.ext (funext fun _ => (paddle _).natural f _) (funext fun _ => (paddle _).natural f _)

def chart (l : a.Levels) : P.Chart a ℤ where
  levels := l
  I := Slots P a
  fin := inferInstance
  poly := (leader MvPolynomial.X)⁻¹

lemma pose (l : a.Levels) (f : ℤ →+* A) (x : Slots P a → A) :
    (chart l).pose f x = (leader x)⁻¹ := by
  let e := MvPolynomial.eval₂Hom f x
  have he : e ∘ MvPolynomial.X = x := funext fun i => by simp [e]
  change Pose.map e (leader MvPolynomial.X)⁻¹ = _
  rw [map_inv, map_leader, he]

lemma full (l : a.Levels) : (chart (P:=P) l).Full := by
  intro A _ _ f
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨p, rfl⟩ := Pose.cast_surjective_local l x
  choose v hv using fun b => (paddle n).full (p.1 b)
  choose w hw using fun i => (paddle _).full (p.2 i)
  let x : Slots P a → A := Sum.elim (fun j => v j.1 j.2) (fun j => w j.1 j.2)
  refine ⟨x, ?_⟩
  have h : Pose.cast l (leader x * p) = Pose.cast l (1 : P.Pose a A) :=
    Pose.cast_of_diagonal _ _ hv hw
  refine (congrArg (Pose.cast l) (pose l f x)).trans ?_
  conv_lhs =>
    rw [← mul_one (leader x)⁻¹, Pose.cast_mul, ← h, ← Pose.cast_mul, inv_mul_cancel_left]

end Bare

public lemma has_chart (P : Profile n E) (a : Mosaic P.word) :
    ∃ s : P.Chart a ℤ, s.Full ∧ s.Proper := by
  let l : a.Levels := a.nonempty_levels.some
  exact ⟨Bare.chart l, Bare.full l, Chart.Full.proper (Bare.full l)⟩
