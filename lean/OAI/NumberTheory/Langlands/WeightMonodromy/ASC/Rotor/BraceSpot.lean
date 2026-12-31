module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Brace
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Spot
import OAI.NumberTheory.Langlands.BTMetric

/-! Away from patches, windows don't change (`Spot` criterion). -/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith

variable {R : Arith} {ι : Type} [Fintype ι] {p : ι → R.Place} {v : R.Place}
variable (hp : Distinct p) (hv : ∀ i, v.Coprime (p i))
include hp hv

section

variable {A : R.Bundle}

private theorem patch_one (x y : ∀ i, (p i).Lat A)
    (h : x ≤ y) (i : ι) (hxy : ∀ j ≠ i, x j = y j) :
    Spot v (A.patch p x Finset.univ) (A.patch p y Finset.univ) := by
  classical
  apply Spot.of_near (hp.patch_mono A h) _ (hv i)
  let S := Finset.univ.erase i
  have e : A.patch p x S = A.patch p y S := by
    refine A.patch_eq (fun _ _ _ _ h => hp h) (A.patch_edges p y) ?_ ?_
    · simp
    · intro j hj
      rw [A.patch_singleton, hxy j (Finset.mem_erase.mp hj).1]
  have g : Finset.univ = insert i S := (Finset.insert_erase (Finset.mem_univ i)).symm
  rw [g]
  apply (A.patch_insert p x S i).symm.trans
  rw [e]
  exact A.patch_insert p y S i

theorem Distinct.patch_spot {x y : ∀ i, (p i).Lat A} (h : x ≤ y) :
    Spot v (A.patch p x Finset.univ) (A.patch p y Finset.univ) := by
  classical
  let z (S : Finset ι) (i : ι) := if i ∈ S then y i else x i
  have step (S : Finset ι) : Spot v (A.patch p x Finset.univ) (A.patch p (z S) Finset.univ) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [show z ∅ = x from funext (by simp [z])]
      exact .refl ..
    | @insert i S hS ih =>
      refine ih.trans (patch_one hp hv _ _ ?_ i ?_)
      · intro j
        by_cases hji : j = i
        · simpa [z, hji, hS] using h j
        · simp [z, hji]
      · intro j hji
        simp [z, hji]
  simpa only [show z Finset.univ = y from funext (by simp [z])] using step Finset.univ

end

variable [LMS.CompletionTheory.{0}] [FormComplete R] {A : Row R.B}

theorem Distinct.brace_spot {x y : ∀ i, (p i).system A} (h : x ≤ y) :
    Spot v (brace p A x) (brace p A y) := by
  rw [← inf_eq_left.mpr h]
  refine (pts_dense p A).induction_on₂ ?_ (fun a b => ?_) x y
  · refine Spot.closed _ ?_ ((hp.brace_cont A).comp continuous_snd)
    refine (hp.brace_cont A).comp (continuous_pi (fun i => ?_))
    let : TopologicalLattice ((p i).system A) := BTMetric.topologicalLattice _
    exact ((continuous_apply i).comp continuous_fst).inf
      ((continuous_apply i).comp continuous_snd)
  · have e : (fun i => (a i).pt) ⊓ (fun i => (b i).pt) =
        (fun i => ((a ⊓ b) i).pt) := funext fun i => (Place.Lat.pt_inf (a i) (b i)).symm
    rw [e, hp.brace_pt, hp.brace_pt]
    exact hp.patch_spot hv inf_le_right

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
