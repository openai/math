module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Polydisc
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Shear

/-!
# The disk estimate for sheared matrices

On the unit circle, the parameter can be absorbed into row and column
scalings of absolute value one. The affine-family disk estimate then
bounds the price at zero by the price at one.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat UltrametricAbsoluteValue OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.Presentation.Sail

variable {X : Type} (p q : PP X)

private def sel (j : (portLayout p q).port) : Bool :=
  j.2 ⟨0, PortLayout.zero_mem_tagSites _⟩

private lemma off {I : Type} (b : Bool) (A : Matrix I (legs p q b).port ℂ)
    (i : I) (j : (portLayout p q).port) (hj : sel p q j ≠ b) :
    (A * PortLayout.tagOut (legs p q) b) i j = 0 := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [PortLayout.tagOut, probe_apply, ite_eq_right, mul_zero]
  rintro rfl
  exact hj rfl

private lemma scale {I : Type} (b : Bool) (A : Matrix I (legs p q b).port ℂ)
    (i : I) (j : (portLayout p q).port) (z : ℂ) :
    cond (sel p q j) z 1 * (A * PortLayout.tagOut (legs p q) b) i j =
      cond b z 1 * (A * PortLayout.tagOut (legs p q) b) i j := by
  by_cases h : sel p q j = b
  · rw [h]
  · rw [off _ _ _ _ _ _ h, mul_zero, mul_zero]

/-- The local weight of the sheared family at zero is bounded by its value at one. -/
public lemma shear_zero_le_one [UltrametricAbsoluteValue ℂ] {t : ℝ} (P : NonarchimedeanPrice ℂ t)
    [Finite X] [Nonempty (Rows p q)] (a : Plane) :
    P.ρ ((portLayout p q).scene a _) (vec (matrix p q 0)) ≤
      P.ρ ((portLayout p q).scene a _) (vec (matrix p q 1)) := by
  refine P.disk _ (f := fun z => vec (matrix p q z)) ?_ ?_
  · rintro ⟨i|i|i, j⟩
    · exact ⟨(condRows p * L p q) i j, 0, fun z => by simp [vec, matrix]⟩
    · exact ⟨(condRows q * R p q) i j, 0, fun z => by simp [vec, matrix]⟩
    · exact ⟨_, _, fun _ => rfl⟩
  intro z hz
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  let s (i : Rows p q) := Sum.elim (fun _ => 1)
    (Sum.elim (fun _ => z⁻¹) (fun _ => 1)) i
  let M (x : Rows p q × (portLayout p q).port) := s x.1 * cond (sel p q x.2) z 1
  have e : vec (matrix p q z) = fun x => M x * vec (matrix p q 1) x := by
    funext x
    rcases x with ⟨i|i|i, j⟩
    · change (condRows p * L p q) i j =
        (1 * cond (sel p q j) z 1) * (condRows p * L p q) i j
      rw [one_mul]
      simpa only [Bool.cond_false, one_mul] using (scale p q false (condRows p) i j z).symm
    · change (condRows q * R p q) i j =
        (z⁻¹ * cond (sel p q j) z 1) * (condRows q * R p q) i j
      rw [mul_assoc, scale p q true (condRows q), Bool.cond_true, inv_mul_cancel_left₀ hn]
    · change (out p * L p q) i j + z * (out q * R p q) i j =
        (1 * cond (sel p q j) z 1) * ((out p * L p q) i j + 1 * (out q * R p q) i j)
      simp only [one_mul, mul_add]
      rw [scale p q false (out p), scale p q true (out q), Bool.cond_false,
        Bool.cond_true, one_mul]
  rw [e]
  apply P.mask
  · refine Layout.Pure.mul (Layout.At.pure (s := a) ?_) (Layout.At.pure (s := wall 0) ?_)
    · exact fun _ _ h => congrArg s (h.1 rfl)
    · intro _ _ h
      exact congrArg (fun b => cond b z 1)
        ((h.2 0 rfl).2 ⟨0, PortLayout.zero_mem_tagSites _⟩ rfl)
  · rintro ⟨i, j⟩
    have hs : ν (s i) = 1 := by rcases i with _ | _ | _ <;> simp [s, hz]
    simp only [M, map_mul, hs, one_mul]
    cases sel p q j <;> simp [hz]

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice
