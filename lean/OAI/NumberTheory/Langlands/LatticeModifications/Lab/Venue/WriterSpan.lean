module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Sign
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler
import OAI.NumberTheory.Langlands.Euler.Limit

/-! # Writer span -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

private lemma combine {I X : Type} [Fintype I] (R : Submodule ℂ (X → ℂ))
    (f : (I → ℂ) →ₗ[ℂ] ℂ) (g : X → I → ℂ) (h : ∀ i, (fun x => g x i) ∈ R) :
    (fun x => f (g x)) ∈ R := by
  classical
  let b (i : I) : I → ℂ := fun j => if i = j then 1 else 0
  have e : (fun x => f (g x)) = ∑ i, f (b i) • (fun x => g x i) := by
    funext x
    have t : ∑ i, g x i • b i = g x := by
      ext j
      simp [Finset.sum_apply,b]
    calc
      f (g x) = ∑ i, g x i • f (b i) := by simp only [← map_smul,← map_sum,t]
      _ = _ := by simp [Finset.sum_apply,mul_comm]
  exact e.symm ▸ R.sum_mem (fun i _ => R.smul_mem _ (h i))

lemma Staffed.writer_mem {ι : Type} {L : Lab ι} {V : Venue L}
    (v : V.Staffed) (R : Submodule ℂ (V.C.Obj → ℂ))
    (h : ∀ z ∈ L.tube, (V.P.price z).Z ∈ R)
    (a : Writer ι) : (fun X => a (V.P.χ X)) ∈ R := by
  let := v.finite
  obtain ⟨s,g,e⟩ := L.determining_neg_tube.reconstruct v.degree
  let f X (i : s) := MvPolynomial.eval i.val.val (V.P.χ X)
  have ok (i : s) : (fun X => f X i) ∈ R := by
    have z : -i.val.val ∈ L.tube := i.val.property
    have t : (V.P.price _).Z = (fun X => f X i) := funext fun X => by
      rw [v.bench.charge z,neg_neg]
    exact t ▸ h _ z
  have t : (fun X => a (V.P.χ X)) = (fun X => (a.comp g) (f X)) := by
    funext X
    exact congrArg a (e _ (v.bench.degree X)).symm
  exact t.symm ▸ combine R (a.comp g) f ok

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
