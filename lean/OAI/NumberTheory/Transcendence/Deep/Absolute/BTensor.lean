module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Tensor
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Tate

/-! Limit over filtration quotients commutes with finite-dimensional tensor factor. -/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [FontaineBase p R]
  {M : Type*} [AddCommGroup M] [Module ℚ_[p] M]


lemma tensorProj_ext {x y : BPos p R ⊗[ℚ_[p]] M}
    (e : ∀ n, tensorCoeff (BPos.proj n) x = tensorCoeff (BPos.proj n) y) : x = y := by
  let b := Module.Free.chooseBasis ℚ_[p] M
  refine (b.baseChange _).repr.injective (Finsupp.ext fun i => BPos.proj_ext fun n => ?_)
  rw [← repr_tensorCoeff, ← repr_tensorCoeff, e]

lemma tensorProj_limit [Module.Finite ℚ_[p] M]
    (x : ∀ n : ℕ, BT p R n ⊗[ℚ_[p]] M)
    (h : ∀ (n m : ℕ) (e : (m : ℕ∞) ≤ n), tensorCoeff (BT.lower e) (x n) = x m) :
    ∃ y : BPos p R ⊗[ℚ_[p]] M, ∀ n, tensorCoeff (BPos.proj n) y = x n := by
  let b := Module.Free.chooseBasis ℚ_[p] M
  choose a ha using fun i => BPos.proj_limit
    (fun n => (b.baseChange _).repr (x n) i)
    (fun _ => by rw [← repr_tensorCoeff, h])
  refine ⟨(b.baseChange _).equivFun.symm a, fun n =>
    (b.baseChange _).repr.injective (Finsupp.ext fun i => ?_)⟩
  rw [repr_tensorCoeff]
  simp [ha]


lemma tensorProj_fil [Module.Finite ℚ_[p] M]
    (e : Cyclo p R) (n : ℕ) (x : BPos p R ⊗[ℚ_[p]] M) :
    tensorCoeff (BPos.proj n) x = 0 ↔ ∃ y, x = (BPos.t e ^ n) • y := by
  constructor
  · intro h
    let b := Module.Free.chooseBasis ℚ_[p] M
    choose a ha using fun i =>
      (BPos.mem_fil_t e n ((b.baseChange _).repr x i)).mp
        ((BPos.proj_zero n _).mp (by rw [← repr_tensorCoeff, h]; simp))
    refine ⟨(b.baseChange _).equivFun.symm a,
      (b.baseChange _).equivFun.injective ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply]
    exact funext ha
  · rintro ⟨y,rfl⟩
    rw [tensorCoeff_smul, (BPos.proj_zero n _).mpr ((BPos.mem_fil_t e n _).mpr dvd_rfl),
      zero_smul]

end OAI.NumberTheory.Transcendence.Deep
