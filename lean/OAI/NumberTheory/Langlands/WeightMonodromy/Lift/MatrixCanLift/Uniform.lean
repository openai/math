module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.API
public import OAI.ArithmeticGeometry.Langlands.ZpMatRep
public import OAI.NumberTheory.Langlands.GaloisMap

/-!
# Conjugacy and interpolation

The interpolation property for matrices is preserved under linear maps of
matrices. In particular it is uniform in choices of lifts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]

variable {ι κ : Type} {w c : ℕ}

lemma MatrixCanLift.linear {A : inertia p → Matrix ι ι ℤ_[p]} (h : MatrixCanLift A w c)
    (L : Matrix ι ι ℤ_[p] →ₗ[ℤ_[p]] Matrix κ κ ℤ_[p]) :
    MatrixCanLift (fun g => L (A g)) w c :=
  fun _ _ f => h _ (fun i => (f i).comp L)

lemma MatrixCanLift.uniform {K : Type} [Field K] [Fintype ι] [DecidableEq ι]
    {M : ZpMatRep p (AbsGal K) ι} {i j : ClosureHom K ℚ_[p]}
    (h : MatrixCanLift (fun g : inertia p => M (i.galMap g)) w c)
    (e : i.base = j.base) :
    MatrixCanLift (fun g : inertia p => M (j.galMap g)) w c := by
  obtain ⟨σ, rfl⟩ := ClosureHom.exists_auto i j e
  simp only [ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply, map_mul]
  exact h.linear ((LinearMap.mulRight _ (M σ)).comp (LinearMap.mulLeft _ (M σ⁻¹)))

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
