module

public import OAI.Yamabe.Monopole.GaugeAlgebra
public import OAI.Yamabe.Monopole.QuaternionBasic

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

namespace GaugeAlgebra

def pr (i : Fin 3) : GaugeAlgebra →L[ℝ] ImaginaryQuaternion :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => ImaginaryQuaternion.ofFun fun a => x (.inl (i, a))
    map_add' := by intros; ext a; rfl
    map_smul' := by intros; ext a; rfl
  }

@[simp] theorem pr_apply (i : Fin 3) (x : GaugeAlgebra) (a : Fin 3) :
    pr i x a = x (.inl (i, a)) := rfl

theorem ext_pr {x y : GaugeAlgebra} (h : ∀ i, pr i x = pr i y) (h' : last x = last y) :
    x = y := by
  ext a; rcases a with ⟨i,a⟩ | ⟨⟩
  · exact congrArg (fun z : ImaginaryQuaternion => z a) (h i)
  · exact h'

def mk (u : Fin 3 → ImaginaryQuaternion) (r : ℝ) : GaugeAlgebra :=
  ofFun <| Sum.elim (fun p => u p.1 p.2) (fun _ => r)

@[simp] theorem mk_inl (u : Fin 3 → ImaginaryQuaternion) (r : ℝ) (p : Fin 3 × Fin 3) :
    mk u r (.inl p) = u p.1 p.2 := rfl
@[simp] theorem mk_inr (u : Fin 3 → ImaginaryQuaternion) (r : ℝ) (a : Unit) :
    mk u r (.inr a) = r := rfl
@[simp] theorem pr_mk (u : Fin 3 → ImaginaryQuaternion) (r : ℝ) (i : Fin 3) :
    pr i (mk u r) = u i := rfl
@[simp] theorem last_mk (u : Fin 3 → ImaginaryQuaternion) (r : ℝ) :
    last (mk u r) = r := rfl

@[simp] theorem mk_pr_last (x : GaugeAlgebra) :
    mk (fun i => pr i x) (last x) = x := ext_pr (fun _ => rfl) rfl

def equiv : GaugeAlgebra ≃L[ℝ] (Fin 3 → ImaginaryQuaternion) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => ((fun i => pr i x), last x)
    invFun := fun p => mk p.1 p.2
    left_inv := mk_pr_last
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

theorem equiv_apply (x : GaugeAlgebra) : equiv x = ((fun i => pr i x), last x) := rfl
theorem equiv_symm_apply (p : (Fin 3 → ImaginaryQuaternion) × ℝ) :
    equiv.symm p = mk p.1 p.2 := rfl

def incl (i : Fin 3) : ImaginaryQuaternion →L[ℝ] GaugeAlgebra :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => mk (fun j => if j = i then u else 0) 0
    map_add' := by
      intros; apply ext_pr
      · intro j; by_cases h : j = i <;> simp [h]
      · simp
    map_smul' := by
      intros; apply ext_pr
      · intro j; by_cases h : j = i <;> simp [h]
      · simp
  }

@[simp] theorem pr_incl (j i : Fin 3) (u : ImaginaryQuaternion) :
    pr j (incl i u) = if j = i then u else 0 := rfl

@[simp] theorem last_incl (i : Fin 3) (u : ImaginaryQuaternion) :
    last (incl i u) = 0 := rfl

@[simp] theorem pr_circle (j : Fin 3) (r : ℝ) : pr j (circle r) = 0 := by
  ext; simp

@[simp] theorem incl_inl (i : Fin 3) (u : ImaginaryQuaternion) (p : Fin 3 × Fin 3) :
    incl i u (.inl p) = if p.1 = i then u p.2 else 0 := by
  rcases p with ⟨j,a⟩
  rw [← pr_apply, pr_incl]; split <;> rfl

@[simp] theorem incl_inr (i : Fin 3) (u : ImaginaryQuaternion) (a : Unit) :
    incl i u (.inr a) = 0 := rfl

@[simp] theorem pr_node (j : Fin 3) (i : Node) (x : GaugeAlgebra) :
    pr j (node i x) = if some j = i then pr j x else 0 := by
  ext a
  split <;> simp_all

@[simp] theorem node_incl (i : Node) (j : Fin 3) (u : ImaginaryQuaternion) :
    node i (incl j u) = if some j = i then incl j u else 0 := by
  apply ext_pr
  · intro k
    by_cases h : k = j <;> split <;> simp_all
  · split <;> simp

theorem incl_pr (i : Fin 3) (x : GaugeAlgebra) :
    incl i (pr i x) = node (some i) x := by
  apply ext_pr
  · intro j; by_cases h : j = i <;> simp [h]
  · simp

open scoped RealInnerProductSpace

theorem inner_factors (x y : GaugeAlgebra) :
    ⟪x, y⟫ = (∑ i, ⟪pr i x, pr i y⟫) + last x * last y := by
  rw [inner_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [ImaginaryQuaternion.inner_def, last_def]

@[simp] theorem inner_incl_left (i : Fin 3) (u : ImaginaryQuaternion) (x : GaugeAlgebra) :
    ⟪incl i u, x⟫ = ⟪u, pr i x⟫ := by
  rw [inner_factors, Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

@[simp] theorem inner_incl_right (i : Fin 3) (u : ImaginaryQuaternion) (x : GaugeAlgebra) :
    ⟪x, incl i u⟫ = ⟪pr i x, u⟫ := by
  rw [real_inner_comm, inner_incl_left, real_inner_comm]

@[simp] theorem norm_incl (i : Fin 3) (u : ImaginaryQuaternion) : ‖incl i u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, inner_incl_left, pr_incl, ite_eq_left rfl,
    ← norm_eq_sqrt_real_inner]

theorem norm_pr_le (i : Fin 3) (x : GaugeAlgebra) : ‖pr i x‖ ≤ ‖x‖ := by
  rw [← norm_incl i, incl_pr]
  exact norm_node_le _ _

theorem basis_inl (i a : Fin 3) : basis (.inl (i, a)) = incl i (ImaginaryQuaternion.basis a) := by
  ext b
  rcases b with ⟨j,b⟩ | ⟨⟩
  · by_cases h : j = i <;> simp [h]
  · simp

theorem basis_inr (a : Unit) : basis (.inr a) = circle 1 := by
  cases a; rw [circle_def, one_smul]

end GaugeAlgebra

end Yamabe.Monopole

end

end

end OAI
