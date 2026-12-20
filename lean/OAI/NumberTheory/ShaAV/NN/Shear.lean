module

public import OAI.NumberTheory.ShaAV.Smooth.SystemInf
public import OAI.NumberTheory.ShaAV.NN.Space
public import OAI.NumberTheory.ShaAV.NN.Line

/-!
# Shearing parameter charts

We can arrange that a given line in parameter space becomes the
distinguished coordinate axis, while preserving the recursion.
-/

public section
set_option autoImplicit false

namespace SAV.NN

open MvPowerSeries

theorem shear [SmoothKit] {A : AV} (p : A.Params) {c : ℕ}
    (r : Rec (axes _ ℂ) (space (p.arc 0).coord) c)
    (z : Fin A.g) (a : Fin A.g → ℂ) (ha : ∀ i, a i ∈ (⊥ : Subfield ℂ)) (hz : a z = 1) :
    ∃ q : A.Params,
      (∀ F, p.Defined F → q.Defined F) ∧
      Rec (axes _ ℂ) (space (q.arc 0).coord) c ∧
      axis z ∘ (q.arc 0).coord = line a ∘ (p.arc 0).coord := by
  let b (i : Fin A.g) := a i - axisDir z i
  have bz : b z = 0 := by simp [b, hz, axisDir]
  let q : A.Params := {
    mat i j := p.mat i j - b i * p.mat z j
    center i := by
      simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, p.center]
      simp
    sep := by
      intro v hv h
      simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
      have hz' : ∑ j, p.mat z j * v j = 0 := by simpa [bz] using h z
      exact p.sep v hv (fun i => by simpa [hz'] using h i)
  }
  have hdef (F : IntermediateField ℚ ℂ) (hp : p.Defined F) : q.Defined F := by
    intro i j
    refine F.sub_mem (hp i j) (F.mul_mem (F.sub_mem ?_ ?_) (hp z j))
    · exact (show (⊥ : Subfield ℂ) ≤ F.toSubfield from bot_le) (ha i)
    · rw [axisDir]
      split
      · exact F.one_mem
      · exact F.zero_mem

  let v (i : Fin A.g) := X i + b i • (X z : MvPowerSeries _ ℂ)
  have hv : HasSubst v := hasSubst_of_constantCoeff_zero (fun i => by simp [v])
  let φ := substAlgHom (R := ℂ) hv
  have hvz : v z = X z := by simp [v, bz]
  have hφ (i : Fin A.g) : φ (X i) = v i := substAlgHom_X _ _
  have harc : q.arc 0 = (p.arc 0).map φ := by
    apply q.ext_inf q.reg_zero (q.arc_base _) (by simp)
    intro i
    rw [q.evalInf_arc_zero]
    let ξ := (p.arc 0).map φ
    have he : q.evalInf ξ i = p.evalInf ξ i - b i • p.evalInf ξ z := by
      simp only [AV.Params.evalInf, q, map_sub, map_mul, sub_mul, mul_assoc,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Algebra.smul_def]
    rw [he, p.evalInf_map, p.evalInf_map, p.evalInf_arc_zero, p.evalInf_arc_zero,
      hφ, hφ, hvz]
    exact (add_sub_cancel_right _ _).symm
  have hc : (q.arc 0).coord = φ ∘ (p.arc 0).coord := by rw [harc]; rfl

  refine ⟨q, hdef, ?_, ?_⟩
  · rw [hc]
    apply r.map
    apply le_antisymm
    · rw [axes, map_space, space_le]
      rintro (_ | i)
      · change φ 1 ∈ _
        rw [map_one]
        exact one_mem_axes
      · change φ (X i) ∈ _
        rw [hφ]
        exact Submodule.add_mem _ (X_mem_axes _) (Submodule.smul_mem _ _ (X_mem_axes _))
    · refine axes_le ⟨1, one_mem_axes, map_one φ⟩ ?_
      intro i
      refine ⟨X i - b i • X z, Submodule.sub_mem _ (X_mem_axes _)
        (Submodule.smul_mem _ _ (X_mem_axes _)), ?_⟩
      change φ _ = _
      rw [map_sub, map_smul, hφ, hφ, hvz]
      exact add_sub_cancel_right _ _
  · rw [hc]
    have he : (fun i => axis z (v i)) = fun i => a i • PowerSeries.X := by
      funext i
      change line (axisDir z) (X i + b i • X z) = _
      have : axisDir z z = (1 : ℂ) := by simp [axisDir]
      rw [map_add, map_smul, line_X, line_X, this, one_smul, ← add_smul]
      simp [b]
    funext j
    change axis z (substAlgHom hv _) = line a _
    rw [axis, line, substAlgHom_comp_substAlgHom_apply, line, substAlgHom_apply,
      substAlgHom_apply]
    exact congrArg (fun m => subst m ((p.arc 0).coord j)) he

end SAV.NN
