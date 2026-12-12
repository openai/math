module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period
public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Evaluation
import OAI.NumberTheory.Transcendence.LinearAlgebra.BCCancel

/-!
# Frames from the period evaluation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Module Matrix AlgebraicGeometry Cell

lemma FormsBasis.of_map_bc_field {k K : Type*} [Field k] [Field K]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module K N]
    {ι : Type*} [Fintype ι] {x : ι → M}
    {s : k →+* K} {f : M → N} (hf : IsBC s f) (h : FormsBasis K (fun i => f (x i))) :
    FormsBasis k x := by
  classical
  apply FormsBasis.of_bijective_linearCombination
  apply hf.bijective_of_bc
  exact ((Pi.basisFun k ι).formsBasis.bc_iff
    (hf.linearMap.comp (Fintype.linearCombination k x))).mpr (h.congr fun i => by
      simp [Fintype.linearCombination_apply])

namespace MumfordTate.Example.Choice

open Groups

variable {k ι : Type} [Field k] [Fintype ι]
    {s : k →+* ℂ} {marks : ι → kˣ} (L : Choice s marks)

lemma cast_basis (j) :
    (cell marks).castB (Sp.pt s) 1 ℚ ℂ (L.basis ℚ j) = L.basis ℂ j := by
  classical
  apply (L.evalEquiv ℂ).injective
  ext i
  rw [evalEquiv_apply, evalEquiv_apply]
  refine (L.eval_post (algebraMap ℚ ℂ).toAddMonoidHom i (L.basis ℚ j)).trans ?_
  simp [eval_basis]

variable [DecidableEq ι]

/-- Period test, constructing frames from a candidate de Rham basis. -/
lemma frames_of_period [Frames.PeriodBC]
    (d : Option ι → (cell marks).HD 1)
    (hd : ∀ i j, L.eval j ((cell marks).period s 1 (d i)) = (system L.logs).P i j) :
    ∃ r : (cell marks).Frames s 1 (Option ι),
      r.b = L.basis ℚ ∧ (∀ i, r.d i = d i) ∧ glDual r.period = (system L.logs).P := by
  let q := glDual (system L.logs).P
  let d' i := (cell marks).period s 1 (d i)
  have he : Expresses (q⁻¹).val d' (L.basis ℂ) := by
    rw [Expresses.basis_iff]
    ext i j
    change (system L.logs).P j i = (L.basis ℂ).repr ((cell marks).period s 1 (d j)) i
    rw [basis_repr, hd]
  have hb := he.formsBasis (L.basis ℂ).formsBasis
  obtain ⟨b, rfl⟩ := FormsBasis.of_map_bc_field (x := d) (Frames.PeriodBC.bc _ s _) hb
  let r : (cell marks).Frames s 1 (Option ι) := ⟨L.basis ℚ, b⟩
  refine ⟨r, rfl, fun i => rfl, ?_⟩
  have bc : r.bc = L.basis ℂ := funext L.cast_basis
  have hp : r.period = q := by
    rw [Frames.period, bc]
    exact (he.inv.glBetween_eq hb).trans (inv_inv q)
  rw [hp]
  rfl

end MumfordTate.Example.Choice

end OAI.NumberTheory.Transcendence
