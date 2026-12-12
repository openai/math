module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Shadow
import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient
import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod

/-!
# The dual shadow as a subquotient
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Casts

open Matrix Groups

variable {U F T : Type}
  [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
  [Fintype T] [DecidableEq T] {K : IntermediateField ℚ ℂ} {I : Type*}
  {X : RSys K I (U ⊕ F ⊕ T)}

lemma snd {A : GL (U ⊕ F ⊕ T) ℂ} (h : IsFlag A.val) :
    matSnd U (F ⊕ T) ℂ * A.val = h.quot.val * matSnd _ _ _ := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, ← mulVec_mulVec, matSnd_mulVec, matSnd_mulVec]
  exact h.readVec_mulVec _

lemma inr {A : GL (U ⊕ F ⊕ T) ℂ} (h : IsFlag A.val) :
    matInr F T ℂ * (glDual (shadow A)).val = h.quot.val * matInr _ _ _ := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [h.dual_shadow, ← mulVec_mulVec, ← mulVec_mulVec, matInr_mulVec, matInr_mulVec]
  exact (mulVec_elim_right_of_zero h.t _).symm

public theorem shadow_dual_subquotient (h : Casts X) :
    (shadowSys X).dual.Subquotient X := by
  let Y : RSys K I (F ⊕ T) := ⟨h.P.quot, fun i => (h.T i).quot⟩
  have hs : X.IsHom Y (matSnd _ _ _) :=
    ⟨fun σ _ => map_matSnd (σ : ℂ →+* ℂ), by
      rw [(X.dR_eq_iff Y).mpr (snd h.P)]
      exact fun σ _ => map_matSnd (σ : ℂ →+* ℂ),
     fun i => snd (h.T i)⟩
  have hi : (shadowSys X).dual.IsHom Y (matInr _ _ _) :=
    ⟨fun σ _ => map_matInr (σ : ℂ →+* ℂ), by
      rw [((shadowSys X).dual.dR_eq_iff Y).mpr (inr h.P)]
      exact fun σ _ => map_matInr (σ : ℂ →+* ℂ),
     fun i => inr (h.T i)⟩
  exact (RSys.Subquotient.of_mono hi minj_matInr).trans (.of_epi hs msurj_matSnd)

public theorem closed (h : Casts X) {p : RSys.Pred K I} (hp : p.TensorClosed) (hX : p X) :
    p (shadowSys X) := by
  have := hp.dual (hp.subquotient hX h.shadow_dual_subquotient)
  rwa [RSys.dual_dual] at this

end OAI.NumberTheory.Transcendence.MumfordTate.M.Casts
