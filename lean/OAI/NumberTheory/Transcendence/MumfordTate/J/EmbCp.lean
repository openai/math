module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Local
import OAI.NumberTheory.Transcendence.Deep.Fontaine.Embed

/-! # A complex embedding for J -/

noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.J
open Arith.Local

variable (p : Nat.Primes)

private lemma exists_embCp :
    ∃ i : ℂ_[p] →+* ℂ, ∀ x : Qpbar p, i (algebraMap (Qpbar p) _ x) = stdEmbBar p x := by
  obtain ⟨i, _, hi⟩ := (Deep.Room.std p.val).extend
    (algebraMap ℚ_[p] ℂ_[p]) (Deep.PA.cardCp p.val)
  let := (stdEmb p.val).toAlgebra
  let := (i.comp (algebraMap (Qpbar p) _)).toAlgebra
  let : IsScalarTower ℚ_[p] (Qpbar p) ℂ := .of_algebraMap_eq fun x => by
    change stdEmb _ x = i _
    rw [← hi, ← IsScalarTower.algebraMap_apply]
  let j : Qpbar p →ₐ[ℚ_[p]] ℂ := {stdEmbBar p with commutes' := stdEmbBar_algebraMap p}
  let g := j.restrictNormal' (Qpbar p)
  refine ⟨i.comp (MulSemiringAction.toRingHom _ _ g), fun x => ?_⟩
  change i (g • _) = _
  rw [← algebraMap_gqp_apply]
  exact j.restrictNormal_commutes (Qpbar p) x

public section

def embCp : ℂ_[p] →+* ℂ := (exists_embCp p).choose

lemma embCp_apply (x : Qpbar p) :
    embCp p (algebraMap (Qpbar p) _ x) = stdEmbBar p x :=
  (exists_embCp p).choose_spec x

lemma embCp_algebraMap (x : ℚ_[p]) :
    embCp p (algebraMap ℚ_[p] _ x) = stdEmb p.val x := by
  rw [IsScalarTower.algebraMap_apply _ (Qpbar p), embCp_apply, stdEmbBar_algebraMap]

end
end OAI.NumberTheory.Transcendence.MumfordTate.J
