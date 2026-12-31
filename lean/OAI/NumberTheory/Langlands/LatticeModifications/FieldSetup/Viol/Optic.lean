module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Viol
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ScenePath
import OAI.NumberTheory.Langlands.StepRegular

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Viol

open ArithmeticGeometry.Langlands

open Digit Matrix
local notation "mg" => GeneralLinearGroup.map

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {e : S.E →+* CpUnram p}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : S.Viol ι}

lemma optic {P : PlaceTower} (hl : l.τ = P.cast S.split l.v)
    (he : l.Compatible e) (X : P.Lens S.split l.v) (g : GL ι S.E) :
    mg X.fr.toRingHom (mg (algebraMap _ _) g) =
      mg (coeffMap e) g := by
  have : e = X.nr.toRingHom.comp (algebraMap _ _) := by
    ext x
    apply (CpUnram.theta p).injective
    change CpUnram.theta p (e x) = _
    rw [he, hl]
    exact (X.theta x).symm
  rw [this]
  ext
  rfl

lemma frame_step (h : b.Step) : Langlands.Step (b.frame e) := by
  refine (StepOn.mem_Ioc b.lo b.hi).split ?_ ?_
  · rw [Set.univ_inter]
    refine (h.1.pair h.2).of_fiber ?_
    intro u hu v hv e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    rw [frame, frame, ite_eq_left hu, ite_eq_left hv, e₁, e₂]
  · refine (StepOn.const 1).congr fun u hu => ?_
    rw [frame, ite_eq_right hu.2]

lemma traj_step (h : b.Step) : StepOn (b.traj e).M (slit p) := by
  let n := after p b.lo
  let I := n '' slit p
  have hn := step_after p b.lo
  have : Fintype I := hn.finite_image.fintype
  have hf : StepOn (fun u (j : I) => b.frame e (u + j.val * (logP p : ℝ))) (slit p) :=
    .pi fun _ => (frame_step h).comp_add_const _ (fun _ _ => trivial)
  refine (hn.pair hf).of_fiber ?_
  intro u hu v hv e
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  simp only [traj, ← e₁]
  exact congrArg _ (congrFun e₂ ⟨_, u, hu, rfl⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Viol
