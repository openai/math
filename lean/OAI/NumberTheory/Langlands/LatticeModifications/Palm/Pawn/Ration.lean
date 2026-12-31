module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Tied

/-!
# Paths taken through the vertical price catalogs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

open Supply Emission PIT XP Keel Lab DG Probe

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} (P : Pawn x U F m p)

lemma ration_label (j) (u : Fee) :
    P.ration j (u.label F) = (P.Q j).ledger.label u.width (P.ρ j u.yaw) := rfl

lemma route (j z) : (P.stencil j).route z = P.path j (P.sweep.route z) := by
  have mat : (P.stencil j).mat = (P.ration j).comp P.sweep.mat := by
    let := Fintype.ofFinite P.Ray
    refine LinearMap.ext fun x => ?_
    rw [← Euler.sum_smul_axis x]
    simp
    rfl
  rw [Stencil.route_apply, Stencil.route_apply, mat]
  simp only [stencil, sweep, Fee.stencil, map_zero, sub_zero]
  have := Route.ofRat_comp (P.ration j) P.sweep.mat
  exact congrArg (fun r => r z) this

namespace Fits

variable {P} (h : P.Fits b n)
include h

lemma pos : 0 < P.a := h.t.choose_spec.lit.pos

lemma face : F.Nonempty := h.t.choose_spec.age.nonempty

lemma unary : ∃ r, F.slots = {r} := h.t.choose_spec.lit.unary

lemma covers : P.sweep.Covers (wedge F P.a).cone := fan_covers h.face h.pos

lemma safe (j) : (P.path j).Safe (wedge F P.a).cone (P.Q j).cone := by
  refine Route.safe_ofRat _ fun x hx => ?_
  rw [← Fee.label_atLabel F x, ration_label]
  exact (h.fits j).ledger.live_nn ((h.aim j).live
    (Live.larger (Fee.live_atLabel h.face h.pos hx) h.wider.le))

end Fits

end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn
