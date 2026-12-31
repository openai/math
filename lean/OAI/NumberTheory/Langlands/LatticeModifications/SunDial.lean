module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.FaceLab
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sunburst
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial

/-!
# Bare wheel rulers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply PIT Probe Filter

namespace Emission.Years.Floatwheel

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {x : Years K T} {p : x.Buttons} {s : ℕ → ℕ} {m : T.Records} {σ : Type} [Finite σ] {L : Daylot σ}

def ruler (z : x.Floatwheel p m L) :
    Ruler (x.machine m) Idle (Line ℚ (L.degree)) :=
  Forge.Wheel.ruler z fun a => (L.ray a).path

theorem Ready.calibrated [Forge.DialLaw] {U : UFrame I} {F : Face}
    {d : Deck U} {z : x.Floatwheel p m L}
    (r : z.Ready U F) (h : x.Age U p s d F m) :
    z.ruler.Calibrated (x.edict m U F) (L.stencil F) := by
  rw [← stencil_spokes (x := x) (U := U) (m := m)]
  exact Forge.DialLaw.calibrated r h.basic

end Emission.Years.Floatwheel

namespace Supply.Face


variable (A F : Face)

lemma extend_axis (a : A) :
    A.extend (Euler.axis a) = A.rays a := by
  funext c
  rw [extend_apply, Euler.axis_eq_single,rays,Pi.single_apply]
  by_cases h : c = a
  · subst c; simp
  · rw [ite_eq_right h]
    split
    · rw [Pi.single_eq_of_ne fun e => h (congrArg Subtype.val e)]
    · rfl

lemma window_mat : (A.window F).mat = A.extendTo F := by
  refine Euler.linearMap_ext fun a => ?_
  rw [Lab.Stencil.mat_axis]
  change F.pack (A.rays a) = F.pack (A.extend (Euler.axis a))
  rw [extend_axis]

lemma window_route : (A.window F).route = A.route F := by
  refine Lab.Route.ext fun z => ?_
  rw [Lab.Stencil.route_apply,window_mat,rx_extendTo,cx_extendTo,route_apply]
  simp [window]

lemma window_covers : (A.window A).Covers A.cone := by
  intro z hz
  refine ⟨z,hz,?_⟩
  rw [window_route, route_self]
  rfl

end Supply.Face

end OAI.NumberTheory.Langlands.LatticeModifications
