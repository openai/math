module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Deform.Frame.Adm
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.PureAPI.Pure
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Deform.SplitPort
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Deform.Push
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Purifying a chart
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

namespace Deform

open ActionA Wk Kronecker

variable {A H : Ac.{0}} [Tensor A] {T : ActionA H A} {ι : Type}

variable [Abel H] [Measured H] [Abel A] [Measured A]
variable {D : Ac.{0}} [Abel D] [Measured D] {U : ActionA D A}

private theorem Frame.of_push [Fintype ι] (c : Frame ι T)
    (I : Wk T U) (sc : (af I).Scales 1) :
    (c.push I sc.exact).Admitted → c.Admitted := by
  have m : (c.push I sc.exact).mass = c.mass :=
    congrArg₂ _ (sc.len_eq _) (sc.len_eq _)
  have r : (c.push I sc.exact).rk = c.rk := by
    funext B
    dsimp only [rk, push]
    rw [pencil_post, pencil_post]
    exact congrArg₂ _ (congrArg₂ _ (sc.rk_eq _) (sc.rk_eq _)) (sc.rk_eq _)
  rw [Admitted, m, r]; exact id

variable [Law.PortCriterion] [PureAPI] [TensorMeasured A]

theorem Chart.admitted_pure {n : ℕ} (join : Law.JoinPrinciple A)
    (real : T.IsRealizable) (c : Chart (Fin n) T)
    (hp : c.Pure) (hP : Strong c.P) (hR : Strong c.R) :
    c.toFrame.Admitted := by
  let p : ModTrans (Wk.mod _ hR) (Wk.mod _ hP) :=
    ⟨⟨app c.p, nat c.p⟩, over c.p⟩
  obtain ⟨B, _, _, V, I, s, re, sc, h⟩ := PureAPI.split join real p hp
  let c' := c.push (ofMod I) sc.exact
  let s' : Mor c'.P c'.R := Wk.mk s.app s.natural s.natural_move
  exact Frame.of_push _ _ sc (c'.admitted_split re s' (Wk.ext h))

end Deform
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
