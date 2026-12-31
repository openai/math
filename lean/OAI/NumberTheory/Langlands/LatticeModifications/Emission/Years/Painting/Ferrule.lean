module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Enlarge
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Painting
public import OAI.NumberTheory.Langlands.LatticeModifications.TillLink
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loaded
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Literal

/-!
# Same calibrated ruler across two layouts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT _root_.Filter ArithmeticShtukas.Galley _root_.CategoryTheory DG
open scoped Ac

namespace Years

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type}
  {S : Theme I} {x : Years K S} {U : UFrame I} {a b : x.Layouts}
variable {p : x.Buttons} {s : ℕ → ℕ} {c : Seal.Mode} {F : Face} {m : S.Records}

namespace Painting

open Lab Probe

variable {D ι : Type} (P : x.Painting U F m D ι)

abbrev redress (a : x.Layouts) : (x.resize a).Painting U F m D ι :=
  ⟨P.head,P.orders,P.reader⟩

variable [AddCommGroup D]

theorem redressDoor (z : P.head.eff 0) (w : x.Growth U a b) :
    ((P.redress a).door z).comp ((w.includes F m).seeds P.head.eff) =
      ((w.includes F m).seeds F.plainHead.eff).comp ((P.redress b).door z) := by
  unfold Hedge.Includes.seeds door
  rw [Graph.Map.box_comp, Graph.Map.box_comp]
  rfl

theorem ferrule (w : x.Growth U a b)
    {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Stencil σ ι}
    {z : Ruler (x.machine m) D (Line ℚ d)}
    (u : z.Calibrated (P.redress a).edict s)
    (v : z.Calibrated (P.redress b).edict s)
    {k} (i : (P.redress a).bill.Stocked k)
    (j : (P.redress b).bill.Setup)
    {L : Lab ι} (c : s.Covers L) (e : s.route.Enters (orthant σ) P.head.cone) :
    Nonempty (TillLink (P.redress a).bill (P.redress b).bill
      ((w.includes F m).seeds P.head.eff) L (.id _) 1) := by
  have src := Abacus.permanent_valid (g := .id _) i.toSetup u
  refine ⟨{
    σ := _
    d := d
    s := s
    t := s
    route := fun _ => rfl
    covers := c
    a := _
    b := _
    x := 1
    y := 1
    src := src
    tgt := Abacus.permanent_valid j v
    high := src.high i e
    faired := ?_
  }⟩
  unfold Hedge.Includes.seeds
  rw [Hedge.Includes.graph_literal]
  refine Eq.mp (congrArg _ (one_div (1 : ℝ) |>.trans inv_one)) ?_
  refine Roll.Faired.identical ⟨fun h => h, fun _ _ _ => Iso.refl _, ?_, ?_⟩
  · intros
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro x y g t hx hy
    cases g <;> exact (Category.comp_id _).trans (Category.id_comp _).symm

end Painting
end Years
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
