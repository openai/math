module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.PairL.PairRail
public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Rail.Photo
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Looking
import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Charter
import OAI.NumberTheory.Langlands.LatticeModifications.Domestic

/-! # Certificate for carrying loose evaluation to strict -/

@[expose] public section

noncomputable section


-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
open Emission Supply Licence FullTest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T) (s : ℕ → ℕ)

def Pans :=
  ∀ π, (stock P π).Arsenal s →
    ∃ h : PairL P s π,
      ∀ (Y : Mint P.heart), Y.Good 1 →
        ∀ (m : Seal.Mode) {e : P.Extension} (z : P.Sibling m e)
          (w : P.MonitorL s Y π z),
          ∃ v : P.Monitor s Y π z,
            h.rail.Pan (h.roll_rail Y) v w

variable {P s}

theorem Pans.glider (p : P.Pans s) : P.Glider s := by
  intro Y y π a m e _ z w
  obtain ⟨h,r⟩ := p π a
  obtain ⟨v,i,_,b⟩ := r Y y m z w
  refine ⟨v,fun x => ⟨h.rail.slice i x,(b x).1,?_⟩⟩
  intro j l u
  exact ((b x).2 j l u).trans (CategoryTheory.Category.comp_id _)

open Pair.Illum.Gear

theorem develop [CanvasLaw] [Gels]
    (pair : ∀ π, (stock P π).Arsenal s → PairL P s π) :
    P.Pans s := by
  intro π a
  have h := pair π a
  refine ⟨h,?_⟩
  intro Y y m e z w
  have v := h.valid.rich
  obtain ⟨_,r,_⟩ := h.shared
  obtain ⟨_,c,_⟩ :=
    tariff v (P.F.axis_licence r) rfl y.metal (h := (v.priced y.metal.complete).feasible)
  exact h.rail.pan _ w c

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
