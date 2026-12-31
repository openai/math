module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch.Tread
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Shared
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GearLamp

/-! # Shared evaluation with enhancement -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
open Emission Supply _root_.CategoryTheory Licence FullTest
open Pair.Illum

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T) (s : ℕ → ℕ)

def United :=
  ∀ (Y : Mint P.heart), Y.Good 1 →
    ∀ π, (stock P π).Arsenal s →
      ∀ (m : Seal.Mode) {e : P.Extension}, e.Certified →
        ∀ (z : P.Sibling m e)
          (w : P.Monitor s Y π z) (x : P.bill.studio.Sightline P.F.cone m Y)
          (p : Joint P π), (small P).test.rank p.left = 1 →
          ∃ i : P.bill.studio.seen P.F.cone m Y p.left ≅ w.seen p.right,
            (Gear.studio P.bill.studio P.F.cone m Y p.left).Gel (w.gear p.right) i ∧
            ∀ j (h : p.live j),
              i.hom.app (P.earned m j) ≫ (w.iso j p.right h).hom =
                (x.iso (P.key j) p.left h).hom

variable {P s}

theorem United.unity (u : P.United s) : P.Unity s := by
  intro Y y π a m e c z w x p one
  obtain ⟨i,_,r⟩ := u Y y π a m c z w x p one
  exact ⟨i,r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
