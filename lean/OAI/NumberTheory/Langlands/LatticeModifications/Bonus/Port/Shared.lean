module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Guys
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Sibling
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline

/-! # Common economic and official evaluations -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open _root_.CategoryTheory DG Emission PIT Supply Licence FullTest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T) (s : ℕ → ℕ)
  (Y : Mint P.heart)
  (π : (I → Tokens) → Prop)
  {m : Seal.Mode} {e : P.Extension}

/-- An official Watch (Licensed evaluation for this tester).
Watch.exists supplied by the Canonical licence, not a hypothesis. -/
abbrev Monitor (z : P.Sibling m e) :=
  Watch (S := (stock P π).test)
    (P.F.degrees s) Y.metal ((FullTest.roll P π).post Y.up)
    (P.A.sec m).P.price z.seeds

/-- The shared evaluation criterion on the licenced venue:
at *any common rank-one packet*, both testers evaluate
identically **even relative to the raw readings**. -/
def Unity :=
  ∀ (Y : Mint P.heart), Y.Good 1 →
    ∀ π, (stock P π).Arsenal s →
      ∀ (m : Seal.Mode) {e : P.Extension}, e.Certified →
        ∀ (z : P.Sibling m e)
          (w : P.Monitor s Y π z) (x : P.bill.studio.Sightline P.F.cone m Y)
          (p : Joint P π), (small P).test.rank p.left = 1 →
          ∃ i : P.bill.studio.seen P.F.cone m Y p.left ≅ w.seen p.right,
            ∀ j (h : p.live j),
              i.hom.app (P.earned m j) ≫ (w.iso j p.right h).hom =
                (x.iso (P.key j) p.left h).hom

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
