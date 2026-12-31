module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.United.LightUp
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.LoosePaint

/-! # Carrying loose evaluation to the strict licence -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
open _root_.CategoryTheory Emission Supply Licence FullTest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T) (s : ℕ → ℕ)
  (Y : Mint P.heart)
  (π : (I → Tokens) → Prop)
  {m : Seal.Mode} {e : P.Extension}

abbrev MonitorL (z : P.Sibling m e) :=
  Watch (S := (stock P π).testL)
    (P.F.degrees s) Y.metal ((FullTest.rollL P π).post Y.up)
    (P.A.sec m).P.price z.seeds

def Glider :=
  ∀ (Y : Mint P.heart), Y.Good 1 →
    ∀ π, (stock P π).Arsenal s →
      ∀ (m : Seal.Mode) {e : P.Extension}, e.Certified →
        ∀ (z : P.Sibling m e)
          (w : P.MonitorL s Y π z),
          ∃ v : P.Monitor s Y π z,
            ∀ p,
              let q := (stock P π).inclusion.f.obj p
              ∃ i : v.seen p ≅ w.seen q,
                (v.gear p).Gel (w.gear q) i ∧
                ∀ j (l : (FullTest.roll P π).live j p)
                  (r : (FullTest.rollL P π).live j q),
                  i.hom.app (P.earned m j) ≫ (w.iso j q r).hom =
                    (v.iso j p l).hom

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
