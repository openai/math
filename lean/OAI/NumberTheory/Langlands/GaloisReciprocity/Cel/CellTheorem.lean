module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Cellular
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Lantern.Postulates
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Atmosphere
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Lab.Split
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Lantern

/-!
# The cell explicit formula
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Sky _root_.MeasureTheory ArithmeticIntersections.Packet Elementary

attribute [local instance] Lab.cell_compactSpace


def scene (L : Lab.{0}) : Label L.G L.Cell :=
  ⟨L.label,L.label_surjective,L.continuous_label⟩

/-- With cell postulates, simultaneously get a stabilized energy, processes certifying
the mixed bound, and spectra. Paper 8 `thm:packet-F-Cell`, `thm:packet-F9-Energy`
and associated claims. -/
def CellTheorem : Prop :=
  ∀ (L : Lab.{0}) (K : WordKit) (B : Input L.G ℤ K) (D : Ports L.Cell),
    Lantern.Postulates B (scene L) D → D.omitted.Finite →
    ∃ A : Station L.G ℤ K, Expansion B A ∧ A.MDS ∧
      ∃ (P : Station.Plan ℝ) (K' : WordKit) (B' : Station L.G ℝ K') (T : K'.Stabilization),
        Nonempty (A.Run P B') ∧ B'.MDS ∧ B'.Indisc T ∧
        ∃ h E, B'.Formula T h E ∧
          ∃ m : D.Place → ProbabilityMeasure (ℤ → L.G),
            (∀ v, Plays (scene L) (D.links v) (m v)) ∧
            Mixed L.label E D.omitted (mix D m) ∧
            ∃ M R, Release E D.omitted (mix D m) M R

theorem cell_assembly (field : FieldTarget) (analysis : Cellular.{0}) : CellTheorem := by
  intro L K B D h fin
  obtain ⟨c⟩ := h.carousel
  obtain ⟨A,ea,ma,P,K',B',T,run,mb,ind,w,E,fw,m,pl,mix⟩ := (field c).1
  exact ⟨A,ea,ma,P,K',B',T,run,mb,ind,w,E,fw,m,pl,mix,analysis L E _ _ fw.energy mix fin⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
