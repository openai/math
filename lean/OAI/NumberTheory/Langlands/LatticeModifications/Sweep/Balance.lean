module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Berth.Report
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Carry
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Fellow
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-!
# Budgets for reporting berths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

def Sonar.hearTap {d Y} (s : Sonar d Y) (u : ℚ) :
    s.see.h ⋙ tap d s.C u ≅ (s.hear u).h :=
  Functor.isoWhiskerLeft _ (vert s.C (Probe.corner (one d) (pt u))).hArr.symm ≪≫
    (DMap.hComp _ _).symm

lemma Berth.Reporting.budget [PricingAPI] {d : ℕ}
    {X : Berth} {s : Sonar d X.dial}
    (report : X.Reporting s)
    {b : Book} (book : b.Ready d) :
    b.Allows d X.slot := by
  refine (book s.base).fellow (F := X.enter ⋙ s.see.h)
    report.exact (fun z => (report.prices z).trans (report.truePrice z)) ?_
  intro u v
  obtain ⟨F,p,⟨i⟩⟩ := report.hears u
  exact ⟨F,p,⟨i.symm.app v ≪≫ (s.hearTap u).symm.app (X.enter.obj v)⟩⟩


lemma Berth.TruePrice.trusted
    {X : Berth} (tp : X.TruePrice)
    {b : Book} {d : ℕ} (book : b.Allows d X.slot)
    (z : ℍ) (R : Stand X.dial) :
    (X.tests z R).Trusted (3 * b.rates.move I z) := by
  rintro η _ _ ⟨g,fits,_,rfl⟩
  have map {a b c} (h : X.slot.Act.ext a b c) :
      g.E.triCat.ext (g.G.obj (X.enter.obj a)) (g.G.obj (X.enter.obj b)) (g.G.obj (X.enter.obj c)) :=
    (h.map (tp I).exact).map g.G.exact
  exact {
    nonneg := fun _ => g.fee_nonneg _
    iso := fun i => Gate.fee_iso (X.enter.mapIso i)
    cone := fun h => g.Q.mass_triangle_right (map h)
    mass := fun a => by
      refine (fits.mass _).trans ?_
      rw [mul_assoc, (tp z).mass]
      exact mul_le_mul_of_nonneg_left (book.budget.move I z a) (by norm_num)
    diff := fun h => by
      simp only [Function.comp_apply,Gate.fee]
      rw [abs_le]
      constructor
      · linarith [g.Q.mass_triangle (map h)]
      · linarith [g.Q.mass_triangle_left (map h)]
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
