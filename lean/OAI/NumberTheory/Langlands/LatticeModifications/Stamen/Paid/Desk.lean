module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Diorama
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AFBasic

/-! Reading a paid square at the gauge -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open Sweep DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane Probe
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {U : Studio ι} {L : Lab ι} {m : Seal.Mode} {K : Heart} {d : ℕ}
    {σ : Lab.Stencil Unit ι}

variable {g : U.Gauge L m K} (r : g.Ready)
    {p : U.test.Packet} {v : U.seed.Obj} (live : U.roll.live v p)
    {x z : (hall U L m).C.Obj} {y : K.C}

def Paid (j : x ⟶ gen U L m v) (f : x ⟶ z)
    (b : Mor (g.view (U.roll.obj v p)) y) : Prop :=
  ∃ i : (g.atEye p).obj z ≅ g.Y.up.obj y,
    (g.atEye p).map f ≫ i.hom =
      (g.atEye p).map j ≫ (r.step v p live).hom ≫ g.Y.up.map b

variable {r live} {j : x ⟶ gen U L m v} {f : x ⟶ z}
    {b : Mor (g.view (U.roll.obj v p)) y}

lemma Paid.clear (h : Paid r live j f b) : Clear g z p := by
  obtain ⟨i,_⟩ := h
  have a := r.tails.metal.integral.pure_iHeart (g.Y.lift y)
  exact ⟨fun _ p => g.Y.metal.price.high_iso (a.1 p) i.symm, g.Y.metal.price.low_iso a.2 i.symm⟩

lemma Paid.gamma (h : Paid r live j f b) :
    ∃ i : IsoA (g.Γ p z) y,
      (g.Γ p).map f ≫ₐ i.hom =
        (g.Γ p).map j ≫ₐ (r.snap v p live).hom ≫ₐ b := by
  obtain ⟨i,e⟩ := h
  have eq :
      (g.atEye p).map f ≫ₐ i.hom =
        (g.atEye p).map j ≫ₐ (r.step v p live).hom ≫ₐ g.Y.rise.map b := e
  refine ⟨(g.Y.H0.iso (acIso i)).trans (r.tails.settle.app y), ?_⟩
  change g.Y.H0.map _ ≫ₐ g.Y.H0.map _ ≫ₐ _ =
    _ ≫ₐ (g.Y.H0.map _ ≫ₐ (r.tails.settle.app _).hom) ≫ₐ b
  erw [← raₐ% AF.map_seq, eq, raₐ% AF.map_seq, raₐ% AF.map_seq,
    r.tails.settle.natural b]
  rw [Mor.seq_assoc]
  rfl

lemma Paid.kernel (h : Paid r live j f b) :
    ((g.Γ p).map f).ker =
      ((g.Γ p).map j ≫ₐ (r.snap v p live).hom).pull b.ker := by
  obtain ⟨i,e⟩ := h.gamma
  erw [← Mor.ker_seq,Mor.seq_assoc,← e,i.hom_monic.ker_seq]

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
