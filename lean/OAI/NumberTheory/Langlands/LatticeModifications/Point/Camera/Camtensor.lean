module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Camera
public import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Panes

/-!
# Adding back the passive badges
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Camera

open CategoryTheory.Langlands
open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] {X Y Z : FB C}

variable (a : Camera X) (g : IsoA (X ⊗ₒ Y) Z)

abbrev addOn : Camera Z :=
  ⟨a.stage ⊗ₒ Y, g.inv ≫ₐ (a.mask ▷ₐ Y)⟩

omit [LengthComplete C] in
lemma Shows.addOn {a b : Camera X} (h : a.Shows b) :
    (a.addOn g).Shows (b.addOn g) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f ▷ₐ Y, by simp only [Camera.addOn]; rw [Mor.seq_assoc, ← hf]; congr 1; exact ((tRight Y).map_seq _ _).symm⟩

variable [GenericKit.{0}]

lemma addOn_cut :
    (a.addOn g).cut = ((gen C).map g.hom).push (a.cut.tensor (Y := gen C Y) ⊤) := by
  have e : (gen C).map (a.mask ▷ₐ Y) = (gen C).map a.mask ▷ₐ gen C Y := by
    simpa using gen_tensor a.mask (aid Y)
  simp only [addOn, cut,AF.map_seq,Mor.ker_seq,e]
  rw [Sb.tensor_top, (tRight_exact _).sub_ker]
  exact (((gen C).iso g).push_eq_pull _).symm

lemma addOn_push (d : ℝ) (s : Sb (gen C X)) (t : Sb (gen C Y)) :
    (a.addOn g).push d (genRed d (((gen C).map g.hom).push (s.tensor t))) =
      (a.push d (genRed d s)).tensor (genRed d t) := by
  rw [genRed_push g.hom_isIso.strictMono,genRed_tensor]
  simp only [push,addOn]
  rw [← Mor.seq_push,← AF.map_seq,g.hom_inv_seq]
  exact (Sb.push_tensor ..).trans (congrArg _ (Mor.aid_push _))

open Depths in
lemma addOn_leak [Subsingleton (Eval C)] (d : ℝ) (s : Sb (gen C X)) (t : Sb (gen C Y)) :
    rk ((a.addOn g).push d (genRed d (((gen C).map g.hom).push (s.tensor t)))) =
      rk (a.push d (genRed d s)) * rk t := by
  rw [addOn_push]
  exact Rates.rk_tensor_genRed (a.push d _) _
