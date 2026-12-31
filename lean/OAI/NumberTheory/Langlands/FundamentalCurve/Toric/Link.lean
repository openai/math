module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Register
public import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Coherence for links
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith}
variable {A B C D : Reg R}

namespace Reg
/-- Prove equality of links by coherence (like `strings`: no cancelling
nonstructural links). On isomorphism or morphism goals unfolds cabling first. -/
scoped macro "cable" : tactic =>
  `(tactic| (
    try apply Link.ext
    try dsimp only [Link.seq, Link.refl, Link.symm, Link.assoc, Link.braid, Link.unitL,
      Link.unitR, Link.tensor, Link.before, Link.after, Link.swL, Link.swR, Link.weave]
    all_goals strings))
end Reg

namespace Link
variable (e : Link A B) (f : Link B C) (g : Link C D)

@[simp] lemma symm_symm : e.symm.symm = e := rfl

lemma assoc_seq : (e ≫ᵢ f) ≫ᵢ g = e ≫ᵢ f ≫ᵢ g := by cable
@[simp] lemma seq_refl : e ≫ᵢ refl B = e := by cable
@[simp] lemma refl_seq : refl A ≫ᵢ e = e := by cable
@[simp] lemma seq_symm : e ≫ᵢ e.symm = refl A := by apply ext; exact IsoA.ext e.iso.hom_inv
@[simp] lemma symm_seq : e.symm ≫ᵢ e = refl B := by apply ext; exact IsoA.ext e.iso.inv_hom

lemma symm_seq_eq : (e ≫ᵢ f).symm = f.symm ≫ᵢ e.symm := by cable

variable [NeutralTensor R]

@[simp] lemma braid_symm : (braid A B).symm = braid B A := by cable
@[simp] lemma swL_symm : (swL A B C).symm = swL B A C := by cable
@[simp] lemma swR_symm : (swR A B C).symm = swR A C B := by cable
@[simp] lemma weave_symm : (weave A B C D).symm = weave A C B D := by cable

end Link
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
