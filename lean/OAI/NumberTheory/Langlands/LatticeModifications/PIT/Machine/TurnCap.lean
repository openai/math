module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Release
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.PackWire
public import OAI.NumberTheory.Langlands.LatticeModifications.MulLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.ReleaseAuth
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Extending by a pure payload on values -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


namespace Machine

variable (M) (i : I)

def extend (p : Pkt (M.N i) Grade) (a : M.N i) :
    Mor (M.wire i p ⊗ₒ a) (M.wire i (p.mul (.atom 0 a))) :=
  M.wire i p ◁ₐ M.cap i a ≫ₐ M.mult i p _

private theorem knot_pure (x : Atom (M.N i) Grade) (a : M.N i) (g : Grade)
    (h : x.g + 0 = g) :
    M.base i x ◁ₐ ((M.R i).eta a).hom ≫ₐ (tInterchange _ _ _ _).hom ≫ₐ
        (x.aux ⊗ₒ a) ◁ₐ (M.R i).mul h =
      M.turn i a x ⟨g, x.aux ⊗ₒ a⟩ ((add_zero _).symm.trans h) (.refl _) := by
  have e : x.g = g := (add_zero _).symm.trans h
  cases e
  calc
    _ = M.base i x ◁ₐ (tRUnit a).inv ≫ₐ (tInterchange _ _ _ _).hom ≫ₐ
      (x.aux ⊗ₒ a) ◁ₐ ((M.R i).v x.g ◁ₐ (M.R i).unit.hom ≫ₐ (M.R i).mul h) := by
        dsimp only [Graded.eta, base, Atom.val, tInterchange]
        strings
    _ = _ := by
      rw [Graded.runit]
      dsimp only [turn, base, Atom.val, tInterchange]
      strings

theorem into_extend (p : Pkt (M.N i) Grade) (a : M.N i) (j) :
    M.into i p j ▷ₐ a ≫ₐ M.extend i p a =
      M.turn i a (p.term j) ((p.mul (.atom 0 a)).term (j,()))
        (add_zero _).symm (.refl _) ≫ₐ M.into i (p.mul (.atom 0 a)) (j,()) := by
  calc
    _ = M.base i (p.term j) ◁ₐ ((M.R i).eta a).hom ≫ₐ
      M.into i p j ⊗ₐ M.into i (.atom 0 a) () ≫ₐ M.mult i p _ := by
        unfold extend cap
        strings!
    _ = _ := by
      rw [into_mult, ← Mor.seq_assoc]
      exact congrArg (· ≫ₐ _) (M.knot_pure i _ _ _ rfl)

theorem rewinds_extend (p : Pkt (M.N i) Grade) (a : M.N i) :
    M.Rewinds i p (p.mul (.atom 0 a)) a (M.extend i p a) :=
  ⟨(Equiv.prodPUnit _).symm, fun j => ⟨_, _, M.into_extend i p a j⟩⟩

private theorem mul_zero_iso (g h : Grade) (e : g+0=h) :
    ((M.R i).mul e).IsIso := by
  have : g = h := (add_zero _).symm.trans e
  cases this
  apply Mor.IsIso.of_seq_right (f := _ ◁ₐ (M.R i).unit.hom)
  · rw [Graded.runit]
    exact IsoA.hom_isIso _
  · exact (tLeft _).map_isIso (M.R i).unit.hom_isIso

theorem extend_isIso (p : Pkt (M.N i) Grade) (a : M.N i) : (M.extend i p a).IsIso :=
  ((tLeft _).map_isIso (M.cap_isIso i a)).seq
    (M.mult_isIso_of_knot i _ _ (fun _ _ =>
      (M.R i).knot_isIso _ _ (M.mul_zero_iso i _ _ _)))

theorem extend_ext (p : Pkt (M.N i) Grade) (a : M.N i) (q) (f g : Mor (M.wire i p ⊗ₒ a) q)
    (h : ∀ j, M.into i p j ▷ₐ a ≫ₐ f = M.into i p j ▷ₐ a ≫ₐ g) : f = g :=
  ((tRight a).mapBipro (M.wireBipro i p)).ext_out h

end Machine
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
