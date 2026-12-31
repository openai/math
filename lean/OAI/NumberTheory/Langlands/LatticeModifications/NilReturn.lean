module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasOrientation
import OAI.NumberTheory.Langlands.AG.Op.IsoSlide

/-! Empty return orientation. -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.returnLeg
open AG Space
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {T : Space k}
  (i o : T ⟶ latSpace p k n E)

lemma lattices_nil : lattices [] i o = pb.snd .. ≫ prod.lift o i :=
  Space.hom_ext fun _ y => Prod.ext rfl (y.val.1.tgt_nil.trans y.property)

private lemma nilIso : IsIso (pb.snd (chain.src p k []) i) := (pb.isPullback ..).isIso_snd_of_isIso

lemma nil_pb (l : ℕ∞) :
    IsPullback (clutch [] l i o) (base ..) (isoJet.ends ..) (prod.lift o i) := by
  have := nilIso i
  let d := pb.snd (chain.src p k []) i
  have s : IsPullback (𝟙 _) (base [] l i o) (drop ..) (inv d) :=
    .of_horiz_isIso ⟨by rw [Category.id_comp,← drop_snd,Category.assoc,IsIso.hom_inv_id,Category.comp_id]⟩
  have := s.paste_horiz (isPullback_drop ..)
  rw [Category.id_comp,lattices_nil,IsIso.inv_hom_id_assoc] at this
  exact this

variable [BM (Space k)] [Biv (Space k)] [JetOrientation p k n E]
    [ChainOrientation p k n E] [JetOrientationLaws p k n E]

lemma orient_nil (l : ℕ) :
    orient [] l i o = (isoJet.orient ..).base (nil_pb ..) := by
  have := nilIso i
  have s : IsPullback (𝟙 _) (drop [] l i o) (base ..) (pb.snd ..) :=
    .of_horiz_isIso ⟨(Category.id_comp _).trans (drop_snd ..).symm⟩
  have h := Op.retarget ((JetOrientationLaws.strong l).rep.base (nil_pb i o l)) s (drop_snd ..)
    (a := (isoJet.orient ..).base (nil_pb ..))
  simp only [Op.base_base, Category.id_comp, ← lattices_nil] at h
  rw [orient,chain.orient_nil,BEquiv.op_base]
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.returnLeg
