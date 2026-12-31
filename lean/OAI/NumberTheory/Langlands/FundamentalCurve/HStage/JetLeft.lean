module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetCompare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Tensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Left cylinder comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet
open scoped Ac


namespace HStage

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} (S : HStage R W) (P : W.N)

/-- Based left tensoring into the augmented wire. -/
def augment :
    BasedAddMap S.F.toAF ((tLeft P).seq S.F.toAF) where
  toAddMap := (S.F.bundle P).tensorLeft
  iso := {
    app X := isoObj (show IsoA ((S.F.bundle P).obj ⊗ₒ (S.F.bundle X).obj)
      (S.F.bundle (P ⊗ₒ X)).obj from S.H.obj.iso (S.F.mul P X))
    natural := by
      intro X Y f
      have h := S.F.mul_nat (aid P) f
      rw [S.F.map_aid] at h
      exact h
  }

def joinCoeff (D : S.H.Bundle) (X : W.N) :
    IsoA ((S.F.bundle P).obj ⊗ₒ ((S.F.bundle X).obj ⊗ₒ D.obj))
      ((S.F.bundle (P ⊗ₒ X)).obj ⊗ₒ D.obj) :=
  (tAssoc ..).symm.trans ((S.H.obj.iso (S.F.mul P X)).tensor (.refl _))


theorem joinCoeff_natural (D : S.H.Bundle) {X Y : W.N} (f : Mor X Y) :
    (S.F.bundle P).obj ◁ₐ (S.H.obj.map (S.F.map f) ▷ₐ D.obj) ≫ₐ
      (S.joinCoeff P D Y).hom =
    (S.joinCoeff P D X).hom ≫ₐ S.H.obj.map (S.F.map (P ◁ₐ f)) ▷ₐ D.obj := by
  have h :
      (S.F.bundle P).obj ◁ₐ S.H.obj.map (S.F.map f) ≫ₐ
        S.H.obj.map (S.F.mul P Y).hom =
      S.H.obj.map (S.F.mul P X).hom ≫ₐ S.H.obj.map (S.F.map (P ◁ₐ f)) :=
    (S.augment P).cAI.natural f
  change _ ≫ₐ (tAssoc ..).inv ≫ₐ S.H.obj.map (S.F.mul P Y).hom ▷ₐ D.obj =
    ((tAssoc ..).inv ≫ₐ S.H.obj.map (S.F.mul P X).hom ▷ₐ D.obj) ≫ₐ _
  erw [← Mor.seq_assoc, tAssoc_inv_nat, Mor.seq_assoc, ← wr_seq, h, wr_seq, Mor.seq_assoc]
  rfl

def augmentCoeff (D : S.H.Bundle) :
    BasedAddMap (S.coeff D) ((tLeft P).seq (S.coeff D)) where
  toAddMap := (S.F.bundle P).tensorLeft
  iso := {
    app X := isoObj (S.joinCoeff P D X)
    natural f := S.joinCoeff_natural P D f
  }


omit [R.NeutralTensor] in
private theorem tensorLeft_map (A B D : R.Bundle)
    (f : Mor (A.obj ⊗ₒ B.obj) D.obj) :
    (A.tensorLeft.bundle B).map D f = (A.tensor B).map D f := by
  have h : (A.tensorLeft.bundle B).iso.hom = (A.tensor B).iso.hom := by
    change ((R.ηT.mul _ _).inv ≫ₐ A.iso.hom ⊗ₐ aid _) ≫ₐ aid _ ⊗ₐ B.iso.hom =
      (R.ηT.mul _ _).inv ≫ₐ A.iso.hom ⊗ₐ B.iso.hom
    simp [tMap_seq_tMap]
  apply (Bundle.map_eq_iff ..).mpr
  rw [h]
  exact (Bundle.map_eq_iff (A.tensor B) D (f := f)).mp rfl

theorem augment_cut {X : W.N} (p : (S.F.bundle X).Cut) :
    (S.augment P).cut p =
      (((S.F.bundle P).tensor (S.F.bundle X)).map (S.F.bundle (P ⊗ₒ X))
        (S.H.obj.map (S.F.mul P X).hom)).push ((tLeft (S.F.bundle P).gen).sub p) := by
  rw [← tensorLeft_map]
  rfl

theorem augmentCoeff_cut (D : S.H.Bundle) {X : W.N} (p : ((S.F.bundle X).tensor D).Cut) :
    (S.augmentCoeff P D).cut p =
      (((S.F.bundle P).tensor ((S.F.bundle X).tensor D)).map
        ((S.F.bundle (P ⊗ₒ X)).tensor D)
        (S.joinCoeff P D X).hom).push ((tLeft (S.F.bundle P).gen).sub p) := by
  rw [← tensorLeft_map]
  rfl


theorem realize_augment {X : W.N} (p : (S.F.bundle X).Cut) :
    (S.realize.frame (P ⊗ₒ X)).cut ((S.augment P).cut p) =
      (tLeft (W.ofN P).gen).sub ((S.realize.frame X).cut p) := by
  rw [S.augment_cut]
  erw [(S.realize.frame_mul P X).push, TMap.Plate.lcyl]
  have e :
      ((W.ofN P).tensor (W.ofN X)).map (W.ofN (P ⊗ₒ X)) (R.obj.map (W.incl.mul P X).hom) =
        aid _ := Bundle.map_aid _
  erw [e, Mor.aid_push]
  rfl


theorem realize_augmentCoeff {D : S.H.Bundle} {E : R.Bundle}
    (z : S.realize.Plate D E) {X : W.N} (p : ((S.F.bundle X).tensor D).Cut) :
    ((S.realize.frame (P ⊗ₒ X)).tensor z).cut ((S.augmentCoeff P D).cut p) =
      (tAssoc (W.ofN P).gen (W.ofN X).gen E.gen).hom.pull
        ((tLeft (W.ofN P).gen).sub (((S.realize.frame X).tensor z).cut p)) := by
  let i := S.realize.frame
  have h : ((i P).tensor ((i X).tensor z)).Arrow ((i (P ⊗ₒ X)).tensor z)
      (S.joinCoeff P D X).hom (tAssoc (W.ofN P).obj (W.ofN X).obj E.obj).inv := by
    have k := ((i P).assoc (i X) z).inv.seq ((S.realize.frame_mul P X).tensor z.id)
    have e : R.obj.map (W.incl.mul P X).hom ⊗ₐ aid E.obj = aid _ := by
      change aid ((W.ofN P).obj ⊗ₒ (W.ofN X).obj) ⊗ₐ aid E.obj = aid _
      simp
    erw [e, Mor.seq_aid] at k
    exact k
  erw [S.augmentCoeff_cut, h.push, TMap.Plate.lcyl,
    Bundle.map_tAssoc_inv (W.ofN P) (W.ofN X) E]
  exact (IsoA.pull_eq_push (tAssoc _ _ _) _).symm


omit [R.NeutralTensor] in
theorem left_affine (A : R.Bundle) :
    A.tensorLeft.Affine (R.rk A.obj) A.deg := fun X => R.deg_tensor A.obj X

omit [R.NeutralTensor] in
theorem left_rank (A : R.Bundle) :
    ∀ X, R.rank (A.tensorLeft.g X) = A.rank * R.rank X := fun X => R.rank_tensor A.gen X

end HStage

namespace HStage

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} {S T : HStage R W}
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G}
variable {s : Sample P G} {w : ℝ} {a b : Profile G} {c : Bool}

/-- Left spectator isomorphism fits the canonical wire comparison
(the equation ends in the joint wire times the grade). -/
theorem HasJet.left [BasedUniqueAPI] (j : S.HasJet T l s w a b)
    (h : SlotEstimates l s) (hs : S.Horizontal s c) (st : T.HasSlots l)
    (ok : (T.slots l).GOK w a b) (Y : W.N) :
    ∃ u : AI
        ((tLeft (S.F.bundle Y).obj).seq (S.jet T l s w a b).c)
        ((S.jet T l s w a b).c.seq (tLeft (T.F.bundle Y).obj)),
      ∀ X, (u.app (S.F.bundle X).obj).hom ≫ₐ
        (T.F.bundle Y).obj ◁ₐ S.jetBase T l s w a b X ≫ₐ
        (T.joinCoeff Y ((T.slots l).grade w a b) X).hom =
      (S.jet T l s w a b).c.map (S.H.obj.map (S.F.mul Y X).hom) ≫ₐ
        S.jetBase T l s w a b (Y ⊗ₒ X) := by
  let D := (T.slots l).grade w a b

  have eq (X : W.N) (p : (S.F.bundle X).Cut) :
      S.jetCut T l s w a b ((S.augment Y).cut p) =
      (T.augmentCoeff Y D).cut (S.jetCut T l s w a b p) := by
    let A := S.realize.frame
    let B (Z) := (T.realize.frame Z).tensor (st.plate ok)
    have k (Z : W.N) (q) :
        (B Z).cut (S.jetCut T l s w a b q) =
          l.gradeJet s w a b (W.ofN Z) ((A Z).cut q) := j.realize_cut q
    apply ((B (Y ⊗ₒ X)).isometry T.realize.rank_eq).injective
    have hz : s.Core (W.ofN (Y ⊗ₒ X))
        ((tLeft (W.ofN Y).gen).sub ((A X).cut p)) := by
      rw [← S.realize_augment]
      exact hs.core _
    erw [k, T.realize_augmentCoeff, k, S.realize_augment]
    exact h.grade_cyl (T.gok_ambient l ok) (hs.core p) (W.neutral_ofN Y) hz
  obtain ⟨u,hu⟩ := compare_ai ((S.augment Y).seq (j.based.restrict (tLeft Y)))
    (j.based.seq (T.augmentCoeff Y D)) hs.generates
    (seq_continuous (left_affine _) j.valid.affine (left_rank _))
    (seq_continuous j.valid.affine (left_affine _) j.valid.rank)
    (by intro X p; rw [BasedAddMap.seq_cut, BasedAddMap.seq_cut]; exact eq X p)
  refine ⟨u, fun X => ?_⟩
  specialize hu X
  rw [BasedAddMap.seq_ciso, BasedAddMap.seq_ciso] at hu
  exact hu

end HStage
end OAI.NumberTheory.Langlands.FundamentalCurve
