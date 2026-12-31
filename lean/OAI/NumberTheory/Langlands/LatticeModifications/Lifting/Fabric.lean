module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ThawAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Extract
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Socket
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProvisionAPI
public import OAI.NumberTheory.Langlands.ActionA.RestrictCoherent

/-!
# Thaw endpoint assembly

Fabric: the specialization tensors on actual bundles form a loom.
Thus at the endpoints they sew the specialized cable experiments to
the generic coefficients.

Final dependency: the word-slot problem `SlotProblem` (cf
`Socket`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open ArithmeticIntersections Arith

namespace Fabric

variable {R : Arith}

abbrev D (R : Arith) := (Map.id R).Disj
abbrev incl (R : Arith) := (Map.id R).disjIncl
abbrev S (R : Arith) := (Map.id R).disjAction

variable (s : (Map.id R).Spec)

def pull (X : D R) (a : R.Bundle) :
    IsoA (s.act X a.gen) (S R X a.obj) :=
  (s.act.iso (.refl X) a.iso.symm).trans (s.move X a.obj)

theorem nat {X Y : D R} (f : Mor X Y) (a b : R.Bundle) (g : Mor a.obj b.obj) :
    s.act.map f (a.map b g) ≫ₐ (pull s Y b).hom =
      (pull s X a).hom ≫ₐ (S R).map f g := by
  have h : a.map b g ≫ₐ b.iso.inv = a.iso.inv ≫ₐ R.η.map g := by simp [Bundle.map]
  change _ ≫ₐ s.act.map (aid _) b.iso.inv ≫ₐ _ =
    (s.act.map (aid _) a.iso.inv ≫ₐ _) ≫ₐ _
  rw [Mor.seq_assoc, ← s.natural, ← Mor.seq_assoc, ← Mor.seq_assoc,
    ← s.act.map_seq, ← s.act.map_seq, h, Mor.aid_seq, Mor.seq_aid]

theorem unit (X : D R) :
    (pull s X R.unit).hom ≫ₐ ((S R).unit X).hom =
      (s.act.unit X).hom := by
  have e : (s.move X _).hom ≫ₐ ((S R).unit X).hom =
      s.act.map (aid _) R.ηT.unit.inv ≫ₐ (s.act.unit X).hom :=
    s.reduction.unit X
  change (s.act.map (aid X) R.ηT.unit.hom ≫ₐ _) ≫ₐ _ = _
  erw [Mor.seq_assoc,e, ← Mor.seq_assoc, ← s.act.map_seq,IsoA.hom_inv,
    Mor.aid_seq,s.act.map_aid,Mor.aid_seq]

theorem assoc (X : D R) (a b : R.Bundle) :
    s.act.map (pull s X a).hom (aid b.gen) ≫ₐ (pull s _ b).hom ≫ₐ
      ((S R).assoc X a.obj b.obj).hom =
      (s.act.assoc X a.gen b.gen).hom ≫ₐ (pull s X (a.tensor b)).hom := by
  have e : s.act.map (s.move X a.obj).hom (R.η.map (aid b.obj)) ≫ₐ
      (s.move _ b.obj).hom ≫ₐ ((S R).assoc X _ _).hom =
      ((s.act.assoc ..).hom ≫ₐ s.act.map (aid X) (R.ηT.mul ..).hom) ≫ₐ
        (s.move _ _).hom := s.reduction.assoc X _ _
  rw [R.η.map_aid] at e
  change s.act.map (s.act.map (aid X) a.iso.inv ≫ₐ _) _ ≫ₐ
    (s.act.map (aid _) b.iso.inv ≫ₐ _) ≫ₐ _ = _
  rw [Mor.seq_assoc, ← Mor.seq_assoc, ← s.act.map_seq, Mor.seq_aid, Mor.aid_seq]
  conv =>
    lhs
    arg 1
    rw [← Mor.seq_aid b.iso.inv, s.act.map_seq]
  rw [Mor.seq_assoc,e,Mor.seq_assoc,← Mor.seq_assoc,s.act.assoc_nat,
    Mor.seq_assoc,← Mor.seq_assoc (s.act.map ..),← s.act.map_seq,Mor.aid_seq]
  rfl

theorem assoc' (X : D R) (a b : R.Bundle) :
    (S R).map (pull s X a).inv (aid b.obj) ≫ₐ (pull s _ b).inv ≫ₐ
      (s.act.assoc X a.gen b.gen).hom =
      ((S R).assoc X a.obj b.obj).hom ≫ₐ (pull s X (a.tensor b)).inv := by
  have n := nat s (pull s X a).hom b b (aid _)
  rw [Bundle.map_aid] at n
  have e := assoc s X a b
  rw [← Mor.seq_assoc,n,Mor.seq_assoc] at e
  apply (pull s X (a.tensor b)).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc,Mor.seq_assoc,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid, ← e,
    IsoA.inv_hom_seq, ← Mor.seq_assoc, ← (S R).map_seq,IsoA.inv_hom,Mor.aid_seq,
    (S R).map_aid,Mor.aid_seq]

-- Remove map-id clutter
private theorem unit_S (X : D R) :
    (incl R).map ((S R).unit X).hom = (tRUnit (incl R X)).hom :=
  show (aid (incl R X) ⊗ₐ aid (tUnit R.C)) ≫ₐ (tRUnit _).hom = (tRUnit _).hom from by rw [tMap_aid,Mor.aid_seq]

private theorem unit_act (X : D R) :
    (s.ratAct.unit X).hom = (s.act.unit X).hom :=
  show s.act.map (aid _) (aid _) ≫ₐ _ = _ from by erw [s.act.map_aid,Mor.aid_seq]

private theorem assoc_S (X : D R) (A B : R.C) :
    (incl R).map ((S R).assoc X A B).hom = (tAssoc (incl R X) A B).hom :=
  show (tAssoc (incl R X) A B).hom ≫ₐ (aid _ ⊗ₐ aid _) = (tAssoc ..).hom from
    by rw [tMap_aid,Mor.seq_aid]

private theorem assoc_act (X : D R) (a b : R.Bundle) :
    (s.ratAct.assoc X a.inRat b.inRat).hom = (s.act.assoc X a.gen b.gen).hom :=
  show _ ≫ₐ s.act.map (aid _) (aid _) = _ from by rw [s.act.map_aid,Mor.seq_aid]; rfl

def loom [Compatible R] : Loom (incl R) s.ratAct where
  move X a := (incl R).iso (pull s X a).symm
  natural {X Y} f a b g := by
    suffices (S R).map f g ≫ₐ (pull s _ b).inv =
      (pull s _ a).inv ≫ₐ s.act.map f (a.map b g) from this
    apply (pull s X a).hom_isIso.cancel_left.mp
    rw [IsoA.hom_inv_seq, ← Mor.seq_assoc, ← nat, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
  unit X := by
    rw [unit_act, ← unit, ← unit_S]
    exact (pull s X R.unit).inv_hom_seq ((S R).unit X).hom
  assoc X a b := by
    rw [assoc_act, ← assoc_S]
    exact congrArg (incl R).map (assoc' s X a b)

end Fabric

open Law

def SlotProblem : Prop :=
  ∀ {R : Arith} [Ready R] (r : R.Radix) (ι : Type) [Finite ι], Tollways r ι

theorem thaw
    [PowerAPI] [TileAPI] [ExRegAPI] [Serre.Available.{0}]
    [Law.Calc] [Law.EnvelopeAPI] [Law.PortCriterion]
    [Double.AmplificationAPI]
    (select : Walk.Select)
    (join : ∀ (R : Arith) [Ready R], JoinPrinciple R.RatCat)
    (slot : SlotProblem) : ThawAPI where
  reflects {R} _ s r T tile h := by
    have := Rich.allLengthsRat R
    obtain ⟨t⟩ := nonempty_slopeTilt R
    apply Ink.reflects_of_liftable (Ready.splitsAfterRat R)
    intro ι _ x
    have hp : 0 < R.deg ((Map.id R).disjIncl T) := lt_of_lt_of_eq zero_lt_one h.symm
    refine Supply.liftable x ((slot r ι).supply t tile hp _) select
      (Fabric.loom s) (Wire.honest ?_) (Ready.ampRat R)
      (s.coherent.restrict _) (join R)
    intro a
    exact ((s.measured.left_scales T).len_mul _).trans (by rw [h,one_mul]; rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
