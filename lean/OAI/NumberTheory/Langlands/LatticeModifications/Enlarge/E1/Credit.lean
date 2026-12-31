module
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.Endpoint
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Change
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Shift
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Credit across a change of mint

We want to apply a comparison from domestic to an arbitrary Endpoint,
where that comparison works with a *common* mint. Allow on the
domestic side the fixed gauged reading instead.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1

open _root_.CategoryTheory DG
open scoped Ac

set_option autoImplicit false

-- reduce defeq costs
set_option backward.isDefEq.lazyProjDelta false

namespace Measure

variable {H : Heart} {Y : Mint H}
variable (a : Measure H)
variable {y : Y.Tails} (s : Change y a.Y)

def refund : AI (Y.H0.seq a.loc) ((acFunctor s.f.h).seq a.h0) :=
  (a.balance.symm.pre _).trans (s.h.post a.cash)

/-- Balance the change directly against the chosen cash rule. -/
lemma repay (X) :
    ((refund a s).app (Y.rise X)).hom ≫ₐ a.h0.map (s.a.hom.app X) ≫ₐ
      (a.settle.app X).hom =
    a.loc.map (y.settle.app X).hom := by
  let r := (y.settle.app X).hom
  let f := a.Y.metal.price.coh (-1/2)
  let g := ((a.Y.metal.price.heartCoh (-1/2)).app (a.Y.lift X)).inv
  let b := a.balance
  change ((b.app _).inv ≫ₐ a.cash.map _) ≫ₐ
      a.cash.map (f.map _) ≫ₐ a.cash.map g ≫ₐ (b.app X).hom = _
  erw [Mor.seq_assoc, ← raₐ% AF.map_seq, ← raₐ% AF.map_seq]
  have eq : _ ≫ₐ f.map (s.a.hom.app X) ≫ₐ g = a.Y.lift.map r := s.settle X
  erw [Mor.seq_assoc, eq]
  change _ ≫ₐ (a.Y.lift.seq a.cash).map r ≫ₐ _ = _
  erw [b.natural r, ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]

variable {X Y' : Y.metal.C.Obj} {Z Z' : a.Y.metal.C.Obj}

def attach (t : s.f.h.obj X ≅ Z) : IsoA (a.loc (Y.H0 X)) (a.h0 Z) :=
  ((refund a s).app X).trans (a.h0.iso (acIso t))

lemma transfer (t : s.f.h.obj X ≅ Z) (t' : s.f.h.obj Y' ≅ Z')
    (u : X ⟶ Y') (v : Z ⟶ Z')
    (e : s.f.h.map u ≫ t'.hom = t.hom ≫ v) :
    a.loc.map (Y.H0.map u) ≫ₐ (a.attach s t').hom =
    (a.attach s t).hom ≫ₐ a.h0.map v := by
  have e' : a.h0.map (s.f.h.map u ≫ₐ t'.hom) = a.h0.map (t.hom ≫ₐ v) :=
    congrArg _ e
  have n : a.loc.map (Y.H0.map u) ≫ₐ _ = _ ≫ₐ a.h0.map (s.f.h.map u) :=
    (refund a s).natural u
  change _ ≫ₐ _ ≫ₐ a.h0.map t'.hom = (_ ≫ₐ a.h0.map t.hom) ≫ₐ _
  erw [← Mor.seq_assoc, n, Mor.seq_assoc, ← AF.map_seq, e', AF.map_seq, ← Mor.seq_assoc]

lemma pin (t : s.f.h.obj X ≅ Z)
    (o) (u : X ⟶ Y.up.obj o) (v : Z ⟶ a.Y.up.obj o)
    (e : s.f.h.map u ≫ s.a.hom.app o = t.hom ≫ v) :
    (a.attach s t).hom ≫ₐ a.h0.map v ≫ₐ (a.settle.app o).hom =
      a.loc.map (Y.H0.map u ≫ₐ (y.settle.app o).hom) := by
  erw [← Mor.seq_assoc, ← transfer a s t (s.a.app o) u v e, Mor.seq_assoc, AF.map_seq]
  congr 1
  change (_ ≫ₐ _) ≫ₐ _ = _
  exact (Mor.seq_assoc ..).trans (a.repay s _)

end Measure

variable {ι : Type} {U : Studio ι} {L : Lab ι} {m : Seal.Mode} [Db.Law]
variable (e : Endpoint ((U.stage L).sec m) U.heart)

@[expose] public section

abbrev ReadingIso (p : U.test.Packet) (q : e.test.Packet) :=
  U.seen L m e.Y p ≅ e.send.h ⋙ e.seen q

abbrev Endpoint.via {p q : e.test.Packet} (X) (u : p ⟶ q) :=
  ((e.test.observe _).obj (e.view.h.obj (e.send.h.obj X))).map u

/-- From any ReadingIso at the common mint, recover the comparison
for our fixed domestic gauge, with line arrows and frames. -/
structure Credit (x : (gauge U L m).Ready) (z : U.Sightline L m e.Y) where
  read {p q} (_ : ReadingIso e p q) :
    AI (((gauge U L m).Γ p).seq e.loc) (e.j.seq (e.Γ q))
  beam {p p' q q'} (i : ReadingIso e p q) (j : ReadingIso e p' q')
      (u : p ⟶ p') (v : q ⟶ q') (X)
      (eq : ((U.sight L m e.Y).obj X).map u ≫ j.hom.app X = i.hom.app X ≫ e.via X v) :
    ((read i).app X).hom ≫ₐ (e.beam v).app (e.j X) =
      e.loc.map (((gauge U L m).beam u).app X) ≫ₐ ((read j).app X).hom
  pin {p q} (i : ReadingIso e p q) (d) (h : U.roll.live d p) (v)
      (eq : i.hom.app (((U.stage L).gen m).obj d) ≫ v = (z.iso d p h).hom) :
    ((read i).app (((U.stage L).gen m).obj d)).hom ≫ₐ
        e.toMeasure.h0.map v ≫ₐ (e.toMeasure.settle.app _).hom =
      e.loc.map (x.snap d p h).hom

end

public theorem credit [CanvasLaw] {b} (v : U.Valid L b)
    (x : (gauge U L m).Ready) (z : U.Sightline L m e.Y)
    (s : Change x.tails e.Y) :
    Nonempty (Credit e x z) := by
  let x' : U.Sightline L m (gauge U L m).Y := x.chart
  obtain ⟨r⟩ := (sightshift v x.tails.toGood e.good x' z s.shows s.a).2
  let a := e.toMeasure
  let t {p q} (i : ReadingIso e p q) := r.seen p ≪≫ i
  refine ⟨⟨fun i => ⟨fun X => a.attach s ((t i).app X), ?_⟩, ?_, ?_⟩⟩
  · rename_i p q
    intro X X' f
    exact a.transfer s _ _ ((U.seen _ _ _ p).map f)
      ((e.send.h ⋙ e.seen q).map f) ((t i).hom.naturality f)
  · intro p p' q q' i j u w X eq
    refine (a.transfer s _ _ (((U.sight _ _ _).obj X).map u) (e.via X w) ?_).symm
    change _ ≫ (r.seen p').hom.app X ≫ _ = (_ ≫ _) ≫ _
    erw [← Category.assoc, r.natural, Category.assoc, eq, ← Category.assoc]
  · intro p q i d h w eq
    refine a.pin s _ _ (x'.iso d p h).hom w ?_
    change _ = ((r.seen p).hom.app _ ≫ _) ≫ _
    erw [Category.assoc, eq, r.seen_frame]

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1
