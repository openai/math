module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Gesture
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Anchor

/-!
# The reading through action compatibility with display

Includes the `Camera.read` formula matching the native reading to the
one carried out through such display compatibility (even a different
display). This specializes in particular to Full.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Helix

open Pair
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

section

variable {S E C : Ac.{0}} [Tensor S] [Abel E] [Measured E]
    {F : AF S E} {x : ActionA C S} {seed : C}
    {A : Active F} {r : S → ℝ} (z : A.Zoom r)
    (u v : Periscope F x z.act seed)

theorem read_zoom (a) :
    (z.zip.move u.wire a).hom ≫ₐ (u.go z.zip a).hom =
      (z.act.right a).map u.read.hom ≫ₐ (u.act.move seed a).hom :=
  IsoA.hom_inv_seq _ _

theorem read_compare
    (t : AT u.view v.view)
    (δ : Mor (F u.wire) (F v.wire))
    (d : δ ≫ₐ v.read.hom = u.read.hom ≫ₐ t.app seed)
    (a)
    (e : (z.act.right a).map (t.app seed) ≫ₐ (v.act.move seed a).hom =
      (u.act.move seed a).hom ≫ₐ t.app _) :
    (u.go z.zip a).hom ≫ₐ t.app _ =
      A.wr δ a ≫ₐ (v.go z.zip a).hom := by
  apply (z.zip.move _ _).hom_isIso.cancel_left.mp
  rw [raₐ% read_zoom, ← raₐ% z.wr, read_zoom]
  change _ = (z.act.right a).map δ ≫ₐ _
  rw [← raₐ% AF.map_seq,d,raₐ% AF.map_seq,e]

end

open DG Supply Illum

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {F : Face} {m : f.records I}
    {O : Objective (f.years I) U F m} {g : Focus O}
    {e : Spool f U}
    (k : Camera e g) (l : Pair.Illum.Lens g)
    (n : O.Token) (h : O.fol.roll.live O.root n)
    {T : Test O.ι} {i : Link (sign e g) T} (r : Roller i)
    (p : T.Packet) (d : r.live O.root p)
    (b : k.showpiece.action.ModData e.z.act (See i p))

abbrev slot : Periscope (f.see U) k.showpiece.action e.z.act O.seed :=
  ⟨See i p,r.wire O.root p d,(r.rim O.root p d).symm,b⟩

/-- Comparing through W in the given lens and rim. -/
def delta (t : AT (g.Γ n) (See i p)) :=
  (l.cells n h).read.hom ≫ₐ t.app O.seed ≫ₐ (r.rim O.root p d).hom

theorem square (a : r.Anchor k.cue O.root p d b)
    (t : AT (g.Γ n) (See i p)) (X) :
    (k.read l n h X).hom ≫ₐ t.app (k.world X) =
      e.toEcho.A.wr (delta l n h r p d t) X ≫ₐ
        ((slot k r p d b).go e.q X).hom := by
  refine read_compare e.z (k.peek l n h) (slot k r p d b)
    t _ ?_ X (a.align n t X h)
  change (_ ≫ₐ _ ≫ₐ (r.rim _ _ d).hom) ≫ₐ (r.rim _ _ d).inv = _
  erw [Mor.seq_assoc,Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid]

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Helix
