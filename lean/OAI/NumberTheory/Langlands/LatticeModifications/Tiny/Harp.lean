module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Rigging
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MixerLamp
import OAI.NumberTheory.Langlands.OrientKnot
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Concert harp

Carry a family of strings (terms) as a biproduct cable. At the peak,
certify packet quote cuts/masks in this cabling.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

namespace Harp

variable {I J : Type} [Fintype J] {B : Machine I} {i : I}
  (p : Pkt (B.N i) Grade)
  (e : J ≃ p.idx)
  (A : J → Tokens)
  {s : Lamp (B.bench i)}
  (w : s.eye.Power)
  (Z : B.N i)

lemma stretch (X : J → B.N i)
    (shuffle : ∀ j, IsoA (X j) ((B.V i (A j) ⊗ₒ (p.term (e j)).aux) ⊗ₒ Z))
    (clean : ∀ j, deg (A j) = (p.term (e j)).g) :
    ∃ c : Cable (fun j => s.eval (X j)) ((w.T.right Z) (s.eval (B.wire i p))),
      ∀ j, c.incl j =
        s.eval.map ((shuffle j).hom ≫ₐ entrance B i p (e j) (A j) ▷ₐ Z) ≫ₐ
          (w.move _ Z).inv := by
  have h : A = fun j => word (p.term (e j)) := funext fun j => (word_of (clean j)).symm
  subst A
  let base := (Cable.bp (fun k => B.base i (p.term k))).reindex e
  let raw := base.via fun j => (B.orient_iso_clean _ _ (clean j)).iso
  let cord := (raw.map (tRight Z)).via shuffle
  refine ⟨(cord.map s.eval).out (w.move _ _).symm, fun j => ?_⟩
  rw [entrance_word]
  rfl

private def twist {N : Ac.{0}} [Tensor N] (E X Y : N) :
    IsoA (E ⊗ₒ (X ⊗ₒ Y)) (X ⊗ₒ (E ⊗ₒ Y)) :=
  (tAssoc ..).symm.trans (((tBraid ..).tensor (.refl _)).trans (tAssoc ..))

private lemma cross (g : s.Bright) {V} (P : s.Cut V) (E X Y : B.N i) :
    (s.eval.map (tInterchange V E X Y).hom).push (s.wr (s.wr P E) (X ⊗ₒ Y)) =
      s.wr (s.wr P X) (E ⊗ₒ Y) := by
  have t : (tInterchange V E X Y).hom ≫ₐ (tAssoc ..).hom =
      (tAssoc ..).hom ≫ₐ V ◁ₐ (twist ..).hom := by unfold twist tInterchange; strings
  apply (s.eval.iso (tAssoc ..)).sub.injective
  change (s.eval.map (tAssoc ..).hom).push _ = (s.eval.map (tAssoc ..).hom).push _
  rw [← Mor.seq_push,← AF.map_seq,t,AF.map_seq,Mor.seq_push,g.wr_assoc,g.wr_assoc]
  apply le_antisymm (g.wr_natural ..)
  have a := g.wr_natural P (twist E X Y).inv
  replace a := (s.eval.map (V ◁ₐ (twist ..).hom)).push_mono a
  rw [← Mor.seq_push,← AF.map_seq,← wl_seq,IsoA.inv_hom,tMap_aid,AF.map_aid,Mor.aid_push] at a
  exact a

private lemma unmoved (g : s.Bright) {V} (P : s.Cut V) (E : B.N i) :
    (w.move V E).inv.push (s.wr P E) = (w.T.right E).sub P := by
  rw [← g.cyl_eq w]
  unfold Bench.Eye.Power.cyl
  change (w.move V E).inv.push ((w.move V E).hom.push _) = _
  rw [← Mor.seq_push,IsoA.hom_inv,Mor.aid_push]

abbrev cordCut (E Y : B.N i) :=
  Cable (fun j =>
    s.eval ((B.V i (A j) ⊗ₒ E) ⊗ₒ ((p.term (e j)).aux ⊗ₒ Y)))
    ((w.T.right (E ⊗ₒ Y)) (s.eval (B.wire i p)))

/-- If we followed `stretch` through an interchange, read the cable. -/
lemma read
    {U : Lamps B} (w : (U i).eye.Power) (g : (U i).Bright)
    (P : Plate U) (r : p.idx → Slip B i)
    (E Y : B.N i)
    (c : cordCut p e A w E Y)
    (strung : ∀ j, c.incl j =
      (U i).eval.map ((tInterchange ..).hom ≫ₐ entrance B i p (e j) (A j) ▷ₐ _) ≫ₐ
        (w.move _ _).inv)
    (clean : ∀ j, deg (A j) = (p.term (e j)).g) :
    (Lamp.coil w _ c).Cut
      (fun j => (U i).wr (P.signed i (A j) (r (e j))) E)
      ((w.T.right (E ⊗ₒ Y)).sub (P.packet i p r)) := by
  have h : A = fun j => word (p.term (e j)) := funext fun j => (word_of (clean j)).symm
  subst A
  let W := w.T.right (E ⊗ₒ Y)
  have hw := (w.scales (E ⊗ₒ Y)).exact
  let d (k : p.idx) := ((U i).eval.map (B.into i p k)).push
    (P.atom i (p.term k) (r k))
  have finite (f : Finset p.idx) :
      W.sub (f.sup d) = f.sup (fun k => W.sub (d k)) := by
    classical
    induction f using Finset.induction with
    | empty => rw [Finset.sup_empty,Finset.sup_empty,W.sub_bot]
    | @insert k f h ih =>
      rw [Finset.sup_insert,Finset.sup_insert, hw.sub_sup, ih]
  change (Lamp.coil ..).cut _ = W.sub (Finset.univ.sup d)
  refine (g.coil_cut w _ c _).trans ?_
  rw [finite]
  apply eq_of_forall_ge_iff
  intro b
  rw [c.cut_le,Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_true_left]
  refine Iff.trans ?_ e.symm.forall_congr_left.symm
  refine forall_congr' (fun j => ?_)
  suffices (c.incl j).push ((U i).wr
      ((U i).wr (P.signed i (word (p.term (e j))) (r (e j))) E) _) =
      W.sub (d (e j)) from by rw [this]; rfl
  unfold d W Plate.atom
  rw [strung,Mor.seq_push,entrance_word,AF.map_seq,Mor.seq_push,cross g,
    ← Active.wr_passive,← g.wr_push,unmoved w g,AF.map_seq,Mor.seq_push]

end Harp
end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
