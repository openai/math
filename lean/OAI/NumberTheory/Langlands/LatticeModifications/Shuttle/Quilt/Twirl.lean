module
import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.League
public import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Bill invariance and matrix isomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac

open Matches

section
variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
variable {X Y Z : C}

lemma bill_pre (e : IsoA X Y) (f : Mor Y Z) :
    bill (e.hom ≫ₐ f) = bill f := by
  unfold bill miss
  rw [(len _).iso e,(len _).rk_epic_seq e.hom_epic]

lemma bill_post (f : Mor X Y) (e : IsoA Y Z) :
    bill (f ≫ₐ e.hom) = bill f := by
  unfold bill miss
  rw [(len _).iso e,(len _).rk_seq_monic _ e.hom_monic]

lemma bill_conj {X' Y'} {f : Mor X Y} {g : Mor X' Y'} {i : IsoA X X'} {j : IsoA Y Y'}
    (h : f ≫ₐ j.hom = i.hom ≫ₐ g) : bill f = bill g := by
  rw [← bill_post f j,h,bill_pre]

lemma bill_map {F : AF C D} (h : F.Scales 1) (f : Mor X Y) :
    bill (F.map f) = bill f := by
  unfold bill miss
  rw [h.len_mul,h.len_mul,one_mul,one_mul,h.rk_eq]

end

variable {S : Store.{0}} {N C : Ac.{0}} [Tensor N] {F : AF N C}
variable {A : Active F} (D : Stored S A) (m : S.Move)
variable {G : Type} [AddCommGroup G] {R : Graded N G}
variable {x y : Atom N G} {p q : Pkt N G}

structure Twirl (R : Graded N G) (A : Active F) (p q : Pkt N G) where
  hom : Mat R A p q
  inv : Mat R A q p
  straight : hom.seq inv = .id _ _ _
  back : inv.seq hom = .id _ _ _

namespace Twirl

@[instance_reducible] def perm (R : Graded N G) (A : Active F) (d : PktPerm p q) :
    Twirl R A p q :=
  ⟨_,_,d.hom_inv ..,d.inv_hom ..⟩

variable (v : Twirl R A p q) {r : Pkt N G}

def eval : IsoA (F (p.val R)) (F (q.val R)) :=
  ⟨v.hom.eval,v.inv.eval,
    by rw [← Mat.eval_seq,v.straight,Mat.eval_id],
    by rw [← Mat.eval_seq,v.back,Mat.eval_id]⟩

@[instance_reducible] def symm : Twirl R A q p := ⟨v.inv,v.hom,v.back,v.straight⟩

@[instance_reducible] def wr (r) : Twirl R A (p.mul r) (q.mul r) :=
  ⟨v.hom.wr r,v.inv.wr r,
    by rw [← Mat.wr_seq,v.straight, Mat.wr_id],
    by rw [← Mat.wr_seq,v.back, Mat.wr_id]⟩

@[instance_reducible] def wl (r : Pkt N G) : Twirl R A (r.mul p) (r.mul q) :=
  ⟨v.hom.wl r,v.inv.wl r,
    by rw [← Mat.wl_seq,v.straight, Mat.wl_id],
    by rw [← Mat.wl_seq,v.back, Mat.wl_id]⟩

lemma inv_square {r s} (w : Twirl R A r s) {f : Mat R A p r} {g : Mat R A q s}
    (h : v.hom.seq g = f.seq w.hom) :
    g.seq w.inv = v.inv.seq f := by
  calc
    _ = v.inv.seq ((v.hom.seq g).seq w.inv) := by
      rw [Mat.seq_assoc, ← Mat.seq_assoc v.inv,v.back,Mat.id_seq]
    _ = _ := by rw [h,Mat.seq_assoc,w.straight,Mat.seq_id]

variable [Abel C] [Measured C]

lemma pre (f : Mat R A q r) : bill (v.hom.seq f).eval = bill f.eval := by
  rw [Mat.eval_seq]; exact bill_pre v.eval _

lemma post (f : Mat R A r p) : bill (f.seq v.hom).eval = bill f.eval := by
  rw [Mat.eval_seq]; exact bill_post _ v.eval

lemma same {r s} (w : Twirl R A r s) {f : Mat R A p r} {g : Mat R A q s}
    (h : v.hom.seq g = f.seq w.hom) :
    bill f.eval = bill g.eval := by rw [← w.post f, ← h,v.pre]

lemma perm_same {r s} (i : PktPerm p q) (j : PktPerm r s)
    {f : Mat R A p r} {g : Mat R A q s}
    (h : (i.hom R A).seq g = f.seq (j.hom R A)) :
    bill f.eval = bill g.eval :=
  (perm _ _ i).same (perm _ _ j) h

lemma snake (f : Mat R A p q) (r s) :
    bill ((f.wl r).wr s).eval = bill (f.wl (r.mul s)).eval :=
  calc
    _ = bill ((f.wr s).wl r).eval := perm_same _ _ (PktPerm.assoc_mid ..)
    _ = bill ((f.wl s).wl r).eval :=
      ((perm R A (.braid p s)).wl r).same ((perm R A (.braid q s)).wl r)
        (show ((PktPerm.braid p s).hom R A |>.wl r).seq _ =
          Mat.seq _ (((PktPerm.braid q s).hom R A).wl r) from by
          rw [← Mat.wl_seq,← Mat.wl_seq,PktPerm.braid_left])
    _ = _ := (perm_same _ _ (PktPerm.assoc_right ..)).symm

end Twirl
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
