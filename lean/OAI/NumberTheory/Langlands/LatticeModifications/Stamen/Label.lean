module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Score
public import OAI.NumberTheory.Langlands.OrientKnot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
public import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Normalized score on a pair of singleton packets

Label a singleton packet by an ordinary word of matching degree.
Use a penny (identity receipt) on its coupon. On a pair
of such packets, multiply to form a joint packet and pull
back coupons. In these coordinates the *packet* coupons
are expansions of raw coupons pulled along *book* multiplication.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Supply Iris
open scoped Ac

variable {I C : Type} {M : Machine I} {i : I}

structure Label (M : Machine I) (i : I) (A : Tokens) (x : Pkt (M.N i) Grade) where
  j : x.idx
  only (k : x.idx) : k = j
  deg_eq : deg A = (x.term j).g

namespace Label
variable {A B : Tokens} {x y : Pkt (M.N i) Grade} (a : Label M i A x) (b : Label M i B y)

abbrev aux := (x.term a.j).aux

-- Also in PIT.Goods
private lemma undeg_deg (A : Tokens) : undeg (deg A) = A := by
  have h : ∃ B, deg B = deg A := ⟨_,rfl⟩
  rw [undeg, dite_eq_left h]
  exact deg_injective h.choose_spec

lemma word_eq : word (x.term a.j) = A := by rw [word, ← a.deg_eq, undeg_deg]

def feed : IsoA (M.V i A ⊗ₒ a.aux) (M.wire i x) :=
  letI : Subsingleton x.idx := ⟨fun k l => (a.only k).trans (a.only l).symm⟩
  ((M.R i).swing_iso _ a.deg_eq).iso.trans (bipro.singleton (fun j => M.base i (x.term j)) a.j).symm

lemma feed_hom :
    a.feed.hom = (M.R i).swing _ a.deg_eq ≫ₐ M.into i x a.j := rfl

def join (d : Disjoint A B) : Label M i (A ∪ B) (x.mul y) where
  j := (a.j, b.j)
  only _ := Prod.ext (a.only _) (b.only _)
  deg_eq := (deg_union d).trans (congrArg₂ (· + ·) a.deg_eq b.deg_eq)

lemma join_hom (d : Disjoint A B) :
    a.feed.hom ⊗ₐ b.feed.hom ≫ₐ M.mult i x y =
      (tInterchange ..).hom ≫ₐ (M.book i).mul A B (A ∪ B) ▷ₐ _ ≫ₐ
        (a.join b d).feed.hom := by
  erw [feed_hom, feed_hom, feed_hom, tMap_seq, Mor.seq_assoc, M.into_mult,
    ← Mor.seq_assoc, (M.R i).swing_knot _ _ a.deg_eq b.deg_eq (a.join b d).deg_eq,
    M.book_mul_cast _ _ _ _ (deg_union d).symm, Mor.seq_assoc]
  congr 1
  exact Mor.seq_assoc ..

variable {q : Lamps M} (P : Plate q)

private lemma atom (t : Atom (M.N i) Grade) (h : deg A = t.g) :
    P.atom i t (Slip.penny M i A) =
      ((q i).eval.map ((M.R i).swing _ h)).push ((q i).wr (P.cut i A) t.aux) := by
  obtain rfl : word t = A := by rw [word, ← h, undeg_deg]
  erw [Plate.atom, Plate.signed, Slip.penny_map, M.orient_eq i t h,
    (q i).eye.map_aid, Mor.aid_push]
  rfl

variable [ShadeTools] (h : (q i).Good) (w : (q i).eye.Power)

include h

lemma packet :
    ((q i).eval.map a.feed.hom).pull (P.packet i x (fun _ => Slip.penny M i A)) =
      w.cyl _ (P.cut i A) := by
  have u : Finset.univ = ({a.j} : Finset _) := by
    ext k; rw [Finset.mem_singleton]; simp [a.only k]
  have e := ((q i).eval.iso a.feed).hom_monic.pull_push (w.cyl _ (P.cut i A))
  erw [Plate.packet, u, Finset.sup_singleton, atom P _ a.deg_eq,
    wr_eq w h, ← Mor.seq_push, ← AF.map_seq, ← a.feed_hom]
  exact e

lemma coupons (P : C → Plate q) (cs : Finset C) :
    ((q i).eval.map a.feed.hom).pull
      (cs.inf fun c => (P c).packet i x (fun _ => Slip.penny M i A)) =
      w.cyl _ (cs.inf fun c => (P c).cut i A) := by
  classical
  induction cs using Finset.induction_on with
  | empty =>
      rw [Finset.inf_empty, Finset.inf_empty, Mor.pull_top, w.cyl_top]
  | insert _ _ _ ih =>
      rw [Finset.inf_insert, Finset.inf_insert, Mor.pull_inf, ih, packet _ _ h w, w.cyl_inf]

lemma joint (d : Disjoint A B) (P : C → Plate q) (cs : Finset C) :
    ((q i).eval.map (M.mult i x y)).pull
      (cs.inf fun c => (P c).packet i (x.mul y) (fun _ => Slip.penny M i (A ∪ B))) =
      expand w a.feed.symm b.feed.symm
        (((q i).eval.map ((M.book i).mul A B (A ∪ B))).pull
          (cs.inf fun c => (P c).cut i (A ∪ B))) := by
  rw [expand]
  change _ = (((q i).eval.iso (a.feed.tensor b.feed)).inv).pull _
  rw [← IsoA.push_eq_pull]
  apply Eq.trans (((q i).eval.iso (a.feed.tensor b.feed)).hom_epic.push_pull _).symm
  congr 1
  rw [AF.iso_hom]
  change ((q i).eval.map (a.feed.hom ⊗ₐ b.feed.hom)).pull _ = _
  erw [← Mor.seq_pull, ← AF.map_seq, a.join_hom b d, AF.map_seq, AF.map_seq _ _ (a.join b d).feed.hom,
    Mor.seq_pull, Mor.seq_pull, coupons _ h w, spread, cyl_pull]
  rfl

end Label
end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
