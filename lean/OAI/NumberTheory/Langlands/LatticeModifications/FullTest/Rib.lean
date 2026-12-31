module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Foiled
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ink
import OAI.NumberTheory.Langlands.LatticeModifications.Reroute
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.Streams

/-!
# Preserving foil under passive ribs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Filter

variable {I : Type} {M : Machine I}

section

open scoped Ac
open Posture
variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R : Graded N G} {F : AF N C} {A : Active F}
variable {X Y : N} {g h k : G} {x y z : Atom N G}
variable {a : Posture x g X} {b : Posture y k Y}
variable {f : Mor (F X) (F (R.v h ⊗ₒ Y))} {t : Ent R A x y}

private lemma car (e : g + h = k) :
    (write R A a b f e).Like (writeCar R A a b f) :=
  (Car.Like.refl _).regrade _

private def along (a : Posture x g X) (d : x.g = z.g) (u : IsoA x.aux z.aux) :
    Posture z g X :=
  ⟨a.deg.trans d,a.aux.trans u⟩

private lemma pre (w : a.Writes b f t) (d : x.g = z.g) (u : IsoA x.aux z.aux) :
    (along a d u).Writes b f ((Ent.ofEq R A d.symm (F.map u.inv)).seq t) := by
  rcases w with ⟨e,rfl⟩
  refine ⟨e,?_⟩
  refine (Car.Like.trans (car e) ?_).eq
  refine Car.Like.trans ?_ (((Car.like_ofEq _ _ _ _).seq (car e) (zero_add h)).symm)
  refine ⟨rfl,Car.ext ?_⟩
  change (writeCar ..).arr = _
  rw [Car.arr_thenTo,Car.arr_pure,Mor.seq_assoc,Car.eta_act]
  change F.map (u.inv ≫ₐ _) ≫ₐ _ = _
  rw [F.map_seq,Mor.seq_assoc]
  rfl

private lemma post (w : a.Writes b f t) (d : y.g = z.g) (u : IsoA y.aux z.aux) :
    a.Writes (along b d u) f (t.seq (Ent.ofEq R A d (F.map u.hom))) := by
  rcases w with ⟨e,rfl⟩
  refine ⟨e,?_⟩
  refine (Car.Like.trans (car e) ?_).eq
  refine Car.Like.trans ?_ (((car e).seq (Car.like_ofEq _ _ _ _) (add_zero h)).symm)
  refine ⟨rfl,Car.ext ?_⟩
  change (writeCar ..).arr = _
  rw [Car.arr_thenTo,Car.act_pure, A.wr_passive]
  change _ ≫ₐ _ = (_ ≫ₐ _) ≫ₐ _
  rw [Mor.seq_assoc, Mor.seq_assoc, ← F.map_seq]
  change _ ≫ₐ _ ≫ₐ F.map ((_ ◁ₐ (_ ≫ₐ u.hom)) ≫ₐ _) = _
  rw [wl_seq,Mor.seq_assoc,Mor.seq_assoc, tBraid_nat]

variable {p r q : Pkt N G}

private lemma inv_at (d : PktPerm p r) (f : Mat R A p q) (i j) :
    ((d.inv _ _).seq f).at (d.reindex i) j = (d.back _ _ i).seq (f.at i j) := by
  rw [Mat.seq_at,Finset.sum_eq_single i,d.inv_same]
  · intro l _ n
    rw [PktPerm.inv,Mat.cols_ne, Ent.zero_seq]
    exact d.reindex.injective.ne n
  · simp

end

section
variable {i : I} {p q r : Pkt (M.N i) Grade}
variable {J : Type} {A : J → Tokens} {X : J → M.N i}

private def turn (a : Dial M i p A X) (d : PktPerm p q) :
    Dial M i q A X :=
  ⟨a.idx.trans d.reindex,fun _ => along (a.pos _) (d.degree _) (d.iso _)⟩

variable {f : Mat (M.R i) (M.bench i).A p q}

lemma GildUp.pre (h : GildUp M i f) (d : PktPerm p r) :
    GildUp M i ((d.inv _ _).seq f) := by
  obtain ⟨A,B,D,X,a,b,v,n,m,w⟩ := h
  refine ofInk (a := turn a d) (b := b) n m ⟨fun _ => ?_,fun e => ?_⟩ <;>
    dsimp only [turn,Equiv.trans_apply] <;> rw [inv_at]
  · exact FullTest.pre (w.diag _) _ _
  · rw [w.off e, Ent.seq_zero]
    rfl

lemma GildUp.post (h : GildUp M i f) (d : PktPerm q r) :
    GildUp M i (f.seq (d.hom _ _)) := by
  obtain ⟨A,B,D,X,a,b,v,n,m,w⟩ := h
  refine ofInk (a := a) (b := turn b d) n m ⟨fun _ => ?_,fun e => ?_⟩ <;>
    dsimp only [turn,Equiv.trans_apply] <;> rw [d.seq_hom_at]
  · exact FullTest.post (w.diag _) _ _
  · rw [w.off e, Ent.zero_seq]
    rfl

end

variable {U : UFrame I} {a b c : Batch M.N} {f : MX M a b}

lemma Foil.pre (h : Foil U f) (d : Rib a c) :
    Foil U (d.inv.seq f) :=
  h.mono fun i r j => (r j).pre (d.val i)

lemma Foil.post (h : Foil U f) (d : Rib b c) :
    Foil U (f.seq d.hom) :=
  h.mono fun i r j => (r j).post (d.val i)

lemma Foil.nn (h : Foil U f) (k : ∀ i, M.Mask i) (n : YearNN U a) : YearNN U b := by
  filter_upwards [h,n] with i p n j
  obtain ⟨_,_,_,_,x,y,_,d,_,w⟩ := p (k i)
  obtain ⟨j,rfl⟩ := y.idx.surjective j
  have e := deg_cat (w.writes.gain j)
  rw [y.wd,← e.eq,Tokens.width_union e.disj,← x.wd]
  exact add_nonneg (n _) (d j)

lemma Foil.packets [FoilLaw] {s : Station I} {p q : Sheet M.N Idle}
    {f : MX M p.box q.box} (h : Foil s.U f) {v : Viewer M}
    (d : Bare.Dock s v.lamp) {m} (l : GlintL s m p) (r : GlintL s m q)
    (e : p.tag.width = q.tag.width) :
    Glistens s.U v f := by
  have t := l.twinkle
  rw [e] at t
  exact h.glistens d t r.twinkle

/-! ### Making a right augmentation -/

variable {g : Shot M c} {r t : Region M}

def adjoin (a : Batch M.N) (g : Shot M c) :
    MX M a (a.mul c) :=
  (Rib.right a).inv.seq (g.wl a)

lemma Foil.adjoin (h : Foil U g)
    (k : a.Clean U) (d : Fresh U a c) :
    Foil U (adjoin a g) :=
  (h.wl k (fresh_unit.mono fun _ r => r.symm) d).pre _

lemma adjoin_uses (h : g.Uses U t) :
    (adjoin a g).Uses U t :=
  (Rib.right a).uses_inv.seq (h.wl _)

lemma adjoin_nat (u : f.Uses U r) (v : g.Uses U t)
    (d : ∀ᶠ i in U.f, Disjoint (t i) (r i)) :
    ((adjoin a g).seq (f.wr c)).Same U (f.seq (adjoin b g)) := by
  have nat : f.seq (Rib.right _).inv = (Rib.right _).inv.seq (f.wr _) := by
    rw [← MX.id_seq (f.seq _),← Rib.inv_hom (Rib.right _),MX.assoc,← MX.assoc (Rib.right _).hom,
      Rib.right_nat,MX.assoc,Rib.hom_inv,MX.seq_id]
  unfold adjoin
  rw [MX.assoc,← MX.assoc f,nat,MX.assoc _ (f.wr _)]
  exact (MX.Same.refl _).seq (u.interchange v (d.mono fun _ e => e.symm)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
