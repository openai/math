module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Ranked
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Lift
public import OAI.NumberTheory.Langlands.DG.Slice
public import OAI.NumberTheory.Langlands.DG.Pass
public import OAI.NumberTheory.Langlands.DG.Scope
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastVenue

/-!
# Reversal solution via two compensators (adapted from Upper.Slide/Twirl/Kick)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open Upper (Outside)
open DG cpx

def Supported (r : Region M) {x y : S.Packet} (f : x ⟶ y) :=
  ∃ u, S.book.Go false x.val y.val u ∧ u.Uses S.U r ∧ f = S.book.arrow _ _ u

section
variable (b : S.Ideal) {x y z p q : S.Packet}

def swivel (u : Compatible x p) (v : Compatible y p) (f : x ⟶ y) :
    pair u ⟶ pair v :=
  (braid b u).hom ≫ whisk (swap b u) (swap b v) f ≫ (braid b v).inv

lemma slide_braid (u : Compatible x p) (v : Compatible y p) (f : x ⟶ y) :
    swivel b u v f ≫ (braid b v).hom =
      (braid b u).hom ≫ whisk (swap b u) (swap b v) f := by
  simp [swivel]

lemma whisk_go (u : Compatible x p) (v : Compatible x q)
    {f} (h : S.book.Go false p.val q.val f) :
    S.book.Go false (pair u).val (pair v).val (f.wl _) :=
  .wl p.ok q.ok x.ok h

lemma slide_arrow (u : Compatible x p) (v : Compatible y p)
    {f} (h : S.book.Go false x.val y.val f) :
    swivel b u v (S.book.arrow _ _ f) = S.book.arrow _ _ (f.wr _) := by
  rw [← cancel_mono (braid b v).hom,slide_braid,whisk_arrow _ _ h]
  refine Program.arrow_square (rib_go _ (add_comm ..))
    (rib_go _ (add_comm ..)) (go_wr h _) (whisk_go (swap b u) (swap b v) h) ?_
  rw [Rib.braid_left]

lemma slide_nat (u : Compatible x p) (v : Compatible y p)
    (u' : Compatible x q) (v' : Compatible y q)
    {s : Region M} {f : x ⟶ y} {g : p ⟶ q}
    (h : Supported (Outside s) f) (k : (S.book.rep g).Uses S.U s) :
    swivel b u v f ≫ whisk v v' g = whisk u u' g ≫ swivel b u' v' f := by
  obtain ⟨_,a,w,rfl⟩ := h
  rw [slide_arrow _ _ _ a, slide_arrow _ _ _ a]
  exact slide a u u' v v' w g k

@[implicit_reducible]
def assoc (u : Compatible x y) (v : Compatible x z) (w : Compatible y z) :
    pair (swap b (compat₂ b (swap b v) (swap b w) u)) ≅ pair (compat₂ b u v w) :=
  rib (Rib.assoc _ _ _) (add_assoc ..)

lemma assoc_nat (u : Compatible x y)
    (v : Compatible x p) (w : Compatible y p)
    (v' : Compatible x q) (w' : Compatible y q) (f : p ⟶ q) :
    whisk (swap b (compat₂ b (swap b v) (swap b w) u)) (swap b (compat₂ b (swap b v') (swap b w') u)) f ≫
        (assoc b u v' w').hom =
      (assoc b u v w).hom ≫ whisk (compat₂ b u v w) (compat₂ b u v' w') (whisk w w' f) := by
  have h := S.book.go_rep f
  rw [← S.book.arrow_rep f, whisk_arrow _ _ h, whisk_arrow _ _ h,
    whisk_arrow _ _ (whisk_go w w' h)]
  refine Program.arrow_square (whisk_go _ _ h) (whisk_go _ _ (whisk_go w w' h))
    (rib_go _ (add_assoc ..)) (rib_go _ (add_assoc ..)) ?_
  rw [Rib.assoc_right]
  exact .refl _

def whiskAdd (u : Compatible x p) (v : Compatible x q) : (p ⟶ q) →+ (pair u ⟶ pair v) :=
  .mk' (whisk u v) (whisk_add u v)

end

section
variable {x p q : S.Packet}

lemma whisk_zero (a : Compatible x p) (b : Compatible x q) :
    whisk a b 0 = 0 :=
  map_zero (whiskAdd a b)

lemma whisk_sum {J : Type*} [Fintype J] (a : Compatible x p) (b : Compatible x q)
    (f : J → (p ⟶ q)) :
    whisk a b (∑ i, f i) = ∑ i, whisk a b (f i) :=
  map_sum (whiskAdd a b) f _

variable {X : (cpx S.Packet).Obj} (d : ∀ i, Compatible x (X.cell i))

@[implicit_reducible]
def twirl : (cpx S.Packet).Obj :=
  cpx.mk X.idx (fun i => pair (d i)) X.shift
    (fun i j => whisk (d i) (d j) (X.d i j))
    (fun i j w => by rw [X.d_zero _ _ w, whisk_zero])
    (fun i j => by
      simp only [← whisk_comp]
      rw [← whisk_sum,X.d_sq,whisk_zero])

lemma twirl_sum (a : Compatible x p) (f : ∀ i, p ⟶ X.cell i) (j) :
    ∑ i : X.idx, whisk a (d i) (f i) ≫ (twirl d).d i j =
      whisk a (d j) (∑ i, f i ≫ X.d i j) := by
  rw [whisk_sum]
  exact Finset.sum_congr rfl fun i _ => (whisk_comp a (d i) (d j) _ _).symm

variable (a : Compatible x p) {n : ℤ} {f : ∀ i, p ⟶ X.cell i}

lemma twirl_cycle (h : Cycle X n p f) :
    Cycle (twirl d) n (pair a) (fun i => whisk a (d i) (f i)) where
  zero i w := by rw [h.zero i w, whisk_zero]
  sum j := (twirl_sum d a f j).trans (by rw [h.sum j, whisk_zero])

lemma twirl_boundary (b : Compatible x q) (g : q ⟶ p)
    (h : Boundary X n q (fun i => g ≫ f i)) :
    Boundary (twirl d) n (pair b) (fun i => whisk b a g ≫ whisk a (d i) (f i)) := by
  obtain ⟨z,t,w⟩ := h
  refine ⟨fun i => whisk b (d i) (z i), fun i s => ?_, fun j => ?_⟩
  · dsimp only
    rw [t i s, whisk_zero]
  · exact (twirl_sum d b z j).trans (by rw [w,whisk_comp _ a])

end
variable (b : S.Ideal) {x u p q : S.Packet}

def W {p q : S.Packet} (f : p ⟶ q) :=
  IsIso (S.test.gen.map f)

lemma wIso (i : p ≅ q) : W i.hom := by
  unfold W; infer_instance

lemma W.comp {f : u ⟶ p} {g : p ⟶ q} (a : W f) (d : W g) : W (f ≫ g) := by
  unfold W at *
  rw [Functor.map_comp]
  infer_instance

lemma slide_unit (a : Compatible x p) (d : Compatible u p)
    {g} (k : Boot x u g) :
    W (swivel b a d (S.book.arrow _ _ g)) :=
  W.comp (wIso _) (W.comp (k.whisk_iso (swap b a) (swap b d))
    (wIso (braid b d).symm))

namespace Kick
variable (d : Compatible u x) (g : (one b) ⟶ pair d)

def push (a : Compatible u p) (v : Compatible x p) :
    p ⟶ pair (compat₂ b d a v) :=
  (left b p).inv ≫ swivel b (one_com b p) _ g ≫ (assoc b d a v).hom

lemma push_unit (a : Compatible u p) (v : Compatible x p)
    {m} (k : Boot (one b) (pair d) m) :
    W (push b d (S.book.arrow _ _ m) a v) :=
  W.comp (wIso (left b p).symm) (W.comp (slide_unit b _ _ k) (wIso _))

lemma push_nat (a : Compatible u p) (v : Compatible x p)
    (a' : Compatible u q) (v' : Compatible x q)
    {r} (s : Supported (Outside r) g) {f : p ⟶ q} (t : (S.book.rep f).Uses S.U r) :
    push b d g a v ≫ whisk (compat₂ b d a v) (compat₂ b d a' v') (whisk v v' f) =
      f ≫ push b d g a' v' := by
  rw [push,push, ← cancel_epi (left b p).hom,
    ← Category.assoc _ f, ← left_nat b f]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← assoc_nat, ← Category.assoc, slide_nat _ _ _ _ _ s t, Category.assoc]

include b in
lemma pass {X : (cpx S.Packet).Obj} {f} (h : Cycle X 0 p f)
    (A : ∀ i, Compatible u (X.cell i)) (V : ∀ i, Compatible x (X.cell i))
    (a : Compatible u p) (v : Compatible x p)
    {j} (ν : Boot (one b) (pair v) j)
    (solution : Boundary (twirl V) 0 (one b)
      (fun i => S.book.arrow _ (pair v) j ≫ whisk v (V i) (f i)))
    {r} (sf : ∀ i, (S.book.rep (f i)).Uses S.U r) (sd : ∀ i k, (S.book.rep (X.d i k)).Uses S.U r)
    {m} (μ : Boot (one b) (pair d) m) (outside : m.Uses S.U (Outside r)) :
    Pass (fun f => W f) X p f := by
  let g := S.book.arrow (one b) (pair d) m
  have s : Supported (Outside r) g := ⟨_,μ.go,outside,rfl⟩
  have vp := compat₂ b d a v
  have vu := swap b (one_com b u)
  have D (i) : Compatible u ((twirl V).cell i) := compat₂ b d (A i) (V i)
  let Y := twirl D
  have H := twirl_cycle D vp (twirl_cycle V v h)
  obtain ⟨z,z0,zs⟩ := twirl_boundary D vp vu _ solution
  refine ⟨Y.cell, fun i => push b d g (A i) (V i), Y.d, pair vp, pair vu, push b d g a v,
    whisk vu vp (S.book.arrow _ _ j), fun i => whisk vp (D i) (whisk v (V i) (f i)), z,
    Y.d_sq, Y.d_zero, fun i => push_unit b d (A i) (V i) μ, ?_, ν.whisk_iso vu vp,
    H.zero,H.sum,?_,z0,zs⟩
  · exact fun i k => push_nat b d g (A i) (V i) (A k) (V k) s (sd i k)
  · exact fun i => (push_nat b d g a v (A i) (V i) s (sf i)).symm

end Kick

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

/-!
# Column cue and reversal (adapted from Upper.Cue/Rebound)
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG cpx

namespace Cue

open CategoryTheory.Langlands

section
variable (X : (cpx S.Packet).Obj)

lemma has_layer (n : ℤ) : ∃ J : Fidx, ∃ i : J → X.idx, Enumerates X n i := by
  let S := {i : X.idx // X.shift i = n}
  let f := (Fintype.equivFin S).symm
  refine ⟨.fin _, fun j => (f j).val, ⟨Subtype.val_injective.comp f.injective,
    fun j => (f j).property,fun k h => ?_⟩⟩
  obtain ⟨j,u⟩ := f.surjective ⟨k,h⟩
  exact ⟨j,congrArg Subtype.val u⟩

def layer (n) := (has_layer X n).choose

def cell (n) : layer X n → X.idx :=
  (has_layer X n).choose_spec.choose

lemma enumeration (n) : Enumerates X n (cell X n) :=
  (has_layer X n).choose_spec.choose_spec

variable (s : S.Word) (f : ∀ i, s.pkt ⟶ X.cell i)

@[implicit_reducible]
def cue : Challenge M s.toTerm where
  src := layer X 1
  tgt := layer X 0
  port j := (X.cell (cell X 1 j)).val
  dest k := (X.cell (cell X 0 k)).val
  via j k := S.book.rep (X.d (cell X 1 j) (cell X 0 k))
  aim k := S.book.rep (f (cell X 0 k))

end

variable {o : S.Ideal}
/-- Reversal-window equation on matrix representatives gives the
corresponding packet equation. -/
lemma back {J : Type} [Fintype J] {s p x : S.Packet} {q : J → S.Packet}
    (f : s ⟶ p) (g : ∀ j, q j ⟶ p)
    (a : Compatible x s) (b : Compatible x p) (w : ∀ j, Compatible x (q j))
    {v} {z : ∀ j, Shot M (pair (w j)).val.box}
    (hv : S.book.Go false 1 (pair a).val v)
    (hz : ∀ j, S.book.Go false 1 (pair (w j)).val (z j))
    (h : S.Null
      (v.seq ((S.book.rep f).wl _) -
       ∑ j, (z j).seq ((S.book.rep (g j)).wl _))) :
    ∑ j, S.book.arrow (one o) _ (z j) ≫ whisk (w j) b (g j) =
      S.book.arrow (one o) _ v ≫ whisk a b f := by
  have h := (arrow_eq (p := one o) (q := pair b)
    (.seq (pair a).ok hv (whisk_go a b (S.book.go_rep f)))
    (S.book.go_sum _ _ (fun j _ =>
      .seq (pair (w j)).ok (hz j) (whisk_go (w j) b (S.book.go_rep (g j)))))).mpr h
  rw [map_sum] at h
  exact ((S.book.arrow_comp (p := (one o)) hv (whisk_go a b (S.book.go_rep f))).trans
    (h.trans (Finset.sum_congr rfl (fun j _ =>
      (S.book.arrow_comp (p := (one o)) (hz j)
        (whisk_go (w j) b (S.book.go_rep (g j)))).symm)))).symm

variable {X : (cpx S.Packet).Obj} {s : S.Word} {f : ∀ i, s.pkt ⟶ X.cell i}

lemma solution {x}
    (a : Compatible x s.pkt) (D : ∀ i, Compatible x (X.cell i)) (h : Cycle X 0 s.pkt f)
    (v : (one o) ⟶ pair a)
    (z : ∀ j, (one o) ⟶ pair (D (cell X 1 j)))
    (t : ∀ k, ∑ j, z j ≫ whisk (D (cell X 1 j)) (D (cell X 0 k))
          (X.d (cell X 1 j) (cell X 0 k)) =
        v ≫ whisk a (D _) (f (cell X 0 k))) :
    Boundary (twirl D) 0 (one o) (fun i => v ≫ whisk a (D i) (f i)) := by
  have en (n) : Enumerates (twirl D) n (cell X n) :=
    let w := enumeration X n
    ⟨w.inj,w.shift,w.all⟩
  have Y := ((twirl_cycle D a h).pre v)
  obtain ⟨q,m,w⟩ := (en 1).expand z
  refine ⟨q,m,(m.eqn Y.zero (en 1) (en 0)).mpr ?_⟩
  intro k
  simp only [w]
  exact t k

lemma rebound [RoofLaw] (k : S.Harbor) (mask : ∀ i, Subsingleton (M.Mask i))
    (gap : ∀ i, s.tag.width ≤ (X.cell i).val.tag.width)
    (h : Cycle X 0 s.pkt f)
    (lift : ∀ A, S.Used A → ∃ a : Stair M, a.Ready S.s S.w.roles A ∧
      (∀ e : Entry I Idle, a.Cash S.s e → S.policy (a.sample e).caster.text) ∧
      Littoral.Lifted S.w S.v (cue X s f) a) :
    Pass (fun f => W f) X s.pkt f := by
  let o := k.ideal
  obtain ⟨A,j,t⟩ := hold_set o _ (Set.finite_range X.cell)
  have U := s.ok.usage.union j.used
  obtain ⟨_,r,p,_,c,z,v,sw,m,b,eq⟩ := lift _ U
  let x : S.Word := ⟨⟨_,(r.trial _ c).caster⟩, p _ c⟩
  have a : Away S.s x.text _ := TestCase.caster_apart (r.start _ c)
  have dx := a.of (.left ..)
  have sx := x.with_word o s dx
  have ν := x.pair_boot k.basic o s dx v z sw
  have Xx i := x.compatible o ((a.of (.right ..)).of (t _ ⟨i,rfl⟩))
  obtain ⟨r,tr,dr⟩ := thin_family S.U (fun i => S.book.rep (f i))
  obtain ⟨r',tr',dr'⟩ := thin_family S.U
    (fun i : X.idx.el × X.idx.el => S.book.rep (X.d i.1 i.2))
  obtain ⟨u,d,a',_,_,μ,out⟩ := k.kick x U (Upper.thin_sup tr tr')
  have Xu i := u.compatible o ((a'.of (.right ..)).of (t _ ⟨i,rfl⟩))
  refine Kick.pass o d h Xu Xx (u.with_word o s (a'.of (.left ..))) sx ν ?_
    (fun i => (dr i).mono (.of_forall fun _ => le_sup_left))
    (fun i k => (dr' (i,k)).mono (.of_forall fun _ => le_sup_right)) μ out
  have go_m (i) : S.book.Go false 1 (pair (Xx (cell X 1 i))).val (m i) :=
    go (show 0 ≤ x.tag.width + _ from z.ge.trans (add_le_add le_rfl (gap _))) (b i)
  refine solution sx Xx h _ (fun j => S.book.arrow _ _ (m j)) (fun k => ?_)
  exact back _ _ sx (Xx _) (fun j => Xx (cell X 1 j)) ν.go go_m (null_shot mask _ (eq k))

end Cue
end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
