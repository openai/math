module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Gesture
public import OAI.NumberTheory.Langlands.ActionA.ModData.Via
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Transport observations at shared packets -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {A : Ac.{0}} [Tensor A]
    {I D ι : Type} [AddCommGroup D] {M : PIT.Machine I}
    {F : PIT.Folio M D ι} {L : Lab ι} {m : Seal.Mode}
    [Serre.Available.{0}]
    {q : F.Prompt L m A}
    {T : Test ι} {i : Link q T}

namespace Roller
variable {s : ActionA (F.V L m) A} {k : q.Cue s}
    (r : Roller i) (z : Track q) {x : F.seeds.Obj}
    {p : T.Packet} {a d : A}

local notation "X" => F.X L m

variable (b : s.ModData q.c.action (See i p)) (h : r.live x p)

lemma grows (a) :
    (b.move _ a).hom ≫ₐ r.grow x p h b a = q.c.zip.aug (r.rim x p h).hom a :=
  IsoA.hom_inv_seq ..

lemma grow_iso (a) : (r.grow x p h b a).IsIso :=
  (IsoA.inv_isIso _).seq (((q.c.action.right a).map_isIso (r.rim x p h).hom_isIso).seq
    (IsoA.hom_isIso _))

def Reads (g : Gesture k x a) : Prop :=
  ∀ l, (See i p).map g.hop.hom ≫ₐ (r.rim (F.plus x g.dest) p l).hom =
    r.grow x p h b a ≫ₐ q.c.active.wl _ g.via ≫ₐ q.c.F.map (r.step x g.dest p h l).hom

def Static (f : Mor (q.c.F a) (q.c.F d)) (u : Mor (s (X x) a) (s (X x) d)) : Prop :=
  (See i p).map u ≫ₐ r.grow x p h b d = r.grow x p h b a ≫ₐ q.c.active.wl _ f

variable {r}
namespace Joint
variable (k) {n} (j : r.Joint n p)

def model : s.ModData q.c.action (See i p) :=
  (k.mod n).via j.cmp

lemma cmp_grow (a) :
    (j.cmp.app _).hom ≫ₐ r.grow x p h (j.model k) a =
      k.grow x n (j.live x h) a ≫ₐ q.c.F.map ((j.wire x h).hom ⊗ₐ aid a) := by
  have m := (k.mod n).conj_sq j.cmp (X x) a
  change _ ≫ₐ ((j.model k).move _ _).hom = _ at m
  have v : ((k.mod n).move (X x) a).hom ≫ₐ k.grow x n (j.live x h) a =
      q.c.zip.aug (q.row x n (j.live x h)) a := IsoA.hom_inv_seq ..
  apply ((k.mod n).move (X x) a).hom_isIso.cancel_left.mp
  rw [← raₐ% m,grows,raₐ% v,q.c.zip.aug_map (j.rim x h),
    Active.wr_passive]

variable {k}

lemma static {f : Mor (q.c.F a) (q.c.F d)} {u} (seen : k.Sees x f u) :
    r.Static (j.model k) h f u := by
  apply (j.cmp.app _).hom_isIso.cancel_left.mp
  erw [← raₐ% j.cmp.natural,j.cmp_grow,raₐ% j.cmp_grow,
    ← Active.wl_natural, ← raₐ% seen]

lemma reads (g : Gesture k x a) :
    r.Reads (j.model k) h g := by
  intro l
  apply (j.cmp.app _).hom_isIso.cancel_left.mp
  erw [← raₐ% j.cmp.natural,j.rim,raₐ% j.cmp_grow,raₐ% g.native,
    ← raₐ% Active.wl_natural,← AF.map_seq, ← j.step _ _ h l,AF.map_seq]

end Joint
end Roller
end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
