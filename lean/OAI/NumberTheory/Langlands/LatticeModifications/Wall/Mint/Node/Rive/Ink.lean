module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchBase
public import OAI.NumberTheory.Langlands.AG.CArt
import OAI.NumberTheory.Langlands.AG.GD.SimplicialPair
import OAI.NumberTheory.Langlands.AG.GD.Transform.EQCTransform
import OAI.NumberTheory.Langlands.AG.KoszETensor

/-! # A WK class over a divisor -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y Z : Node k}

variable {s t : EStamp X.gd}

section
lemma agree_refl (u : Map Y X) : u.Agrees u := ⟨.refl _⟩

variable {u v : Map Y X}

lemma agree_symm (h : u.Agrees v) : v.Agrees u := ⟨h.some.symm⟩
lemma agree_pre (h : u.Agrees v) (w : Map Z Y) : (w.trans u).Agrees (w.trans v) :=
  ⟨h.some.pre w.map⟩
lemma agree_post (h : u.Agrees v) (w : Map X Z) : (u.trans w).Agrees (v.trans w) :=
  ⟨h.some.post w.map⟩
lemma agree_stamp (h : u.Agrees v) (s : EStamp X.gd) : (s.pull u.map).Same (s.pull v.map) := by
  refine ⟨h.some.iso.app _,?_⟩
  ext A x w
  exact (s.e.app_act (h.some.edge x) w)

lemma agree_strip {B : Space k} {f : B ⟶ X.space} {u v : Map Y (X.restrict f)}
    (h : (u.trans (X.fromRestrict f)).Agrees (v.trans (X.fromRestrict f))) : u.Agrees v :=
  ⟨GD.Transform.intoRestriction h.some⟩
end

/-- Stamp void throughout (as a map). -/
def Blank {U : Space k} {G : GD U} (d : EStamp G) :=
  ∀ ⦃A⦄ (x : U A), d.ideal.val x = ⊥

lemma blank_le (h : s.ideal ≤ t.ideal) (b : Blank t) : Blank s :=
  fun _ x => bot_unique ((h x).trans (b x).le)

lemma blank_pull (b : Blank s) (u : Map Y X) : Blank (s.pull u.map) :=
  fun _ _ => b _

/-- Wrap a factor map and its support inclusion. -/
def via (u : Map Y X) {V : Space k} {f : V ⟶ X.space}
    (g : Y.space ⟶ V) (h : g ≫ f = u.f) :
    Map Y (X.restrict f) where
  f := g
  map := u.map.lift g h
  sub y a := by
    change ptMap f (ptMap g y) ∈ X.cap at a
    rw [← ptMap_comp,h] at a
    exact u.sub a

abbrev slice (s : EStamp X.gd) := X.restrict s.inc
abbrev slit (s : EStamp X.gd) := X.fromRestrict s.inc
lemma blank_slit (s : EStamp X.gd) : Blank (s.pull (slit s).map) :=
  fun _ x => x.property

def botLift (u : Map Y X) (b : Blank (s.pull u.map)) : Map Y (slice s) :=
  via u (s.ideal.zeros.lift u.f (fun x => b x)) rfl

lemma via_strict {u : Map Y X} (h : u.Strict) {V : Space k} {f : V ⟶ X.space}
    (g : Y.space ⟶ V) (a : g ≫ f = u.f) : (via u g a).Strict := by
  ext y
  change ptMap f (ptMap g y) ∈ X.cap ↔ _
  rw [← ptMap_comp,a]
  exact Set.ext_iff.mp h y

/-- Coherent WK value above a stamp. -/
structure Ink (X : Node k) where
  lining : EStamp X.gd
  val {Y : Node k} (u : Map Y X) (b : Blank (lining.pull u.map)) : Y.K
  agree {Y : Node k} {u v : Map Y X} {a b : _} : u.Agrees v → val u a = val v b
  nat {Y : Node k} (u : Map Y X) (a : _) {Z : Node k} (v : Map Z Y) :
    v.kPull (val u a) = val (v.trans u) (blank_pull a v)

namespace Ink

/-- The universal construction, from a class on the slice. -/
def of (k : (slice s).K) : Ink X where
  lining := s
  val u b := (botLift u b).kPull k
  agree {Y u v a b} h := by rw [(agree_strip (u := botLift u a) (v := botLift v b) h).kPull_eq]
  nat u a _ v := by
    rw [← Map.kPull_trans]
    congr 1
    exact Map.Agrees.kPull_eq (agree_strip (agree_refl (v.trans u)))

lemma of_slit (k : (slice s).K) :
    (of k).val (slit s) (blank_slit s) = k :=
  Map.kPull_refl k

variable (i : Ink X)

def pull (u : Map Y X) : Ink Y where
  lining := i.lining.pull u.map
  val v b := i.val (v.trans u) b
  agree h := i.agree (agree_post h _)
  nat v a _ w := i.nat (v.trans u) a w

abbrev Reaches (s : EStamp X.gd) := i.lining.ideal ≤ s.ideal

lemma reaches_pull (h : i.Reaches s) (u : Map Y X) : (i.pull u).Reaches (s.pull u.map) :=
  fun _ _ => h _

def take (h : i.Reaches s) : (slice s).K :=
  i.val (slit s) (blank_le (t := s.pull (slit s).map)
    (fun _ x => h ((slit s).f.app x)) (blank_slit s))

def shrink (h : t.ideal ≤ s.ideal) : Map (slice s) (slice t) :=
  via (slit s) (EStamp.cutSlice h) rfl

lemma shrink_take (h : t.ideal ≤ s.ideal) (a : i.Reaches t) :
    (shrink h).kPull (i.take a) = i.take (a.trans h) :=
  i.nat (slit t) _ (shrink h)

def cutMap (u : Map Y X) (s : EStamp X.gd) : Map (slice (s.pull u.map)) (slice s) :=
  via ((slit (s.pull u.map)).trans u) (s.cutBase u.map) rfl

lemma pull_take (u : Map Y X) (a : i.Reaches s) :
    (cutMap u s).kPull (i.take a) = (i.pull u).take (i.reaches_pull a u) :=
  i.nat (slit s) _ (cutMap u s)

end Ink
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive

end

/-! # Twisting and pushing -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y Z : Node k}

variable {s t : EStamp X.gd}

abbrev twist (L : ELine X.gd) : X.K →ₗ[ℚ] X.K := WK.mul Set.inter_subset_right (WK.LE L)

lemma twist_one (x : X.K) : twist (ELine.one _) x = x := WK.one_mul _

lemma twist_twice (L M : ELine X.gd) (x : X.K) : twist (L.mul M) x = twist L (twist M x) := by
  rw [twist,WK.LE_mul]
  exact WK.mul_assoc _ _ _ _ _ _ _

lemma twist_pull (L : ELine X.gd) (u : Map Y X) (x : X.K) :
    u.kPull (twist L x) = twist (L.pull u.map) (u.kPull x) := by
  rw [Map.kPull,twist,WK.pullG_mul _ (Set.subset_univ _) u.sub _ Set.inter_subset_right,
    WK.pull_LE]

namespace Ink

variable {i : Ink X} {x : X.K}

abbrev push (i : Ink X) (a : i.Reaches s) :=
  WK.cPush s X.cap (i.take a)

variable [WK.CAPI k]

lemma pull_push (gx : X.gd.CanNet) (gy : Y.gd.CanNet) (u : Map Y X)
    (p : s.Sharp) (q : (s.pull u.map).Sharp) (a : i.Reaches s) :
    u.kPull (i.push a) = (i.pull u).push (i.reaches_pull a u) :=
  (WK.pull_cPush u.map gx gy p q u.sub (cutMap u s).sub _).trans
    (congrArg _ (i.pull_take u a))

lemma push_same (gx : X.gd.CanNet) (p : s.Sharp)
    (e : s.Same t) (a : i.Reaches s) :
    i.push a = i.push (a.trans e.ideal_le : i.Reaches t) :=
  (WK.cPush_same gx p e _).trans (congrArg _ (i.shrink_take e.ideal_le a))

lemma push_mul (gx : X.gd.CanNet) (p : (s.mul t).Sharp) (a : i.Reaches (s.mul t)) :
    i.push a = i.push (a.trans (s.mul_le_left t) : i.Reaches s) +
      twist s.L (i.push (a.trans (s.mul_le_right t) : i.Reaches t)) :=
  (WK.CAPI.split gx p _).trans
    (congrArg₂ (fun y z => WK.cPush s X.cap y + twist s.L (WK.cPush t X.cap z))
      (i.shrink_take (s.mul_le_left t) a) (i.shrink_take (s.mul_le_right t) a))

end Ink
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive

end
