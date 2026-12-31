module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rewind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value

/-! # Wires under a revision -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I : Type} {M : Machine I} {R : M.Revision}

private theorem sumTwin {A : Ac} {X X' Y Y' : A} (x : X = X') (y : Y = Y') {J : Type} [Fintype J]
    {f : J → Mor X Y} {g : J → Mor X' Y'} (e : ∀ j, ArrowEq (f j) (g j)) :
    ArrowEq (∑ j, f j) (∑ j, g j) := by
  cases x; cases y
  rw [show f = g from funext fun j => (e j).eq]
  exact .rfl

private theorem biproTwin {A : Ac} {J : Type} [Finite J]
    {X Y : J → A} (e : X = Y) (j : J) :
    ArrowEq (bipro.incl X j) (bipro.incl Y j) ∧ ArrowEq (bipro.proj X j) (bipro.proj Y j) := by
  cases e; exact ⟨.rfl,.rfl⟩

namespace Machine

variable {i : I} {B : Tokens} (e : (M.R i).Covers (R i) B)
include e

theorem same_base {t : Atom (M.N i) Grade} (x : Housed B t.g) :
    M.base i t = (M.revise R).base i t :=
  congrArg (t.aux ⊗ₒ ·) (e.obj x)

variable {p q : Pkt (M.N i) Grade} (x : p.Housed B)
include x

theorem same_summands :
    (fun j => M.base i (p.term j)) = (fun j => (M.revise R).base i (p.term j)) :=
  funext fun j => same_base e (x j)

theorem same_wire : M.wire i p = (M.revise R).wire i p :=
  congrArg bipro (same_summands e x)

theorem same_into (j) : ArrowEq (M.into i p j) ((M.revise R).into i p j) :=
  (biproTwin (same_summands e x) j).1

theorem same_off (j) : ArrowEq (M.off i p j) ((M.revise R).off i p j) :=
  (biproTwin (same_summands e x) j).2

theorem same_fire (y : q.Housed B) {m : Mat (M.R i) (M.bench i).A p q} {n} (t : m.Twin n) :
    ArrowEq (M.fire i m) ((M.revise R).fire i n) := by
  have p := congrArg (M.bench i).F.obj (same_wire e x)
  have q := congrArg (M.bench i).F.obj (same_wire e y)
  exact sumTwin p q fun j => sumTwin p q fun k =>
    ((same_off e x j).map _).seq
      (((t j k).eval e (x j) (y k)).seq ((same_into e y k).map _))

end Machine

namespace Viewer

abbrev revise (v : Viewer M) (R : M.Revision) : Viewer (M.revise R) := ⟨v.lamp, v.mask⟩

variable (v : Viewer M) {i : I} {B : Tokens} (e : (M.R i).Covers (R i) B)
    {a b : Batch M.N} (x : (a i).Housed B)
include e x

theorem same_obj : v.obj a i = (v.revise R).obj a i :=
  congrArg (v.lamp i).eval.obj (Machine.same_wire e x)


theorem same_map (y : (b i).Housed B)
    {f : MX M a b} {g : MX (M.revise R) a b}
    (t : ∀ j, (f.val i j).Twin (g.val i j)) :
    ArrowEq (v.map f i) ((v.revise R).map g i) :=
  (Machine.same_fire e x y (t (v.mask i))).map _

end Viewer

open Filter

namespace Station

def Holds (s : Station I) {N : I → Ac.{0}} (a : Batch N) :=
  ∀ᶠ i in s.U.f, (a i).Housed (s.K i).tokens

def TwinCover (s : Station I) (M : Machine I) (R : M.Revision) :=
  ∀ᶠ i in s.U.f, (M.R i).Covers (R i) (s.K i).tokens

theorem Holds.mul {s : Station I} {N : I → Ac.{0}} [∀ i, Tensor (N i)] {a b : Batch N}
    (x : s.Holds a) (y : s.Holds b) : s.Holds (a.mul b) :=
  (x.and y).mono fun _ h => h.1.mul h.2

end Station

variable {a b a' b' : Batch M.N} {s : Station I}

namespace MX

structure TwinAt (s : Station I) (f : MX M a b) (g : MX (M.revise R) a' b') : Prop where
  src : a = a'
  tgt : b = b'
  holds_src : s.Holds a
  holds_tgt : s.Holds b
  agrees : Agrees s.U f (g.retype src.symm tgt.symm)

namespace TwinAt

variable {f : MX M a b} {g : MX (M.revise R) a' b'}
    (t : TwinAt s f g) (e : s.TwinCover M R)
    {c c' : Batch M.N} (hc : c = c') (z : s.Holds c)
include t e

theorem viewer (v : Viewer M) :
    ∀ᶠ i in s.U.f, ArrowEq (v.map f i) ((v.revise R).map g i) := by
  obtain ⟨rfl,rfl,x,y,t⟩ := t
  filter_upwards [x,y,e,t] with i x y e u
  exact v.same_map e x y u

include hc z

theorem wl : TwinAt s (f.wl c) (g.wl (M := M.revise R) c') := by
  subst c'
  obtain ⟨rfl,rfl,x,y,t⟩ := t
  refine ⟨rfl,rfl,z.mul x,z.mul y,?_⟩
  filter_upwards [x,y,z,e,t] with i x y z e u
  exact fun j => (u j).wl e x y z

theorem wr : TwinAt s (f.wr c) (g.wr c') := by
  subst c'
  obtain ⟨rfl,rfl,x,y,t⟩ := t
  refine ⟨rfl,rfl,x.mul z,y.mul z,?_⟩
  filter_upwards [x,y,z,e,t] with i x y z e u
  exact fun j => (u j).wr e x y z

end TwinAt
end MX

theorem Viewer.twin_obj (v : Viewer M)
    (e : s.TwinCover M R) (x : s.Holds a) (h : a = a') :
    ∀ᶠ i in s.U.f, v.obj a i = (v.revise R).obj a' i := by
  subst a'
  filter_upwards [e,x] with i e x
  exact v.same_obj e x

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
