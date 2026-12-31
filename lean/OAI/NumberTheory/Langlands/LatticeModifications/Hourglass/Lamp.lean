module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.LooseCubes
import OAI.NumberTheory.Langlands.Cube.LayerEff

/-!
# The passing reading on the tester category
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Filter Supply PIT FullTest
open scoped Ac Topology

variable {I : Type} {l : Hardware I} {s : Station I} {M : Machine I}


theorem mixed_broad {r : Roles I} {p : Sheet M.N Idle}
    (h : BroadL M s r p) : BroadL M s (mixed I) p :=
  ⟨h.toWideL, {h.usage with roles := .of_forall fun _ _ _ => trivial}, h.bound⟩

open Stock DG Cube _root_.CategoryTheory cpx

variable [Serre.Available.{0}] {S : Stock M} {u : Sheet M.N Idle} {D : Sheet M.N Idle → Prop}
  {n : ℕ}

namespace Passed

omit [Serre.Available] in
theorem entersL (p : S.PacketL) : BroadL M S.s (mixed I) p.val :=
  mixed_broad (boundL p).toBroadL

omit [Serre.Available] in
theorem enters (p : S.Packet) : BroadL M S.s (mixed I) p.val :=
  mixed_broad (broad p).relax

variable (a : Passed S u D)

@[implicit_reducible] def readingL (a : Passed S u D) :=
  view u (fun p : S.PacketL => D p.val) (fun p => a.fit (entersL p))

theorem strict (a : Passed S u D) : S.Proper u (fun p => D p.val) :=
  proper (fun p => a.fit (enters p))

@[implicit_reducible] def reading := a.strict.reading

variable [FoilLaw]

theorem acyclicL (torch : S.Torch) {X : Vtx n ⥤ S.PacketL}
    (p : S.PositiveL X) (d : ∀ v, D (X.obj v).val) :
    Acyclic (tot (a.readingL.diagram X d)) := by
  obtain ⟨f,r⟩ := representsL X
  exact (r.exact_iff _ d).mp
    (a.exact (p.display torch.bright r) (fun v => entersL (X.obj v)) d)

theorem acyclic (torch : S.Torch) {X : Vtx n ⥤ S.Packet}
    (p : S.Positive X) (d : ∀ v, D (X.obj v).val) :
    Acyclic (tot (a.reading.diagram X d)) := by
  rw [acyclic_tot_iff]
  have q : S.PositiveL (X ⋙ S.inclusion.f) := (positive_via torch).mp p
  have ok := a.exact (q.display torch.bright (represents_strict (X := X)))
    (fun v => enters (X.obj v)) d
  exact ok

theorem basicL (torch : S.Torch) : a.readingL.Basic := by
  apply basic_of_exact
  exact fun r t d => a.exact (torch.tile t) (fun v => entersL (r.cube.obj v)) d

theorem basic (torch : S.Torch) : a.reading.Basic := by
  rintro _ ⟨_,X,r,t,rfl⟩ d
  rw [Test.Reading.apply_tot, acyclic_tot_iff]
  have e : cellEdge (a.reading.diagram r.cube d) =
      fun _ _ v => S.reader.map _ _ (MX.wl u.box (X.map v.le)) := by
    funext b c v
    exact a.strict.arrow (d b) (d c) (r.go v.le)
  rw [e]
  exact a.exact (torch.strictTile t) (fun v => enters (r.cube.obj v)) d

end Passed

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
