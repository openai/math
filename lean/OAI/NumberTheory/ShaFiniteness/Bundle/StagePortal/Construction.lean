module

import OAI.NumberTheory.ShaFiniteness.Bundle.ScoreDiagonal
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Construction.Motion
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Basic

/-!
# Existence of stage portals

Discharges `StagePortalTheory`. Given a family of (essentially small)
input stages and a scale for taking limits (weighted finite-row sums
then ultralimit), the portal is our implementation of passing to
product and killing zero length. It lands in a strict stage.
Representative families apply to objects up to isomorphism and **all**
their cuts; the structure respects images, preimages and lattice
operations on cuts. It also supports semilinear motion in universes
that allow iteration as needed in the project.

## Idea of the construction

Points of a target object must actually form an abelian group, since
that's how stages are set up. A naive product on old points isn't a
good solution: if an object of positive limiting length is covered
elementwise by families of zero limiting length, sending those
families to zero could kill **every** old point. So we construct
generic points. The proof below implements exactness and detection
directly instead of first constructing an abstract quotient category.

* `Construction/Tree`, `Point`: tree of test domains, extensions
  giving refinements via almost epic maps (limiting range colength
  zero). No volume constraint on domains. Use "eventually on the
  tree" = holds on some upward closed dense set of nodes. Model a
  point in X by data of a map from each test domain into X, eventually
  a morphism and compatible with refinements; identify by eventual
  equality. More precisely, take a family of such sections indexed by
  real time, using t-semilinear maps in place of morphisms at time t.
  This lets us transport semilinear maps by simply postcomposing and
  shifting time.
* `Lift`, `Detect`: containment on points is precisely almost
  containment; interpretation of cuts commutes with inverse *and
  direct* images. To lift a point lying in V into U along f, with
  V almost contained in f(U): pullback gives an almost epic map into
  the current domain, and we have an actual lift on that refinement.
  We have this option at any sufficiently refined node, so we can
  build sections that eventually solve the lifting problem.
  Conversely for detection we use that projection to a root domain
  remains almost epic no matter how far we refine.
* `Presentation`: use the point groups of bounded-volume families,
  with maps and cuts from families, to present the new stage.
* `MotionSeed`, `Motion`: the old semilinear maps seed motion on
  this stage. Check that twisting works even on new morphisms
  (arbitrary maps that meet the graph criterion).
* Here: strictness from detection of almost containment; also metric
  completeness of cuts via diagonalization when the scale is free.
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.StagePortal
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage}

open Topology

variable {D : Stage}

theorem full_of_free (P : StagePortal s C D) [D.Strict] (hs : s.Free) : D.Full where
  complete x := by
    apply UniformSpace.complete_of_cauchySeq_tendsto
    intro u hu
    obtain ⟨X,⟨l⟩⟩ := P.lift x
    choose U hU using fun k => l.cut_surj (u k)
    let f (k : ℕ) (i : I) (V : (X i).Cut) := d1 (U k i) V
    have read k (V : X.Cuts) :
        s.Reads (fun i => f k i (V i)) (dist (u k) (l.cut V)) := by
      rw [← hU k]
      exact (l.reads_gap (U k) V).add (l.reads_gap V (U k))
    have c k : CauchySeq (fun n => dist (u k) (u n)) :=
      ((uniformContinuous_const (b := u k)).dist uniformContinuous_id).comp_cauchySeq hu
    choose t ht using fun k => cauchySeq_tendsto_of_complete (c k)
    obtain ⟨V,-,hV⟩ := s.diagonal hs f t (fun _ _ => True) (by
      intro F ε hε
      obtain ⟨n,hn⟩ := (F.eventually_all.mpr fun k _ => Metric.tendsto_nhds.mp (ht k) ε hε).exists
      refine ⟨U n, Eventually.of_forall fun _ => trivial, fun k hk => ?_⟩
      have r := read k (U n)
      rw [hU] at r
      exact r.tendsto.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (hn k hk))))
    refine ⟨l.cut V, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu (ε/2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with k hk
    rw [(read k V).unique (hV k)]
    refine lt_of_le_of_lt (le_of_tendsto (ht k) ?_) (half_lt_self hε)
    exact (eventually_ge_atTop N).mono fun n hn => (hN k hk n hn).le

namespace Forest
variable (F : Forest s C)

theorem strict : F.D.Strict := by
  refine ⟨fun x => ⟨?_⟩⟩
  intro A B h
  obtain ⟨X,⟨l⟩⟩ := F.portal.lift x
  obtain ⟨U,rfl⟩ := l.cut_surj A
  obtain ⟨V,rfl⟩ := l.cut_surj B
  refine lt_of_le_of_ne (len_mono h.le) fun e => h.not_ge ?_
  have hv := l.reads_gap V U
  rw [gap_of_ge h.le, e, sub_self] at hv
  exact l.iso.symm.hom.comap_mono (F.cut_le hv)

theorem bounded : F.D.Bounded := by
  refine ⟨{j // s.Fits (F.S j)}, fun j => F.portal.base _ j.property, fun x => ?_⟩
  obtain ⟨X,⟨l⟩⟩ := F.portal.lift x
  obtain ⟨j,⟨e⟩⟩ := F.cover X
  have h : s.Fits (F.S j) := l.bound.congr fun i => (e i).vol_eq.symm
  exact ⟨⟨j, h⟩, ⟨((F.portal.root h).mapIso l e).symm⟩⟩

end Forest

instance theory : StagePortalTheory where
  motion s _ _ M u hu := by
    obtain ⟨F,rfl⟩ := Forest.exists_of_bounded s M
    have := F.strict
    exact ⟨F.D, F.portal, F.motion u hu, F.bounded, F.strict, F.portal.full_of_free,
      rfl, ⟨F.swing u hu⟩⟩

end OAI.NumberTheory.ShaFiniteness.StagePortal
