module
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.Glacier.Mast

/-!
# Boosting to the center
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter


open PIT Quilt
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
variable {A : Face} {q : ℤ} {r : Run A q} {n : ℕ}

namespace Glacier
variable (g : Glacier H r)

open Probe _root_.CategoryTheory
variable {d : A → ℕ}

variable {g}

abbrev Port.anchor (p : g.Port) : Post M :=
  PIT.Batch.word p.slack (fun _ => tUnit _)

lemma Port.air (p : g.Port) :
    Air H.st p.anchor p.slack (-p.span) := by
  refine ⟨⟨g.patch.mono p.sub,?_⟩,tendsto_const_nhds.congr ?_⟩
  · filter_upwards [p.owed] with i w j
    exact ⟨_,le_rfl,add_zero _,w⟩
  · intro i; rw [anchor,weight_word,Bench.rank_unit]

namespace Mast


variable (m : g.Mast v d)

variable (n : ℕ)

abbrev boost : Post M :=
  (g.port n).anchor.mul (m.p.w.tile (r.spot d n))
abbrev field := cup (g.port n).slack m.p.h

lemma slack_free (p : g.Port) : Apart H.st p.slack g.G :=
  .symm (.weaken (g.sched.before.mono fun _ e => e.disjoint) p.sub)

lemma air : Air H.st (m.boost n) (m.field n) 0 := by
  rw [← neg_add_cancel (g.port n).span]
  exact (g.port n).air.mul (m.p.float _) ((slack_free _).weaken m.p.inc)

private def cork {N : Ac.{0}} [Tensor N] (p : Pkt N Grade) (X : N) (f d : Grade) :
    PktPerm ((Pkt.atom (f-d) X).mul ((Pkt.atom d (tUnit _)).mul p))
      (p.mul (Pkt.atom f X)) where
  reindex := {
    toFun := fun i => (i.2.2,())
    invFun := fun i => ((),(),i.1)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  degree i := by
    change f-d + (d + (p.term i.2.2).g) = (p.term i.2.2).g + f
    abel
  iso i := ((IsoA.refl _).tensor (tLUnit (p.term i.2.2).aux)).trans (tBraid ..)

abbrev anchorVisit := (g.port n).land m.t.final m.t.even

lemma cork_perm (i : I) :
    Nonempty (PktPerm ((m.anchorVisit n).query.mul (m.boost n) i)
      (m.screen.tile (r.spot d n) i)) :=
  ⟨cork (m.p.w.tile (r.spot d n) i) (m.t.stamp.aux i)
    (dues m.t.stamp.text i) ((g.port n).debt i)⟩

lemma fresh {x} (a : (g.port n).Carries x) : Apart H.st (m.field n) ((g.port n).cut x).w :=
  (g.port n).slack_cut.pair (m.p.fresh _ (a.grown _)).symm

lemma free : Apart H.st (m.field n) m.o.h :=
  ((slack_free _).weaken m.o.inc).pair m.sep

abbrev stock (g : Glacier H r) (v : Viewer M) (d) :=
  Stock (g.crop v d)

abbrev tip := Tip (g.crop v d) m.dawn

lemma stepTip {x} (h : m.tip n x ∨ stock g v d n x) :
    m.tip (n+1) x := by
  rcases h with (⟨j,k,e⟩|b)|a
  · exact .inl ⟨j,k.trans (Nat.lt_succ_self n),e⟩
  · exact .inr b
  · exact .inl ⟨_,Nat.lt_succ_self n,a⟩

lemma launch {x} (h : m.tip n x) :
    ∃ k, Cargo H.st x k (g.port n).debt 0 ∧
      Inside H.st k (cup g.G (g.T n)) ∧ Apart H.st (m.field n) k := by
  rcases h with ⟨j,o,c,h,rfl⟩ | ⟨c,z,rfl⟩
  · have a := g.earlier h o
    exact ⟨_,a.pack _,(g.port n).basin a.wide,m.fresh n a⟩
  · have a := (g.port n).seed c.grown
    exact ⟨_,m.atPort a z,m.hull a,((m.fresh n a).symm.pair (m.free n).symm).symm⟩

lemma fueled {x} (h : m.tip n x) :
    Quilt.Clear H.st.U v (x.mul (m.anchorVisit n).query) ∧
    Filler.Context H.st (m.boost n) (x.mul (m.anchorVisit n).query) := by
  obtain ⟨_,a,b,c⟩ := m.launch n h
  have y := (m.anchorVisit n).young a b
  exact ⟨y.clear m.bright,y.context (m.air n) c (m.behind (m.air n).path.patch)⟩

lemma camp [Console.RaceLaw] [Filler.Law] (a : Album H.st.U v)
    (h : g.Tickets m.t m.later a)
    (tilt : Tilt H.st.U H.region) (e : a.move = tilt.move) :
    Nonempty (Camp a (g.crop v d) m.screen m.dawn n) := by
  obtain ⟨stub,pay⟩ := Stub.fill m.bright.aboard m.bright.bal
    (m.air (n+1)).feathery m.supply
  refine ⟨⟨_,h.seat n,_,_,?_,.of_forall (m.cork_perm (n+1)),stub,
    fun _ o => pay _ (m.fueled _ (m.stepTip _ o)).2,
    fun _ o => (m.fueled _ (m.stepTip _ (.inl o))).1,
    h.league m.bright ?_ ?_⟩⟩
  · rw [e]
    filter_upwards [tilt.lands,m.disj] with i k d using d.mono_left k
  · intro x u
    obtain ⟨_,j,k,-⟩ := m.launch n u
    exact ⟨_,j,k⟩
  · intro x u
    exact ⟨⟨x,.inr ⟨_,u⟩⟩,u,rfl⟩

end Mast
end Glacier
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
