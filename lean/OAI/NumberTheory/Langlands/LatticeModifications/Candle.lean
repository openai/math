module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Headwind
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Turnbill
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Redeem
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Slab
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Handshake.Ready

/-! # Spark from a guiding criterion -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications
open Chord DG _root_.CategoryTheory Lab PIT Wall

-- Control projection reductions
set_option backward.isDefEq.lazyProjDelta false

variable {J D ι : Type} [AddCommGroup D] {M : Machine J}
  [Test.PushLaw]

namespace PIT.Playbill

variable (B : Playbill M D ι) (l : B.test.Launchpad)
  (h : B.edict.Bends) (g : B.edict.Gust)
  (Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.studio.heart)

/-- The tester streak follows the yaw-relief strokes on seeds. -/
def Guided : Prop :=
  ∀ u : Tilt B.edict.head.eff, (∀ t, u.off t = -g.charge t) →
    u.Guides (Q := B.grove.graph) ((g.pulse h).flight l Y.metal.C).streak (B.studio.shadow Y)

end PIT.Playbill

namespace Wall.Counter

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ] {Q : Counter S σ}
  {e : Edict M D Q.ι} {b : Q.E →+ D}

omit [Test.PushLaw] in
def Bond.gust (k : Q.Bond e b) (d : Q.E) : e.Gust where
  charge t := b (time t • d)
  reaches _ := k.accord.eff _
  zero := by simp
  effective s := by
    rw [← time_add_span s, add_smul, map_add, add_sub_cancel_left]
    exact k.accord.eff _

variable [ReliefAPI] [Test.SlabLaw]
    {B : Playbill M D Q.ι} {n : ℕ} {Y : Mint B.studio.heart} {r : ℝ}

theorem Bond.spark
    (k : Q.Bond B.edict b) (v : B.Stocked n) (y : Y.Good r)
    (l : B.test.Launchpad) (h : B.edict.Bends)
    (u : ∀ g, B.Guided l h g Y)
    (a : B.test.Feasible Y.metal.C) (d : Q.E) :
    B.Spark Y a (turnbill b k.accord.eff d) (Q.desk.v d)
      ((Q.relief B.edict b d).mark Y.metal.C) := by
  let p := (k.gust d).pulse h
  let z := p.flight l Y.metal.C
  have f (t) : p.push t = Q.relief B.edict b (time t • d) :=
    (k.gust d).relief h t
  have s : p.push all.r = Q.relief B.edict b d :=
    (f all.r).trans (congrArg _ (one_smul _ d))
  refine ⟨z.streak,?_,u _ _ (fun _ => rfl),s ▸ z.hits⟩
  intro t
  have m := (k.handshake v.rich).moves (time t • d)
  rw [← f t,v_fraction] at m
  exact (v.rich.slabs y.metal.complete (h := a)).quote m

end Wall.Counter
end OAI.NumberTheory.Langlands.LatticeModifications
