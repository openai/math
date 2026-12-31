module

public import OAI.NumberTheory.Langlands.LatticeModifications.Correct
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Push.PushCost
import OAI.NumberTheory.Langlands.LatticeModifications.Mint.Good.MintCost
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.MassBasic

/-! Tester observation of a seed at one live packet. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test.Push

open _root_.CategoryTheory DG

variable {ι : Type} {S : Test ι} {C : DGCat.{0}} [Stable C]

def evalCost (m : S.Push) (P : Price C.triCat) (X : (S.Rep C).Obj) (p : S.Packet) :=
  P.cost ((S.atPacket _ p).h.map ((m.mark C).arrow X))

end OAI.NumberTheory.Langlands.LatticeModifications.Test.Push

namespace OAI.NumberTheory.Langlands.LatticeModifications.Studio

open _root_.CategoryTheory DG

variable {ι : Type} (U : Studio ι) (Y : Mint U.heart)

/-- Witness of a seed in a test representation. -/
def Seen (x : U.seed.Obj) (X : (U.test.Rep Y.metal.C).Obj) :=
  Nonempty ((U.roll.post Y.up).Vertex (U.test.gen ⋙ X.h) x)

variable {U Y} {x : U.seed.Obj}

lemma Draws.seen {g} (h : U.Draws Y g) (x) : U.Seen Y x (g.obj x) :=
  let ⟨k⟩ := h
  ⟨k.vertex x⟩

namespace Seen

variable {X : (U.test.Rep Y.metal.C).Obj} (a : U.Seen Y x X) {p : U.test.Packet}
    (h : U.roll.live x p)

include a h

lemma band : Y.metal.price.Ioc (-1/2) (-1/2+1)
    ((U.test.atPacket _ p).h.obj X) := by
  obtain ⟨m⟩ := a
  have t := (Y.lift (U.roll.obj x p)).property
  exact ⟨Y.metal.price.high_iso t.1 (m.iso _ h).symm,
    Y.metal.price.low_iso t.2 (m.iso _ h).symm⟩

lemma mass (g : Y.Good 1) :
    Y.metal.price.mass ((U.test.atPacket _ p).h.obj X) =
      len _ (U.roll.obj x p) := by
  obtain ⟨m⟩ := a
  exact (Y.metal.price.mass_iso (m.iso _ h)).trans (g.mass_up (U.roll.obj x p))

lemma cost_end (g : Y.Good 1) (f : p ⟶ p) :
    Y.metal.price.cost ((U.test.gen ⋙ X.h).map f) ≤
      2 * (len _ (U.roll.obj x p) - (len _).rk (U.roll.map x f)) := by
  obtain ⟨m⟩ := a
  rw [← Y.metal.price.cost_comp_iso _ (m.iso _ h).hom, m.naturality f h h,
    Y.metal.price.cost_iso_comp]
  exact g.cost_up_end (U.roll.map x f)

lemma cost_push [Test.PushLaw] (g : Y.Good 1) (m : U.test.Push)
    (η : m.move.f.obj p ⟶ p) (i : IsIso (U.test.gen.map η))
    (f : p ⟶ p) (e : m.s.app p ≫ η = f)
    {b : ℝ} (bound : len _ (U.roll.obj x p) - (len _).rk (U.roll.map x f) ≤ b) :
    m.evalCost Y.metal.price X p ≤
      2 * b := by
  rw [Test.Push.evalCost, m.cost_right Y.metal.price X p η i, e]
  exact le_trans (a.cost_end h g f)
    (mul_le_mul_of_nonneg_left bound (by norm_num))

end Seen
end OAI.NumberTheory.Langlands.LatticeModifications.Studio
