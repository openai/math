module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Push
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Slab
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Shelter
public import OAI.NumberTheory.Langlands.LatticeModifications.RegisterMark

/-!
# Cashing tester coupons

Criterion for the desk/register calculations on a tester price venue.
* Relief pushes form a law; they move packet labels.
* Scalar twists admit undoing packet units.
* Double kills at apart fees kill the representation.
* Packet pairs at a protected gap: higher vanishing into a relief cone.

We will produce a till for every complete stable coefficient price.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open _root_.CategoryTheory Limits DG Test Collapse Lab
open scoped NNRat

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ] (Q : Counter S σ)
    (T : Test Q.ι) (m : Q.E → T.Push)

def Twists (d : Q.E) :=
  ∃ η : (m d).move.f ⟶ 𝟭 T.Packet, ∀ t, IsIso (T.gen.map (η.app t))

def Fails (d : Q.E) :=
  ∃ η : (m d).move.f ⟶ 𝟭 T.Packet, (∀ t, IsIso (T.gen.map (η.app t))) ∧
    ∀ t, (m d).s.app t ≫ η.app t = 0

def Kills {C : DGCat.{0}} (d : Q.E) (X : (T.Rep C).Obj) :=
  ∀ t, X.h.map (T.gen.map ((m d).s.app t)) = 0

structure Handshake (n : ℕ) : Prop where
  healthy : Q.Healthy
  cone : T.cone = Q.cone
  rich : T.Rich n
  law : Push.Law m
  label (d t) : qr (T.label ((m d).move.f.obj t)) = qr (T.label t) + Q.desk.v d
  rank (d t) : T.rank ((m d).move.f.obj t) = T.rank t
  scalar (p : ℚ≥0) : Q.Twists T m (p • Q.costs.scalar)
  top : ∃ k : ℕ, 0 < k ∧ Q.Fails T m (k • Q.costs.scalar)

structure Covenant (n : ℕ) : Prop extends Q.Handshake T m n where
  apart {d e} : Q.desk.apart d e → ∀ {C : DGCat.{0}} [Stable C],
    ∀ X : (T.Rep C).Obj, Q.Kills T m d X → Q.Kills T m e X →
      ∀ t, IsZero (X.h.obj (T.gen.obj t))
  vanishing (d : Q.E) (s t : T.Packet) :
    Q.Protected (qr (T.label t) - qr (T.label s)) d →
    ∀ {c : T.T.Obj} {f}, T.T.triCat.tri (T.gen.map ((m d).s.app t)) (f : _ ⟶ c) →
      ∀ i : ℤ, 0 < i → Subsingleton ((T.T.hom (T.gen.obj s) c).H i)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
