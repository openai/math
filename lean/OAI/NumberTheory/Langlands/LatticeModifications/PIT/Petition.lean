module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Turnip

/-! # Cash equation for a turnip petition -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I : Type} {M : Machine I}

abbrev Grain.wire (M : Machine I) (a : Grain M.N) (i : I) : M.N i :=
  a.aux i ⊗ₒ M.V i (a.w i)

def Shoot.ash {a b} (f : Shoot M a b) (i : I) :
    (M.bench i).Arr (a.wire M i) (b.wire M i) :=
  (f.val i).eval

namespace Turnip.Petition

variable (p : Petition M) (x : Aglet I)

abbrev Y := (p.a + x).w

def fire (i : I) :
    (M.bench i).Arr (M.V i (p.Y x i)) ((p.b.plus x).wire M i) :=
  (M.bench i).F.map (tLUnit _).inv ≫ₐ (p.f.plus x).ash i

def drive (i : I) := (p.d.plus x).ash i

abbrev Draw (i : I) := Coin (M.bench i) ((p.c.plus x).wire M i)

def change (i : I) (v : EntryCoin M i (p.Y x i)) (y : p.Draw x i) :
    Coin (M.bench i) ((p.b.plus x).wire M i) :=
  (v ≫ₐ p.fire x i) - (y ≫ₐ p.drive x i)

end Turnip.Petition

namespace Turnip

/-- Predicate on active wires. -/
abbrev ActiveTest (M : Machine I) :=
  ∀ i, {X Y : M.N i} → (M.bench i).Arr X Y → Prop

/-- Equality predicate on carriers by testing the wire difference. -/
def Residue (r : ActiveTest M) (U : UFrame I) {a b} (f g : Shoot M a b) :=
  ∀ᶠ i in U.f, r i ((f.val i).arr - (g.val i).arr)

/-- Turnip with this equality predicate. -/
@[instance_reducible]
def cash (r : ActiveTest M) (U : UFrame I)
    (g : ∀ {Y}, Coins M Y → Prop) : Turnip M :=
  ⟨g, Residue r U⟩

def Answer (T : Turnip M) (r : ActiveTest M) (G : Guard M) (H : Hedge M) (p : Petition M) (x : Aglet I) :=
  ∃ (v : Coins M (p.Y x)) (y : ∀ i, p.Draw x i),
    T.green v ∧ ∀ᶠ i in H.st.U.f,
      (∀ E, G.accepts i (seedCar M i (v i) E)) ∧
      G.accepts i (Car.mk (y i) (g := deg ((p.c.plus x).w i))) ∧
      (M.bench i).s.Supports (H.region i) (v i) ∧
      (M.bench i).s.Supports (H.region i) (y i) ∧
      r i (p.change x i (v i) (y i))

end Turnip
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
