module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick

/-! # A static lane bill -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

open Peak PIT Supply Lab Wall Rees
variable {r : Roster} {S : Shape r}
  {I : Type} {M : Machine I} {x y : Pod S M}
open DG _root_.CategoryTheory Cache Kiosk

variable {H : Heart} {K : Type} {A : Mint H} {c : ℚ}

/-- Positive X log. -/
abbrev Gate (w : Kiosk M) (x : Pod S M) (c : ℚ) := Pad (w.cx x c)

variable {w : Kiosk M}

/-- Slot log at fixed static packet. -/
def tag (a : y.edict.Packet) (z : Gate w x c) := w.lot x y z.s z.x a

def TapeFor (a : y.edict.Packet) {z z' : Gate w x c} (u : z ⟶ z')
    (m : Lots (tag a z) (tag a z')) : Prop :=
  ∃ σ f, Represents σ u.s ∧
    x.edict.program.Go false z.x.val z'.x.val f ∧
    x.edict.program.arrow z.x z'.x f = u.x ∧
    product x y σ z.x z'.x a a f (.id _ _) = m

/-- Receipt at fixed static packet. -/
structure Carbon (A : Mint H) (a : y.edict.Packet)
    (V : Track (Lots (x := x) (y := y)) H.C)
    (G : Gate w x c ⥤ A.metal.C.Obj) where
  iso (z) : G.obj z ≅ A.up.obj (V.obj (tag a z))
  square {z z'} (u) (m) : TapeFor a u m →
    G.map u ≫ (iso z').hom = (iso z).hom ≫ A.up.map (V.map m)

abbrev Bets (w : Kiosk M) (x : Pod S M) (K : Type) (A : Mint H) :=
  Nick K (cpx w.Seed) (x.test.Rep A.metal.C)

/-- Read both sides at gate. -/
@[instance_reducible]
def gate (c : ℚ) (t : Bets w x K A) : Row K (Gate w x c ⥤ A.metal.C.Obj) :=
  t.map (atGens _ ⋙ Pad.render _ (x.test.curtain.view _))


/-- The T lane bill: activation of a nick at a passive packet. -/
structure Bill (b : Bourse x y H K) (c j : ℚ) (a : y.edict.Packet) (t : Bets w x K A) where
  src : Carbon A a b.base (gate c t).src
  tgt : Carbon A a (b.delta j) (gate c t).tgt
  match_beta (k z) :
    ((gate c t).cash k).app z ≫ (tgt.iso z).hom =
      (src.iso z).hom ≫ A.up.map (b.beta j k (tag a z))
  pays {z z' : Gate w x c} (u : z ⟶ z') (m) : TapeFor a u m → b.pays _ _ m

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
