module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxTip
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Terminal
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Chisel
public import OAI.NumberTheory.Langlands.LatticeModifications.Drum

/-!
# Craft service

We give the grille with enough generality to change scores, etc.
The volume assumptions attached to gauges will be needed for lower
bounds; the upper service allows arbitrary volume parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open MGL Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}


variable [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
variable {K : LabelKit} {R : RateAtlas K}

namespace Station

def TapeTests (r : Station I l y) (U : UFrame I) (D : ∀ i, Vox R p (C i)) : r.Assays :=
  fun k X E => ∃ x lens s s0,
    let r' := {r with x, lens, s, s0}
    ∃ d : Drum S I, ∃ q P A t, r'.Valid U A ∧ d.Good r' U t ∧
      r'.FiberTest U A (d.capsule r' D q P A t) k X E

lemma FiberTest.tape {D : ∀ i, Vox R p (C i)} {d : Drum S I} {q P A t}
    {r : Station I l y} {k X E}
    (h : r.FiberTest U A (d.capsule r D q P A t) k X E)
    (hv : r.Valid U A) (hg : d.Good r U t) :
    r.TapeTests U D k X E :=
  ⟨r.x,r.lens,r.s,r.s0,d,q,P,A,t,hv, hg, h⟩

end Station


structure Crafts (U : UFrame I) (D : ∀ i, Vox R p (C i)) (l : S.Scope p) : Prop where
  chisel {y : ℕ → S.QuakeShape} (r : Station I l y) : r.Chisel U (r.TapeTests U D)
  terminal {y : ℕ → S.QuakeShape} (r : Station I l y) (A : Badges) (k : ℕ) (f : Badge) :
    A.slots = {k} → r.Valid U A → r.Fast U A k f →
    ∀ (d : Drum S I) q P t, d.Good r U t →
    ∀ g, 0 < g → r.Terminal U A k f g (d.capsule r D q P A t)
      (d.capsule (r.tip (Pi.single f g)) D q P A t).cut

end OAI.NumberTheory.Langlands.LatticeModifications
