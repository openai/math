module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Triangle

/-!
# Signals with common presentations
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac


namespace Signal

variable {G G' H H' : Graph} {S T : Signal G H}

/-- Pre-compose a signal by a graph map. -/
abbrev pull (S : Signal G H) (f : Graph.Map G' G) : Signal G' H where
  v := S.v ∘ f.obj
  paths e := S.paths (f.map e)
  den e := S.den (f.map e)
  num e := S.num (f.map e)

/-- Post-compose a signal by a graph map. -/
abbrev push (S : Signal G H) (g : Graph.Map H H') : Signal G H' where
  v := g.obj ∘ S.v
  paths := S.paths
  den e p := (S.den e p).map g.map
  num e p := g.map (S.num e p)

/-- Same vertex image and a common fraction on each edge. -/
structure Meld (S T : Signal G H) : Prop where
  obj (i) : S.v i = T.v i
  arrow {i j} (f : G.edge i j) : ∃ p q,
    HEq (S.den f p) (T.den f q) ∧ HEq (S.num f p) (T.num f q)

lemma Full.meld (h : S.Full) : S.Meld S :=
  ⟨fun _ => rfl, fun f => ⟨(h f).some,_,HEq.refl _,HEq.refl _⟩⟩

variable {C : Type*} [Category* C] {X X' : G.Rep C} {Y : H.Rep C}

namespace Carry

abbrev pull (a : S.Carry X Y) (f : Graph.Map G' G) :
    (S.pull f).Carry (X.pre f) Y where
  iso i := a.iso (f.obj i)
  isIso e := a.isIso (f.map e)
  commute e := a.commute (f.map e)

section
variable {g : Graph.Map H H'} {Z : H'.Rep C}

lemma peg_push {i j} (f : G.edge i j) (p : S.paths f) :
    (S.push g).peg Z f p = S.peg (Z.pre g) f p := by
  unfold peg
  simp only [Signal.push]
  cases S.den f p <;> rfl

abbrev push (a : S.Carry X (Z.pre g)) :
    (S.push g).Carry X Z where
  iso := a.iso
  isIso e p := by rw [peg_push]; exact a.isIso e p
  commute e p := by rw [peg_push]; exact a.commute e p

end

variable (m : S.Meld T) (a : S.Carry X Y) (b : T.Carry X' Y)

/-- Comparison; commute by a common presentation on each edge. -/
def meld : X ≅ X' :=
  Graph.Rep.isoMk
    (fun i => (a.iso i ≪≫ eqToIso (congrArg Y.obj (m.obj i))) ≪≫ (b.iso i).symm)
    (by
      obtain ⟨u,_,_,_⟩ := S
      obtain ⟨v,_,_,_⟩ := T
      have : u = v := funext m.obj
      subst v
      intro i j f
      obtain ⟨p,q,hk,hn⟩ := m.arrow f
      have eq := b.commute f q
      unfold peg at eq
      rw [← eq_of_heq hk, ← eq_of_heq hn] at eq
      simp only [eqToIso_refl,Iso.trans_refl]
      exact Fraction.compare (a.isIso f p) (a.commute f p) eq)

end Carry
end Signal
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
