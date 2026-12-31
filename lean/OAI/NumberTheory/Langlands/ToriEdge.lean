module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Palettes

/-!
# Fit laws

Target is `EdgeLaw` for every configuration and filter, asserting the
compact fitting property for pairs of visits in suitable circumstances.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Langlands

open Filter _root_.NumberField

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

/-- Two families of packet offsets admit transfer through an omitted
coordinate, on condition that the donor primes involved are outside B.
It suffices that their ratio is trivial either at infinity or over
one omitted finite prime in B. -/
def Overlap {J : Type} (B : Finset Nat.Primes)
    (x y : J → Idele S.E) : Prop :=
  (∀ j, ∀ v : InfinitePlace S.E,
    Idele.eval v.toPlace (x j) = Idele.eval v.toPlace (y j)) ∨
  ∃ p ∈ B, ∀ j, ∀ w : FinPlace S.E, w.p = p →
    Idele.eval w.toPlace (x j) = Idele.eval w.toPlace (y j)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

open Filter _root_.Topology LatticeModifications FieldSetup

variable {F : Type} [Field F] [NumberField F] (g : Config F) {I : Type*}

structure EdgeLaw (B : Finset Nat.Primes) (u : Filter I) : Prop where
  self : ∀ {J p} {l : g.setup.Scope p} (M : g.setup.Maple J)
    (s : l.Rigging J I), M.Shares B u s s
  absolute : ∀ {p q} (l : g.setup.Scope p) (m : g.setup.Scope q)
    (J) (f r f' r') (A : Type) [Unique A],
    (g.maple J A).Shares B u (g.rig l J f r A) (g.rig m J f' r' A)
  high : ∀ {p q} (l : g.setup.Scope p) (m : g.setup.Scope q) (A : Type) [Unique A]
    (k k' : I → g.d.High → ℤ),
    p ≠ q →
    (∀ᶠ i in u, 0 ≤ k' i) →
    (∀ᶠ i in u, g.d.turned l.perm (g.d.highFold (k i)).turn = g.d.letter) →
    (∀ᶠ i in u, g.d.turned m.perm (g.d.highFold (k' i)).turn = g.d.letter) →
    (∃ C, IsCompact C ∧ ∀ᶠ i in u, g.d.highLag p (k i) - g.d.highLag q (k' i) ∈ C) →
    (g.maple g.d.hi A).Shares B u (g.drive l A k) (g.drive m A k')
  stage : ∀ {p q} (l : g.setup.Scope p) (m : g.setup.Scope q) (s : Stage g.d.N)
    (k k') (x y : I → s.Packet → Idele g.E),
    p ∉ B → q ∉ B →
    (∃ C, IsCompact C ∧ ∀ᶠ i in u, x i / y i ∈ C) →
    (∀ᶠ i in u, g.setup.Overlap B (x i) (y i)) →
    (g.stageMaple s).Shares B u
      (g.stageRig l s x (fun _ => k)) (g.stageRig m s y (fun _ => k'))
