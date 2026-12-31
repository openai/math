module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.View
public import OAI.NumberTheory.Langlands.WireSys.Attained

/-!
# Donor structure before horizontal data
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply _root_.Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

open ArithmeticShtukas Dawnfold Slot Legation
open scoped Ac
variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop} {X W : WireSys B.N}
variable {I : Type}

/-- Rower ingredients independent of Far. -/
structure Pier (S : FieldSetup F) (X : WireSys B.N) where
  o : Outpost B
  l : S.Scope o.p
  turn : X.Emb o.sys

variable {D : Type}

structure Lookout (rs : D → Pier S X) where
  W : WireSys B.N
  [attained : W.Attained]
  [independent : W.Independent]
  tuner : Tuner
  ban : Finset Nat.Primes
  tie : W.Spec X
  slip (d : D) : Slip W (rs d).o

attribute [instance] Lookout.attained Lookout.independent

namespace Lookout

variable {rs : D → Pier S X} (b : Lookout rs)

abbrev view (s : Style S) : View S X b.W where
  style := s
  ban := b.ban
  tuner := b.tuner
  tie := b.tie

abbrev row (d : D) : Rower S X b.W where
  o := (rs d).o
  l := (rs d).l
  turn := (rs d).turn
  slip := b.slip d

structure Ok : Prop where
  repeats (s : Style S) : (b.view s).Repeats
  drives (s : Style S) (d : D) : s.Ready (rs d).l → (b.view s).Drives (b.row d)
  sees (s : Style S) (f : Face) (x) : ∃ L, ∀ d : D,
    s.Ready (rs d).l → s.Short (rs d).o.p f x → (b.view s).Sees (b.row d) f x L


variable {b} {s : Style S} {f : Face} {x : Col → S.clock.Color}

theorem Ok.seen (h : b.Ok) (d : D) (ready : s.Ready (rs d).l)
    (short : s.Short (rs d).o.p f x) : (b.view s).Seen (b.row d) f x := by
  obtain ⟨L,hL⟩ := h.sees s f x
  exact ⟨L,hL d ready short⟩

theorem Ok.morning (h : b.Ok) {E : Type} (ds : E → D)
    (ready : ∀ i, s.Ready (rs (ds i)).l)
    (short : ∀ i, s.Short (rs (ds i)).o.p f x) :
    (b.view s).Morning (b.row ∘ ds) f x := by
  obtain ⟨L,hL⟩ := h.sees s f x
  exact ⟨L,fun i => hL _ (ready i) (short i)⟩

end Lookout

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
