module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Meter

/-!
# Packets with widths converging from either side
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest


open PIT Supply

variable {I : Type} {M : Machine I}

/-- The year of the entry is used as an upper bracket; reflecting it through the
nominal width gives a lower bracket. -/
structure WideL {N : I → Ac.{0}} (s : Station I) (p : Sheet N Idle) : Prop where
  approaches : Approaches s.U s.F p.tag.year p.tag.width
  allowed : Allowed s.U s.K s.F p.box.use
  term : ∀ᶠ i in s.U.f, ∀ j,
    let x := (p.box i).term j
    deg (word x) = x.g ∧
      p.tag.width + p.tag.width - p.tag.year i ≤ (word x).width ∧ (word x).width ≤ p.tag.year i

structure BroadL (M : Machine I) (s : Station I) (r : Roles I) (p : Sheet M.N Idle) : Prop
    extends WideL s p where
  usage : Usage s.U s.K s.F r p.box.use
  bound : ∃ c, ∀ᶠ i in s.U.f, weight M p.box i ≤ c

def YearNN (U : UFrame I) {N : I → Ac.{0}} (b : Batch N) : Prop :=
  ∀ᶠ i in U.f, ∀ j, 0 ≤ (word ((b i).term j)).width

structure MeterL (s : Station I) (m : I → Marker) (p : Sheet M.N Idle) : Prop
    extends WideL s p where
  regular : s.Open p.box.use
  badge : Badge s p.box m
  mass : ∃ c, ∀ᶠ i in s.U.f, weight M p.box i * s.unit m i ≤ c

structure GlintL (s : Station I) (m : I → Marker) (p : Sheet M.N Idle) : Prop
    extends MeterL s m p where
  white : s.F.White p.tag.width
  nn : YearNN s.U p.box

namespace Stock
variable (S : Stock M)

structure OKL (p : Sheet M.N Idle) : Prop extends BroadL M S.s S.w.roles p where
  policy : S.policy p.box.use

/-- Same testers, broader supply. -/
@[implicit_reducible] def bookL : Program M S.U Idle S.F :=
  { S.book with ok := S.OKL }

abbrev PacketL := S.bookL.Packet
abbrev testL := S.bookL.test

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
