module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveValid

/-!
# Embedding in another arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}
variable {S : WireSys B.R.N}

/-- A realization, with optional validity condition. -/
structure Venue {B : Base} [B.R.NeutralTensor] (S : WireSys B.R.N) where
  base : Base
  [nt : base.R.NeutralTensor]
  m : Map B.R base.R
  emb : S.Emb (base.R.wireOver (B.R.nInclT.seq m.bundleT))

namespace Venue

attribute [instance] nt

variable (e : Venue S)

abbrev R := e.base.R
abbrev F := B.R.nInclT.seq e.m.bundleT

/-- Arithmetic model. -/
@[instance_reducible]
def model : S.ArithModel := ⟨e.R,e.F,e.emb⟩

/-- Decode into cuts on the images of the wires. -/
abbrev cut := e.model.cut (X := X)

/-- By strong preserving extension to a valid base. -/
structure Valid : Prop where
  base : e.base.Valid
  strong : e.m.Strong
  preserves : B.Preserves e.base e.m

theorem Valid.neutral (h : e.Valid) (X) : (e.F.bundle X).Neutral :=
  e.R.neutral_ofN (h.strong.neutral X)

end Venue

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
