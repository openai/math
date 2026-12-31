module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Still.Engaged.Engagement
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Vetted
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Civil

/-!
# Entry interface for peak grounding

A vetting law for the given fleet and vox guarantees the era bookkeeping
for the spire: operation and both almanacs (pair revenue and blending),
as well as authorization to charge at any allowed depot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open CategoryTheory.Langlands

open Supply Costume Emission Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}

/-- Patch includes the legends on these slots for every permitted province. -/
def Still.Range (t : Terrain l y) (Pch : Legend.Patch l) (s : Spire l)
    (allows : Province l → Prop) : Prop :=
  ∀ P', allows P' → P'.Honest ∧ P'.inside s.q ∧
    ∀ d, Pch.OpenAt (P'.legend y (s.slot d)) t.venue

variable [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

structure Vetting (H : Fleet R p) (D : Vox R p C) : Prop where
  vetted
    {G : Type} [Field G] [NumberField G] {setup : FieldSetup G}
    {l : setup.Scope p} {y : ℕ → setup.QuakeShape} {t : Terrain l y}
    {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {σ : Script} {P : Plate l E σ}
    {x : Tape P D}
    {s : Spire l} {Ω : Worth.Mask setup} {e : Eagle s Ω}
    {a : Still x U t} {Pch : Legend.Patch l} {dim : Finset ℕ → ℝ → ℝ}
    {v : s.Stays t.venue} {f g : Face} {lit : a.shot.run.Lit}
    {k : PIT.Dials I} {allows : Province l → Prop} :
    a.Engaged H Pch dim e f g → P.win.Civil → Gates (a.wheel g k) →
    Still.Range t Pch s allows → (a.floor H v e lit g k).Vetted allows

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
