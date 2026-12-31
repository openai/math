module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Edge
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Window.SideLit
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidenBare

/-!
# Bare width edge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album

open Lander Supply Filter Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D}
    {b b' : Album x U} {a : b.Snap}

open Emission

abbrev pair (b b' : Album x U) : PairYears K (s.theme I) :=
  ⟨b.run.years, fun i => (b'.run.years i).lamp⟩

lemma ExtendsTo.spans (e : b.ExtendsTo b') (o : P.win.SideLit) :
    (b.pair b').Spans U (b.W/b'.W) := by
  obtain ⟨s,h⟩ := o.slide e.pos e.le
  exact ⟨fun _ => s,div_pos e.pos (e.pos.trans_le e.le),
    fun _ => b.W/b'.W,tendsto_const_nhds,.of_forall fun _ => h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album
