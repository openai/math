module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.SeedGate
public import OAI.NumberTheory.RankCircuits.Sharp.Test.Perturbation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open DeskTheory Encoder NumberField

def ConsoleSupply : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Scene) (T : Tripods S)
    (P : Setup F S) [Laws P]
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      Games K T P

theorem transmission [PrismAPI] (local_ : Local)
    (digits : DigitSupply) (layouts : Layouts) (games : ConsoleSupply) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (F : Type) [Field F] [NumberField F]
        (S : Scene), Tripods S →
          ∀ P : Setup F S, Laws P → Engines P C := by
  obtain ⟨C₀,_,fuel⟩ := fuel_supply digits
  have hA := Token.reserve_big C₀
  obtain ⟨C,hC,get⟩ := layouts (Token.reserve C₀) (by cash)
  refine ⟨C, by cash, ?_⟩
  intro F _ _ S T P laws K _ _ _ _ ι
  obtain ⟨focus,_,wide⟩ := fuel K
  obtain ⟨ϖ,r,hr,layers⟩ := local_ K
  have loc : Localized S ϖ := by
    intro _ _ u
    exact ⟨r,⟨⟨(layers u.w u.pos).some,hr⟩⟩⟩
  have play : Games K T P := games F S T P K
  obtain ⟨f⟩ := Crown.fuel ϖ wide
  obtain ⟨D,hD,supply⟩ := get K ϖ f.B f.big
  refine ⟨D,f.big.trans hD,play.seed ι f hD loc,?_⟩

  intro soft m L a hs g hg
  obtain ⟨table,vocab⟩ := Token.responses focus le_rfl hs.pos hs.lower hs.upper
  obtain ⟨U,hU,event⟩ := supply soft m L a hs g hg table
  refine ⟨U,hU, fun w => (event w).mono ?_⟩
  intro v hv b fit
  obtain ⟨d,good,lo,hi,size,l,valid⟩ := hv b fit
  exact ⟨d,good,play.works ι f loc hs hA (hC.trans hg) vocab valid,lo,hi,size⟩

end OAI.NumberTheory.RankCircuits.Sharp
