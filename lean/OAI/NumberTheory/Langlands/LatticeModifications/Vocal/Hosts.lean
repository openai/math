module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Stage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vocal

open CategoryTheory.Langlands
open ArithmeticShtukas Cyc

variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
variable {K : LabelKit} {G : EN.Geo K} {R : RateAtlas K} {p : Nat.Primes}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {r : KitRep K (FB C)}

def Hosts (a : Vocal r G) (q : Choir R G p) (M : Mixer p C) : Prop :=
  ∀ U, IsOpen U → U ⊆ punct p →
    ∃ (s : Study (Cyc.K p)), ∃ g, U ⊆ s.region ∧ s.RegOn U id ∧
      M.watch U g ∧ a.Motions q s U g

end OAI.NumberTheory.Langlands.LatticeModifications.Vocal
