module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Party.Feast
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Gravy
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Chalet

/-! Cooling service. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna

open Wall Drift _root_.Filter MGL Supply

variable [GenericKit.{0}] {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {B : Backdrop} {hub : Col} {f : Face} {t : Tuner}
    (a a' : Antenna S B hub f t)
    [VelocityKit.{0}] [Serre.Available.{0}] 

namespace Chalet
variable {a} (c : a.Chalet)

def Cooled (b : Buffet) (R ε : ℝ) (r : c.Rink) (D : Dress) (z : ℝ) :=
  ∃ G : Show S f D, Good a a' G z ∧
    ∀ P : a.s.Party a.o D, a.Watches G P →
      P.Cool b (c.snow r P) R ε

def Chill :=
  ∀ race, c.Team race → ∀ n : ℕ,
  ∀ C > 0, ∀ ε > 0, ∀ z, ∃ q₀ w R,
    ∀ (b : Buffet), b.n = S.clock.totalDim → b.N = portions b.n →
      b.c = C → q₀ ≤ b.q → ∀ G, b.Funds G R w ε →
        ∀ K d x r, c.Neat race n K d x r →
          ∀ D, Together a a' b D → c.Cooled a' b R ε r D z

end Chalet
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna
