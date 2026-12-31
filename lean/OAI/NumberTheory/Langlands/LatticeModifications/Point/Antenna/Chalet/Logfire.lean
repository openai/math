module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Party.Feast
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Chalet

/-!
# Heating service, including mask

For any static costs with room γ and tension profile T, offers
a polynomial exponent β to set base width B (at scale x).
**Joint safety** across players and **through-heat** at lead player.
-/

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

variable {rr : Roster} {sh : Shape rr} {A : Ordnance sh}
    (p : Pantry A)

/-- At a particular room, scale, tray and dress. -/
def Burns (b : Buffet) (T : p.I → ℝ) (x r : ℝ)
    (R : c.Rink) (D : Dress) (z : ℝ) :=
  ∃ m, p.Close m b.δ ∧ ∃ U, p.Pools U x r ∧
  ∃ G : Show S f D, Good a a' G z ∧
    ∀ P : a.s.Party a.o D, a.Watches G P →
      P.Heat b (c.snow R P) p T m U

def Stoked (race : c.Race) (γ : ℝ) :=
  ∀ (b : Buffet), b.Clean → b.γ = γ →
  b.n = S.clock.totalDim → b.N = portions b.n → Till.Cash b.q →
  ∀ T : p.I → ℝ, Tight T b.Z →
  ∀ (n : ℕ) (K : c.Vault), IsCompact K → ∀ r > 0, ∀ z,
  ∃ β : ℕ, 0 < β ∧ ∀ᶠ x : ℝ in atTop,
    Till.Cash x →
    ∀ R, c.Neat race n K r x R →
      ∀ D, Together a a' (b.year β x) D →
      c.Burns a' p (b.year β x) T x r R D z

def Warm :=
  ∃ (rr : Roster) (sh : Shape rr) (A : Ordnance sh) (p : Pantry A),
    sh.dim = S.clock.totalDim ∧ p.Good ∧
    ∃ race, c.Team race ∧ ∃ γ > 0, c.Stoked a' p race γ

end Chalet
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna
