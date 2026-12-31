module

public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Point

/-!
# Stationary Unary Mint Licenses

Low-tier counterpart to PointDraw (tier zero).
No activation through rank at any other plaque or appointment implied.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Moray.Pantry

open Filigree Wall Supply KH Filter PIT
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}
  {E : WireSys B.N}

def Gum (P : Pantry g) (D : Daylight S)
    (K : Set S.clock.Color) (t : Terrain l y) (f : Face) (j : ℕ) (v : S.FanMap)
    (e : E.Emb o.sys) : Prop :=
  ∃ (M : Type) (_ : Countable M) (s : Coffer g M)
      (ρ : M × Lift → B.Opals S E),
    (P.district D v).Cut s ∧
    ∀ {I : Type} {U : UFrame I} {d : Deck U} {u : Face}, Berth t f u d →
      ∀ {x b A n}, Tier d f 0 x A n → XP.Live f (P.rate D K) x b → 0 < b →
        ∀ m, WaxYears d (fun _ => t)
          ((s.mint m).fleck (fun _ => t) j) b
          (fun i => (get e (ρ m)) b (glyph d A i))

end Moray.Pantry

end OAI.NumberTheory.Langlands.LatticeModifications
