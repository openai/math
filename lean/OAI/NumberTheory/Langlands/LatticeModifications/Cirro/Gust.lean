module
public import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Tailor

/-!
# A gust on an assay

A dynamic occurrence credential: a cofinal menu of assays can each
be sniffed arbitrarily close to a target shift. Used toward exchange. Here "dynamic" does not mean the ability
to take a single sequence approaching the shift at some (unspecified)
rate *as widths grow*. It means we can get arbitrarily close
*for each test* on the cofinal menu, but possibly with samples
different from test to test. Neither raw occurrence legitimacy
nor which assays one needs warranted by this definition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cirro
set_option autoImplicit false
open Filigree Wall Supply KH Filter PIT Moray Anther
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {W : WireSys B.N}

def Gust (P : Pantry g) (D : Daylight S) (K : Set S.clock.Color)
    (t : Terrain l y) (f : Face) (j : ℕ) (p : S.FanMap) (turn : W.Emb o.sys)
    (a : Offset S.n F) : Prop :=
  ∀ ε : ℝ, 0 < ε → Cofinal f (P.rate D K) (fun x b =>
    ∃ᶠ a' in 𝓝 a, ∃ p', p.ShiftsTo p' a' ∧ Sniff P D K t f j p' turn ε x b)

structure Wake (o : Outpost B) (l : S.Scope o.p) (D : Daylight S) (r : Reservoir) : Prop where
  fragrant {g : Rise l Unit} {P : Pantry g} {K : Set S.clock.Color}
    {y : ℕ → S.QuakeShape} {t : Terrain l y} {f : Face} {j : ℕ}
    {p q : S.FanMap} {W : WireSys B.N} {turn : W.Emb o.sys} {a : Offset S.n F} :
    Gust P D K t f j p turn a →
    P.Gate r K t f j →
    p.ShiftsTo q a →
    Fragrant P D K t f j q turn

end OAI.NumberTheory.Langlands.LatticeModifications.Cirro
