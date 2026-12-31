module

public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Clear
public import OAI.NumberTheory.Langlands.WireSys.Attained

/-!
# Cofinal horizontal proximity of static unary Era payments

Near is measured tier by tier, directly in rank distance to the horizontal image.
We seek it only on cofinal palette widths — for example on an affine ray with
strictly positive leading widths. Even for each tolerance separately. On the other
hand we still ask for it at **all** tickets of the chosen nominal width in that
trajectory; and, to buy static receipts, may ask it on all trajectories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Anther

open Filigree Wall Supply KH Filter PIT Moray
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}
  {I : Type} {U : UFrame I} {d : Deck U} {u : Face}
  {D : Daylight S} {r : Reservoir} {P : Pantry g}
  {W : WireSys B.N} {turn : W.Emb o.sys}

abbrev Within (U : UFrame I) (t : Terrain l y) (turn : W.Emb o.sys)
    {w : I → Sigils} (k : ∀ i, o.Cuts S (w i)) (ε : ℝ) : Prop :=
  ∀ᶠ i in U.f, ∃ g : B.Cuts S W (w i), rdist (turn.app g) (k i) /
    t.unit B.gears (w i) < ε

abbrev Near (U : UFrame I) (t : Terrain l y) (turn : W.Emb o.sys)
    {w : I → Sigils} (k : ∀ i, o.Cuts S (w i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → Within U t turn k ε

def Cofinal (f : Face) (a : ℚ) (good : Qty → ℚ → Prop) : Prop :=
  ∀ c c' : ℚ, 0 ≤ c → c < c' → ∀ n : ℚ,
    ∃ x b, (∀ i ∈ f, n ≤ x i) ∧ c < b ∧ b < c' ∧
      XP.Live f a x b ∧ good x b

def Cofi (d : Deck U) (t : Terrain l y) (f : Face) (a : ℚ)
    (turn : W.Emb o.sys) (v : I → Ribbon o S) : Prop :=
  ∀ ε : ℝ, 0 < ε → Cofinal f a fun x b =>
    ∀ {A m}, Tier d f 3 x A m →
      Within U t turn (fun i => v i b (glyph d A i)) ε

def Low (d : Deck U) (t : Terrain l y) (f : Face) (a : ℚ)
    (turn : W.Emb o.sys) (v : I → Ribbon o S) : Prop :=
  ∀ {x b A m}, Tier d f 3 x A m → XP.Live f a x b → 0 < b →
    Near U t turn (fun i => v i b (glyph d A i))

/-- At each berth just some actual payment tested. Its horizontal cofinal
condition is on the ribbon aggregate, not individual point candles. -/
def Aroma (P : Pantry g) (D : Daylight S) (K : Set S.clock.Color)
    (t : Terrain l y) (f : Face) (j : ℕ) (p : S.FanMap) (turn : W.Emb o.sys) : Prop :=
  ∀ {I : Type} {U : UFrame I} {u} {d : Deck U}, Berth t f u d →
    ∃ v, (P.district D p).Paid d (fun _ => t) f j K v ∧
      Cofi d t f (P.rate D K) turn v

def Down (o : Outpost B) (l : S.Scope o.p) (D : Daylight S) (r : Reservoir) : Prop :=
  ∀ {W : WireSys B.N} [W.Attained]
    {I : Type} {U : UFrame I} {d : Deck U}
    {g : Rise l Unit} {P : Pantry g} {y} {t : Terrain l y} {K f j p u}
    {turn : W.Emb o.sys} {v},
    P.Gate r K t f j → Aroma P D K t f j p turn →
    Berth t f u d → (P.district D p).Paid d (fun _ => t) f j K v →
      Low d t f (P.rate D K) turn v

end OAI.NumberTheory.Langlands.LatticeModifications.Anther
