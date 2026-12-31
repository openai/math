module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Walk

/-!
# Single receipt criterion

Upgrading `Fragrant` to `Aroma`, given an invariant wage on a clear ribbon.
The latter is extra data — e.g., from finite Galois descent.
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

open scoped _root_.Topology

def Sniff (P : Pantry g) (D : Daylight S) (K : Set S.clock.Color)
    (t : Terrain l y) (f : Face) (j : ℕ) (p : S.FanMap) (turn : W.Emb o.sys)
    (ε : ℝ) (x : Qty) (b : ℚ) : Prop :=
  ∃ (I : Type) (U : UFrame I) (u : Face) (d : Deck U), ∃ v A m,
    Berth t f u d ∧
    (P.district D p).Paid d (fun _ => t) f j K v ∧
    Tier d f 3 x A m ∧ Within U t turn (fun i => v i b (glyph d A i)) ε

def Fragrant (P : Pantry g) (D : Daylight S) (K : Set S.clock.Color)
    (t : Terrain l y) (f : Face) (j : ℕ) (p : S.FanMap) (turn : W.Emb o.sys) : Prop :=
  ∀ ε : ℝ, 0 < ε → Cofinal f (P.rate D K) (Sniff P D K t f j p turn ε)

def Turnstile (f : Face) (x : Qty) (fare : Sigils → ℝ) : Prop :=
  ∀ {I : Type} {U : UFrame I} {d : Deck U} {A A' m m'},
    d.Under f → d.Covers f →
    Tier d f 3 x A m → Tier d f 3 x A' m' →
      Tendsto (fun i => fare (glyph d A i) - fare (glyph d A' i)) U.f (𝓝 0)

structure Honest (t : Terrain l y) (turn : W.Emb o.sys) (op : Ribbon o S)
    (fare : ℚ → Sigils → ℝ) : Prop where
  top (ε : ℝ) : 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ b w (g : B.Cuts S W w),
    rdist (turn.app g) (op b w) / t.unit B.gears w < δ → fare b w < ε
  bottom (ε : ℝ) : 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ b w,
    fare b w < δ → ∃ g : B.Cuts S W w,
      rdist (turn.app g) (op b w) / t.unit B.gears w < ε

def Fair (f : Face) (a : ℚ) (fare : ℚ → Sigils → ℝ) : Prop :=
  ∀ {x b}, XP.Live f a x b → 0 < b → Turnstile f x (fare b)

/-- Finite-sum digestion from *any* mint waxes, any aggregate payment.
Also a sniff test authenticity check: payment can be issued without
assuming its existence, and its value is fixed by ordinary point jobs
(modulo vanishing tier error). -/
def Digest (o : Outpost B) (l : S.Scope o.p) (D : Daylight S) (r : Reservoir) : Prop :=
  ∀ {g : Rise l Unit} {P : Pantry g} {y} {t : Terrain l y} {K f j p}
    {I : Type} {U : UFrame I} {d : Deck U} {u} {v}
    {M} {s : Coffer g M} {x b A n},
    P.Gate r K t f j → Berth t f u d →
    (P.district D p).Paid d (fun _ => t) f j K v →
    (P.district D p).Cut s →
    Tier d f 3 x A n → XP.Live f (P.rate D K) x b → 0 < b →
    ∀ k : M × Lift → ∀ i, o.Cuts S (glyph d A i),
    (∀ m, WaxYears d (fun _ => t) ((s.mint m).fleck (fun _ => t) j) b (k m)) →
    ∀ ε : ℝ, 0 < ε → ∃ R : Finset (M × Lift), ∀ R' : Finset (M × Lift), R ⊆ R' →
      ∀ᶠ i in U.f, rdist (R'.sup fun m => k m i) (v i b (glyph d A i)) /
        t.unit B.gears (glyph d A i) < ε

structure Wind (o : Outpost B) (l : S.Scope o.p) (D : Daylight S) (r : Reservoir) : Prop where
  digest : Digest o l D r
  down : Down o l D r
  aroma {W : WireSys B.N}
    {g : Rise l Unit} {P : Pantry g} {y} {t : Terrain l y} {K f j p}
    {turn : W.Emb o.sys} {op fare} (a : ℚ) : 0 < a →
    P.Clear D r K t f j p op → Honest t turn op fare → Fair f a fare →
      Fragrant P D K t f j p turn → Aroma P D K t f j p turn

end OAI.NumberTheory.Langlands.LatticeModifications.Anther
