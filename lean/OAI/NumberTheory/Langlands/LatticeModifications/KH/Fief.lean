module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.PointLights
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Upstairs
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor

/-!
# Criteria for actual KH activation

At a stationary unary face. Issue an opal (cut on each sigil) per yaw;
in currency this will produce a high-fee plate for a torch.

Acceptance criterion `Fief`:
* Geometry: a site and a prediction R paid on the palette. (Across
  to Salary, the last calibration identity is in fact not needed;
  the `standard` knob when false will dispense with that identity,
  and this helps activation at points with real speed vector.)
* Point family: flecks, each with its own yaw opal.
* On each tier:
  * Fleck opals are honest stamps, literally contained in the opal.
  * The opal has rank predicted by R and is approximated by finite
    subfamilies.
  * Capture: at the epochs the displacement for a vertical calibration
    lies in specialization (see `debt`), up to small error in price.

Thus no room-extension hypothesis and no single-year conditions beyond
setting the opal to bottom at yaw zero. Activation will assume further
eligibility on the year family and the province: in particular, season
and legend. We need criteria at some aperture strictly larger than the
activation aperture.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open CategoryTheory.Langlands
open Supply PIT Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop} {o : Outpost B}
  {l : S.Scope o.p} {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

abbrev Ribbon (o : Outpost B) (S : FieldSetup F) :=
  ∀ (_ : ℚ) (w : Sigils), o.Cuts S w

abbrev glyph (d : Deck U) (A : I → Tokens) (i : I) : Sigils :=
  letters (d.tray i) (A i)

section
variable [Serre.Available.{0}]

section Capture

variable {P : Province l} {T : I → Terrain l y} {t : Terrain l y}
  {z : I → Badge → ℕ} {A : Badges}

/-- Era environmental displacement. -/
def displacement (P : Province l) (j : ℕ)
    (h : (Terrain.cap o T t z A).Valid U) (v : Viewport U) (f : P.O.Fee) :=
  ((Terrain.cap o T t z A).book h v).book.surface.env
    ((Terrain.land T t z).Home U A)
    (fun x => limUnder x.f (fun e => f (P.loc j e.2)))

/-- Debt: extent of displacement outside specialization at large width. -/
def debt (P : Province l) (j : ℕ)
    (h : (Terrain.cap o T t z A).Valid U) (v : Viewport U) (f : P.O.Fee)
    (m : ∀ i, o.Cuts S (A.withZoom (z i))) : ENNReal :=
  (elen _).eGap (displacement P j h v f).val
    (((Terrain.cap o T t z A).sound v).sub (fun i => genRed (v.W i) (m i)))

end Capture

variable (D : Daylight S) {P : Province l} (s : Site P)

def Capturing (d : Deck U) (T : I → Terrain l y)
    (g : Face) (j : ℕ) (a : ℚ) (r : I → Ribbon o S) (b : ℚ) (w : I → Sigils) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f,
    ∀ {A : Badges} {z : I → Badge → ℕ} {t},
      (∀ᶠ n in (d.epoch.inn i).f, w n = A.withZoom (z n)) →
      Terrain.On (d.epoch.inn i) g A z → (∀ b ∈ A, b.exp < 1) →
      XP.Live g a A.width b →
      Terrain.Fits g t → Terrain.Climate (d.epoch.inn i) g T t →
      ∀ h (v : Viewport (d.epoch.inn i)), (∀ n, v.width n = 1) →
      debt P j (T := T) (t := t) (z := z) (A := A) h v ((b : ℝ) • s.e)
        (fun n => r n b (A.withZoom (z n))) ≤ ENNReal.ofReal ε

variable (d : Deck U) (T : I → Terrain l y)
  (g : Face) (j : ℕ) (a : ℚ) (r : I → Ribbon o S)
  {M : Type} (φ : M → Fleck (fun i => (T i).venue) j)
  (k : M → I → Ribbon o S)

structure Secured (b : ℚ) (w : I → Sigils) : Prop where
  rank :
    Tendsto (fun i => rk (r i b (w i)) / (T i).unit B.gears (w i) -
      s.R ((T i).sched.pigment (w i).forget) b) U.f (𝓝 0)
  includes m : ∀ᶠ i in U.f, k m i b (w i) ≤ r i b (w i)
  dense : ∀ ε : ℝ, 0 < ε → ∃ R : Finset M, ∀ᶠ i in U.f,
    gap (r i b (w i)) (R.sup fun m => k m i b (w i)) ≤ ε * (T i).unit B.gears (w i)
  wax m : WaxYears d T (φ m) b (fun i => k m i b (w i))
  captures : Capturing s d T g j a r b w

structure Endowed (batch : ℕ) : Prop where
  morn m : Morning D U T g (φ m) a
  secures {x b W n} : XP.Live g a x b → 0 < b → Tier d g batch x W n →
    Secured s d T g j a r φ k b (glyph d W)

/-- Actual KH criterion. Batch specifies which markings to
test on (smaller is stronger; often batch 3). -/
structure Fief (batch : ℕ) (standard : Bool := true) : Prop where
  pos : 0 < a
  slots : g.slots = {j}
  ordinary : (y j).Ordinary
  zero i w : r i 0 w = ⊥
  pays : ∃ K, IsCompact K ∧ s.Pays K a standard ∧
    ∀ᶠ i in U.f, ∀ c ∈ g, (T i).colors c ∈ K
  secured : ∃ (M : Type) (φ : M → _) (k : _), Endowed D s d T g j a r φ k batch

end

/-!
## Finite revenue upgrade

At a finite family of flecks. Assume a revenue upper bound for
the join of their **specializations**, tested on fresh epochs
(freezing width and terrain). Then conclude a revenue upper bound
for their **join**, tested on stationary tiers. Requires Fitting
for the whole deck palette.

API only.
-/

section

variable {M : Type} [Fintype M]

/-- At year i, a revenue ceiling in specialization, at a fixed
positive yaw, on every fresh badge epoch.
(The bound R may depend on the yaw.) -/
def Ceiling (o : Outpost B) {l : S.Scope o.p}
    (T : I → Terrain l y) (g : Face) {j : ℕ}
    (φ : M → Fleck (fun i => (T i).venue) j) (a b : ℚ)
    (R : (S.clock.Pigment → ℝ) → ℝ) (i : I) : Prop :=
  ∀ {J : Type} {V : UFrame J}
    {A : Badges} {z : J → Badge → ℕ},
    Terrain.On V g A z → (∀ b ∈ A, b.exp < 1) →
    XP.Live g a A.width b →
    ∀ (v : M → ∀ n, o.Cuts S (A.withZoom (z n))),
      (∀ m, Query.Pass V.f
        (fun n => Terrain.wax o (T i) (φ m).blot ((φ m).center i) b
          (A.withZoom (z n))) (v m)) →
      ∀ W : ℝ, 1 ≤ W → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in V.f,
        rk (Finset.univ.sup fun m => genRed W (v m n)) ≤
          W * (R ((T i).sched.pigment A) + ε) * (T i).unit B.gears (A.withZoom (z n))

end

def FinUp (D : Daylight S) (o : Outpost B) (l : S.Scope o.p) : Prop :=
  ∀ {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape} {T : I → Terrain l y}
    {f g : Face} {j : ℕ}
    {M : Type} [Fintype M] {φ : M → Fleck (fun i => (T i).venue) j}
    {a b : ℚ} {R : (S.clock.Pigment → ℝ) → ℝ},
    Terrain.Fitting U f T → g ⊆ f → g.slots = {j} → (y j).Ordinary →
    (∀ m, Morning D U T g (φ m) a) →
    Continuous R → (∀ᶠ i in U.f, Ceiling o T g φ a b R i) →
    ∀ {d : Deck U} {x A n}, d.Under f → d.Covers g →
      XP.Live g a x b → 0 < b → Tier d g 3 x A n →
      ∀ k : M → ∀ i, o.Cuts S (glyph d A i),
        (∀ m, WaxYears d T (φ m) b (k m)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f,
          rk (Finset.univ.sup fun m => k m i) ≤
            (R ((T i).sched.pigment (glyph d A i).forget) + ε) *
              (T i).unit B.gears (glyph d A i)

end OAI.NumberTheory.Langlands.LatticeModifications.KH
