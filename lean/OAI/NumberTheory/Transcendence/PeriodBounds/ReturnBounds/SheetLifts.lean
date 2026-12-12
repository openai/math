module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ArithmeticReturns
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GeometricSheets

/-!
# Two sheets: setting and geometric lifts

For §4 of *Arithmetic estimates* (also applications).

A pair consists of a space Z with a map to the fixed affine base
and two disks and path on Z with compatible marking. We have
extracted the precise notion of Z' used in §4: geometric component
of the affine pullback, over a common field (`Corner`, universal
property formulation).

We assert that under a fixed spreading we can always lift a converging
pair (field degree changes by a bounded factor), inside the local chart.
Also dominance/étaleness for any such component.

Credits as in ReturnBounds.Window.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open MarkedSystems Filter _root_.Topology

/-- Fixed spreading. As in §4, use smooth irreducible affine bases.
(The fixed spreading permitting a finite function field extension,
working on the lifted component as usual.) Even a general fixed
étale map of this kind works in §4. -/
structure Widen (H W : Hall) extends Pass H W where
  pointed : toPass.Pointed
  etale : toPass.ψ.Etale

variable {W H Z Y : Hall}

section Pullback

variable {L : IntermediateField ℚ ℂ}

/-- Compatibility with the constants over a common field. -/
def Aligns (H : Hall) (h : H.E ≤ L)
    {R : Type} [CommRing R] [Algebra L R] (f : H.A →+* R) : Prop :=
  ∀ c, f (algebraMap H.E H.A c) = algebraMap L R (IntermediateField.inclusion h c)

/-- Compatibility on points, for maps into H and Z over L. -/
structure Conjoint {R : Type} [CommRing R] [Algebra L R]
    (w : Hom H W) (f : Hom Z W) (le : H.E ≤ L) (le' : Z.E ≤ L)
    (h : H.A →+* R) (z : Z.A →+* R) : Prop where
  left : Aligns H le h
  right : Aligns Z le' z
  comm : h.comp w.ψ = z.comp f.ψ

/-- Universal property of the pullback, after extending constants to L. -/
structure Pull {R : Type} [CommRing R] [Algebra L R]
    (w : Hom H W) (f : Hom Z W) (le : H.E ≤ L) (le' : Z.E ≤ L)
    (h : H.A →+* R) (z : Z.A →+* R) : Prop where
  square : Conjoint w f le le' h z
  universal {T : Type} [CommRing T] [Algebra L T] (u : H.A →+* T) (v : Z.A →+* T)
    (t : Conjoint w f le le' u v) :
    ∃! g : R →ₐ[L] T, g.toRingHom.comp h = u ∧ g.toRingHom.comp z = v

/-- Geometric component of the pullback. -/
structure Corner (w : Hom H W) (f : Hom Z W) (g : Hom Y H) (back : Hom Y Z) : Prop where
  comm : w.comp g = f.comp back
  component :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra Y.E R)
      (h : H.A →+* R) (z : Z.A →+* R) (p : R →ₐ[Y.E] Y.A),
      Pull w f g.le back.le h z ∧
      p.toRingHom.comp h = g.ψ ∧ p.toRingHom.comp z = back.ψ ∧
      Clopen p.toRingHom

end Pullback

/-- One marked pair of disks with path. -/
structure Pair (W : Hall) (σ : Type) [Fintype σ] where
  Z : Hall
  pass : Pass Z W
  link : Link Z σ

variable {σ : Type} [Fintype σ]

def Port.Over (P : Port Y σ) (back : Pass Y Z) (S : Port Z σ) : Prop :=
  P.center = S.center ∧ P.r = S.r ∧ ∀ z ∈ P.disk, back.lift (P.mark z) = S.mark z

namespace Pair

/-- A lift of the pair. -/
structure Above (s : Pair H σ) (w : Widen H W) (p : Pair W σ)
    (back : Pass s.Z p.Z) : Prop where
  corner : Corner w.toHom p.pass.toHom s.pass.toHom back.toHom
  compat : w.toPass.comp s.pass = p.pass.comp back
  fine : s.link.fine.Over back p.link.fine
  coarse : s.link.coarse.Over back p.link.coarse
  path (t) : back.lift (s.link.path t) = p.link.path t

def LiftOf (s : Pair H σ) (w : Widen H W) (p : Pair W σ) : Prop :=
  ∃ back, s.Above w p back

abbrev degree (p : Pair W σ) := Module.finrank ℚ p.Z.E

/-- Both disks and the path approach the anchor, also in the marking. -/
def Closing (p : ℕ → Pair W σ) : Prop :=
  ∀ V ∈ 𝓝 W.zero, ∀ᶠ n in atTop, (p n).link.In (p n).pass V

end Pair

/-- Lifting paths and sheets through a spreading. -/
structure Upstairs : Prop where
  back {H W Y Z : Hall} {w : Hom H W} {f : Hom Z W} {g : Hom Y H} {b : Hom Y Z}
      (h : Corner w f g b) (het : w.ψ.Etale) :
    b.ψ.Etale ∧ Function.Injective b.ψ
  upstairs {H W : Hall} (w : Widen H W) {σ : Type} [Fintype σ]
      (p : ℕ → Pair W σ) (hp : Pair.Closing p) :
    ∃ (q : ℕ → Pair H σ) (D : ℕ), Pair.Closing q ∧
      ∀ᶠ n in atTop, (q n).LiftOf w (p n) ∧ (q n).degree ≤ D * (p n).degree

/-! ## Marking unmarked data

With the convention that the connecting path joins the two centers.
-/

structure Disk (Z : Hall) (σ : Type) [Fintype σ] where
  center : σ → ℂ
  r : ℝ
  pos : 0 < r
  pt : (σ → ℂ) → Z.Pt
  holo (f : Z.A) : AnalyticOnNhd ℂ (fun z => pt z f) (Metric.ball center r)

abbrev Disk.ball (D : Disk Z σ) := Metric.ball D.center D.r

def Port.surface (P : Port Z σ) : Disk Z σ where
  center := P.center
  r := P.r
  pos := P.pos
  pt := Z.loc ∘ P.mark
  holo := P.holo

structure Twin (Z : Hall) (σ : Type) [Fintype σ] where
  fine : Disk Z σ
  coarse : Disk Z σ
  path : Path (fine.pt fine.center) (coarse.pt coarse.center)

def Twin.image (t : Twin Z σ) : Set Z.Pt :=
  t.fine.pt '' t.fine.ball ∪ t.coarse.pt '' t.coarse.ball ∪ Set.range t.path

def Link.surface (l : Link Z σ) : Twin Z σ where
  fine := l.fine.surface
  coarse := l.coarse.surface
  path := l.path.map Z.loc.continuous

/-- Mark any sequence of pairs approaching x. -/
def MarkLinks : Prop :=
  ∀ {W : Hall} {Z : ℕ → Hall} (f : ∀ n, Hom (Z n) W)
    {σ : Type} [Fintype σ] (t : ∀ n, Twin (Z n) σ),
    (∀ U ∈ 𝓝 W.a, ∀ᶠ n in atTop, Set.MapsTo (f n).pt (t n).image U) →
    ∃ (g : ∀ n, Pass (Z n) W) (l : ∀ n, Link (Z n) σ),
      (∀ n, (g n).toHom = f n ∧ (l n).surface = t n) ∧
      ∀ V ∈ 𝓝 W.zero, ∀ᶠ n in atTop, (l n).In (g n) V

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
