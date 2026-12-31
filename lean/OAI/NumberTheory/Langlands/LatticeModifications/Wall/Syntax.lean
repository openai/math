module

public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallMeadow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Build
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.AG.GD.Stable
public import OAI.NumberTheory.Langlands.AG.Rows

/-!
# Single-center height descent criterion

This file defines inputs and outputs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {D : Setting R}

def Axle.spot {X : Space R.k} (x : X R.home) : X.Pt :=
  bpt ((ptIso _).hom ≫ ofPoint x)

/-- Same as canopy. -/
def Badge.shade (b : Badge S R.home) (l : ℕ) : Set (S.atlas l).Pt :=
  (S.gd l).hull {Axle.spot (b.low l)}

namespace Axle

def zero (S : Shape R) : R.meadow S.Rung R.home := fun _ => 0

/-- The slice should meet the orbit in an isolated point. -/
def Isolated (b : Badge S R.home) (f : R.meadow S.Rung ⟶ S.atlas ⊤) : Prop :=
  ∃ (l : ℕ) (s : Set (R.meadow S.Rung).Pt),
    IsOpen s ∧ spot (zero S) ∈ s ∧ ∀ z ∈ s,
      ptMap (f ≫ S.forget le_top) z ∈ b.shade l →
      z = spot (zero S)

def clock (S : Shape R) : Parameter (GD.discrete (R.line ×ₛ R.meadow S.Rung)) where
  val x := core.proj R.p _ x.1
  map φ x := congrArg (fun h => h.hom x.1) (core.map_proj R.p φ).symm
  inv e := congrArg (fun x => core.proj R.p _ x.1) (e.src.symm.trans e.tgt)

end Axle

structure Axle (D : Setting R) (S : Shape R) where
  b : Badge S R.home
  draw : R.meadow S.Rung ⟶ S.atlas ⊤
  U : Set D.D
  poly : VHeight (Axle.clock S)
  r : ℝ

namespace Axle

variable (a : Axle D S)

structure Good : Prop where
  large : a.U ∈ D.plaques.large
  zero : a.draw.app (Axle.zero S) = a.b.data
  isolated : Isolated a.b a.draw
  pos : 0 < a.r
  verdant : a.poly.Verdant
  nonneg : 0 ≤ a.poly
  punctual (A : ValEnv R.k) (t : R.line A.R) (z : R.meadow S.Rung A.R) (ht) :
    a.poly A ⟨(t,z),ht⟩ ≠ 0 → A.center z = spot (Axle.zero S)

abbrev window : Set D.Stone := D.plaques.extend a.U

open MulOpposite Scene

def sat : Set D.Stone :=
  { d | ∃ j ∈ a.b.stabilizer, op j • d ∈ a.window }

variable {F : FieldOver R.toGround} {C : Scene S F}

def Pinned (x : C.Framed) (d : D.Stone) : Prop :=
  x.pilot.badge.coast = a.b.coast ∧ d ∈ a.window

abbrev Tariff (D : Setting R) (C : Scene S F) := C.Strings → D.Stone → ℝ

/-- Soundness at a nearby scene, compared with prices at the exact scene.
We require neither continuity nor any modulus for the labels here. -/
structure Compatible (s : ℝ) (f : Tariff D (residual S F)) (g : Tariff D C) : Prop where
  near : C.TagsNear (residual S F) s
  smul (j : R.JAll) (x : C.Strings) (d) : g (j • x) d = g x (op j • d)
  support (x : C.Framed) (d) :
    g x.strings d ≠ 0 → ∃ j : R.JAll, a.Pinned (j⁻¹ • x) (op j • d)
  test (x : C.Framed) (y : (residual S F).Framed) (d e) :
    a.Pinned x d → a.Pinned y e → g x.strings d ≠ f y.strings e →
    ∃ δ, 0 < δ ∧ δ ≤ s ∧
      ¬CrossNear (.const δ) x.strings y.strings ∧
      (CrossNear (.const (a.r * δ)) x.strings (a.b.coast.radio F) ∨
       CrossNear (.const (a.r * δ)) y.strings (a.b.coast.radio F))

structure Weather (t : unitBall F.K) (s : ℝ) (f : Tariff D (residual S F)) : Prop where
  ne : t ≠ 0
  small : ‖t‖ < 1
  pos : 0 < s
  le : s ≤ -Real.log ‖t‖ / 2
  self : a.Compatible s f f
  sample (x : (residual S F).Framed) (d) (z : R.meadow S.Rung F.ring)
    (u : R.line F.ring) (hu) :
    d ∈ a.window →
    x.pilot.badge = a.b →
    (R.meadow S.Rung).map F.red z = zero S →
    x.pilot.data = a.draw.app z →
    core.proj R.p F.ring u = (t : F.ring) →
    f x.strings d = a.poly F.naturalEnv ⟨(u,z),hu⟩

def Viable : Prop :=
  ∃ (F : FieldOver R.toGround), ∃ t s f, a.Weather (F := F) t s f

variable (X : Screen D S)

def port (d : D.Stone) : X.space.Pt :=
  spot (X.spIncl.app (X.reading.pick a.b.inspector d))

/-- Conclusion for a height on a screen (not yet a divisor). -/
structure Turns (T : Trait S) (h : VHeight (X.param T)) : Prop where
  verdant : h.Verdant
  nonneg : 0 ≤ h
  support (A : ValEnv R.k) (x : X.space A.R) (hx) :
    h A ⟨x,hx⟩ ≠ 0 → ptMap X.base (A.center x) ∈ a.b.shade X.level
  dry (A : ValEnv R.k) (x : X.space A.R) (hx) (d) :
    A.center x = a.port X d → d ∉ a.sat → h A ⟨x,hx⟩ = 0
  wet (A : ValEnv R.k) (x : X.space A.R) (hx) (d) (z : R.meadow S.Rung A.R) :
    A.center x = a.port X d → d ∈ a.window → A.center z = spot (zero S) →
    X.base.app x = (S.forget le_top).app (a.draw.app z) →
    h A ⟨x,hx⟩ = a.poly A ⟨(X.t.app x,z),hx⟩
  nudge {F : FieldOver R.toGround} {t s f} :
    a.Weather (F := F) t s f → ∀ N, Layer.AtNudge t h N 0
  pays {F : FieldOver R.toGround} {t s f} :
    a.Weather t s f →
    ∀ {C : Scene S F} {g : Tariff D C}, a.Compatible s f g →
      ∀ (y : C.Framed) d (x : X.space F.ring) (hx), X.reading.Arrived t y.pilot d x →
        h F.naturalEnv ⟨x,hx⟩ = g y.strings d

end Axle

class AxleLaw (S : Shape R) : Prop where
  turn {D : Setting R} {a : Axle D S}
    (hg : a.Good) (hv : a.Viable)
    {X : Screen D S} (hx : X.Valid) (he : X.Exhibits a.b a.U) :
    ∃ l, ∀ Z : Screen D S, X ≤ Z → Z.Valid → l ≤ Z.level →
      ∀ T : Trait S, ∃ h, a.Turns Z T h

  board (b : Badge S R.home) :
    ∃ l, ∀ {D : Setting R} (Z : Screen D S), Z.Valid → l ≤ Z.level →
      ∀ {F : FieldOver R.toGround} (C : Scene S F)
        {t : unitBall F.K}, t ≠ 0 → ‖t‖ < 1 →
        ∀ x : Z.space F.ring,
          core.proj R.p _ (Z.t.app x) = (t : F.ring) →
          ptMap Z.base (F.naturalEnv.center x) ∈ b.shade Z.level →
          ∃ (y : C.Framed), ∃ d, Z.reading.Arrived t y.pilot d x

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
