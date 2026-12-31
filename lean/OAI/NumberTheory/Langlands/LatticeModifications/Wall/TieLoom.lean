module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Inspection
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Till.Etch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmMap
public import OAI.NumberTheory.Langlands.AG.GD.Trim
public import OAI.NumberTheory.Langlands.AG.Ideal
public import OAI.NumberTheory.Langlands.AG.GD.Airy

/-!
# Wall looms

Paper 4, saturation/insertion. API to produce all prices and guarded
approximations from a lace.

Start with X a farm. An accent permits imposing compatibility with
extra deformations whenever these also act as ordinary arrows on the
reduced special fiber. All principalizations needed are of compatible
ideals on X itself.

The resulting primitive prices live on X itself (resolved on a
refinement). This avoids dependence of inspection constants on later
resolution or later co-measured fees.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {O P : Layer S}

namespace Farm

/-- The test conditions on any farm allowing guards. -/
structure Clear (X : Farm O) : Prop where
  chart : Charted X.space
  airy : X.gd.Airy
  dense : Dense X.param.sec.zeroSetᶜ

lemma Clear.chartArr {X : Farm O} (c : X.Clear) : Charted X.gd.arr :=
  (c.airy.arr c.chart).1

lemma Clear.denseArr {X : Farm O} (c : X.Clear) :
    Dense (ptMap X.gd.src ⁻¹' X.param.sec.zeroSetᶜ) :=
  c.dense.preimage (c.airy.arr c.chart).2

/-- On the initial farm only, arrows reduced at t = 0 admit
a retraction onto the special arrows. -/
structure ClearBase (X : Farm O) : Prop extends X.Clear where
  special : Charted X.special.space
  closed : ClosedImm X.spIncl
  range : Set.range (ptMap X.spIncl) = X.param.sec.zeroSet
  mirrors {W : Space R.k} : Charted W →
    ∀ (u : W ⟶ X.gd.arr) (x : W ⟶ X.special.space),
      x ≫ X.spIncl = u ≫ X.gd.src →
      ∃ a, a ≫ X.special.gd.src = x ∧ a ≫ X.special.gd.tgt ≫ X.spIncl = u ≫ X.gd.tgt ∧
        ∀ ⦃Z : Space R.k⦄ (v : Z ⟶ W) (b), b ≫ X.gdSp.arr = v ≫ u → v ≫ a = b
  trim : X.special.gd.Trim

/-- Optional additional deformation to respect on X. -/
structure AccentLink (X : Farm O) where
  U : Space R.k
  f : U ⟶ X.space
  g : U ⟶ X.space

variable {X : Farm O} in
/-- After reduction, extra arrows act as ordinary arrows. -/
structure AccentLink.Nice (a : X.AccentLink) : Prop where
  chart : Charted a.U
  time : a.f ≫ X.t = a.g ≫ X.t
  projects {W : Space R.k} (hw : Charted W)
    (u : W ⟶ a.U) (x : W ⟶ X.special.space)
    (h : x ≫ X.spIncl = u ≫ a.f) :
    ∃ v, v ≫ X.special.gd.src = x ∧ v ≫ X.special.gd.tgt ≫ X.spIncl = u ≫ a.g

abbrev Accent (X : Farm O) := Set X.AccentLink

namespace Accent
variable {X : Farm O} (a : X.Accent)

def Nice : Prop := Set.Finite a ∧ ∀ b ∈ a, b.Nice

structure Pure (I : QIdeal X.space) : Prop where
  fg : I.FG
  sub : I.vanishing ⊆ X.param.sec.zeroSet
  keeps : X.gd.KeepsIdeal I
  respects : ∀ b ∈ a, I.pull b.f = I.pull b.g

end Accent

/-- Dimension ranking. -/
structure Ladder (X : Farm O) where
  d : ℕ
  step : X.special.space.Pt → ℕ
  hi x : step x ≤ d
  mono {x y} : X.special.gd.hull {x} < X.special.gd.hull {y} → step x < step y

variable {X : Farm O} {Y : Farm P}

def testVal (X : Farm O) (I : QIdeal X.space) (z : X.param.Touch) : ℝ :=
  z.A.vIdeal (I.val z.x)

def Map.Level (f : Y.Map X) : Prop := f.layer.e = 1

lemma Map.Level.val {f : Y.Map X} (h : f.Level) {A} (y : Y.space A) :
    X.param.val (f.map.app y) = Y.param.val y := by
  change core.proj R.p A (X.t.app (f.map.app y)) = _
  erw [f.t,h,R.ram_one]; rfl

def Map.drop (f : Y.Map X) (h : f.Level) (z : Y.param.Touch) : X.param.Touch where
  A := z.A
  x := f.map.app z.x
  hx := by rw [h.val]; exact z.hx
  norm := by rw [h.val]; exact z.norm

/-- A single primitive price, including its underlying ideal and multiplier. -/
structure Reed (X : Farm O) where
  ideal : QIdeal X.space
  unit : ℝ

def Reed.eval (p : Reed X) (z : X.param.Touch) : ℝ :=
  p.unit * X.testVal p.ideal z

def Map.Polishes (f : Y.Map X) (I : QIdeal X.space) : Prop :=
  ∃ D : QIdeal.Stamp Y.space, D.ideal = I.pull f.map

/-- Even on a different model Y, principalizing the ideal means
this price is paid, and etched at the indicated zone. -/
structure Reed.Certified (p : Reed X) (a : Accent X) (L : EPicR X.special.gd)
    (zone : Set X.param.Touch) : Prop where
  pure : a.Pure p.ideal
  cash : Till.Cash p.unit
  pos : 0 < p.unit
  polish {P : Layer S} {Y : Farm P} (c : Y.Clear)
      (f : Y.Map X) (hf : f.Level) (h : f.Polishes p.ideal) :
    ∃ d : VDivR Y.param, RealCoeff.Rational d ∧
      (∀ z : Y.param.Touch, z.eval d = p.eval (f.drop hf z)) ∧
      (let M := EPicR.pull f.special.gdMap L - Y.cl d
       ∀ z : Y.param.Touch, f.drop hf z ∈ zone → Mild z M ∧ Mild z (-M))

end Farm

structure Loom (X : Farm O) (B I : Type*) extends Bean X.param.Touch B I where
  reed : B → I → X.Reed
  root : Fin count → X.special.space.Pt
  proximity : Fin count → QIdeal X.space

namespace Loom
variable {X : Farm O} {B I : Type*} [LinearOrder I]
variable (w : Loom X B I)
structure Works (l : Lace X.special.gd B I) (r : X.Ladder) (a : X.Accent) : Prop extends
    w.toBean.Inspects l where
  dimension : w.F.r = r.d
  rank (n) : w.F.dim n = r.step (w.root n)
  signature (n) : w.root n ∈ l.stratum (w.F.idx n)
  pure (n) : a.Pure (w.proximity n)
  center (n) : (w.proximity n).vanishing =
    ptMap X.spIncl '' X.special.gd.hull {w.root n}
  reach (z n) : w.reach z n = X.testVal (w.proximity n) z
  eval (z b i) : w.x z b i = (w.reed b i).eval z
  stampRate (b i) : (w.reed b i).unit = (l.stamp b i).rate
  stampIdeal (b i) : (w.reed b i).ideal.pull
    ((X.special.space.red (l.band i)).ι ≫ X.spIncl) =
      (QIdeal.Stamp.ofSec (l.stamp b i).line.val (l.stamp b i).sec).ideal
  stampVanish (b i) : (w.reed b i).ideal.vanishing =
    ptMap X.spIncl '' (l.band i \ l.stratum i)
  etched (b i) : (w.reed b i).Certified a (l.horiz b) {z | w.toBean.Guard z b i}

end Loom

class LoomAPI (S : Shape R) : Prop where
  weave {O : Layer S} {X : Farm O} (c : X.ClearBase) (r : X.Ladder)
    (a : X.Accent) (ha : a.Nice)
    {B I : Type} [Finite B] [Nonempty B] [LinearOrder I] [Finite I]
    {l : Lace X.special.gd B I} (v : l.Valid) :
    ∃ w : Loom X B I, w.Works l r a

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
