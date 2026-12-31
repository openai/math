module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Stub
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Aperture
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Octave
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Act
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bins.Many
public import OAI.NumberTheory.Langlands.GradeAccess.Tuned
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Bill
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TranslateWindow
public import OAI.NumberTheory.Langlands.GradeAccess.GradeAccessScore

/-!
# Bake a Cake

The shared final-tape construction of Paper 8 (neutral charts;
used also for exact calibration forward). Briefly:

* Given an active mesh pressure y, a bounded fresh bath and
  an octave choice (`Recipe`), take readings at all boxes
  (bandwidth 0.005), viewed physically at the octave.
* Bake (grade) with anyone's choice of sufficiently suitable bins.
  Obtain a Cake: normalized grade-and-limit readings to broad slots
  or windows on a new tape. These readings obey velocity laws.
* Levels of scripts (endpoint varying by mesh address, also read
  at different pitches) obey travel laws, when visible.
* Fresh bath symmetries lift at every slot; static levels have
  clearance data; physical fees give proxies also in graded readings.

This is an interface, not a theorem.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections Fwd.Delivery
open scoped Ac

variable {I : Type} {U : UFrame I} {g : I → Geo} {κ : ∀ i, Skyview (g i)}

def crumb : ℝ := 0.005

theorem crumb_pos : 0 < crumb := by norm_num [crumb]
theorem crumb_le : crumb ≤ bandwidth := by norm_num [crumb, bandwidth]

abbrev Crumb := _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Box crumb

/-- All locations of a primer: for any prime good in the germ we serve
wet readings. Dry readings have no prime requirement. -/
def openSky (U : UFrame I) (g : I → Geo) (p : Nat.Primes) : Prop :=
  ∀ᶠ i in U.f, (g i).K.good p

structure Recipe (U : UFrame I) (g : I → Geo) (κ : ∀ i, Skyview (g i)) where
  A : I → Alphabet
  B : I → Alphabet
  y (i) : (g i).F.board.Flag (A i)
  D (i) : (g i).S.Flag (B i)
  J : I → ℕ

namespace Recipe

open Analysis.Langlands

variable (r : Recipe U g κ)

structure Good (s : Frame U) : Prop where
  y : s.Grounded g r.y
  d : ∃ R, Moderate s.M (U.cls R) ∧
    ∀ᶠ i in U.f, 0 < R i ∧ (r.D i).InRange (-R i) (R i)
  center : s.Center r.J

abbrev label (i) := (r.A i).prod (r.B i)

abbrev box (X : Crumb) (i : I) : Box := physical (r.J i) (X.relax crumb_le)

abbrev shape (X) (i) := (g i).box .low (r.box X i)

abbrev aperture (X) (W) (i) := κ i W (r.box X i)

abbrev dStage (X) (i) := (g i).stage (r.y i) (r.shape X i)
abbrev wStage (X W) (i) := (r.aperture X W i).stage (r.y i)

abbrev dCut (X) (i) := (r.dStage X i).Cut (r.label i)
abbrev wCut (X W) (i) := (r.wStage X W i).Cut (r.label i)

def dBase (X) (i) := (r.dStage X i).base (r.D i)
def wBase (X W) (i) := (r.wStage X W i).base (r.D i)

/-- Script: endpoint indexed by mesh address. -/
abbrev Script := ∀ i, (g i).Addr → (g i).S.Flag (r.label i)

/-- Dry and wet readings. -/
def dRead (X) (m : r.Script) (i) : Score2 (r.dCut X i) :=
  (r.dStage X i).draw (m i)

def wRead (X W) (j : ℤ) (m : r.Script) (i) : Score2 (r.wCut X W i) :=
  (r.wStage X W i).draw (m i ∘ (r.aperture X W i).addr j)

def Stub (X : Crumb) (m : r.Script) (z ε C : ℝ) : Prop :=
  ∀ᶠ i in U.f, (g i).Stub (r.box X i) ((r.dRead X m i).ge z) ε C

abbrev Gate := ∀ i, (r.B i).Gate (r.B i)

def Fixed (f : r.Gate) : Prop :=
  ∀ᶠ i in U.f, (g i).S.run (f i).port (r.D i) = r.D i

abbrev port (f : r.Gate) (i) :=
  ((Lab.Gate.refl (r.A i)).prod (f i)).port

/-- Stages usable in the choice of bins. -/
structure Warm : Prop where
  dry (X) : ∀ᶠ i in U.f, (r.dStage X i).Sound ∧ (r.dStage X i).rank = 1
  wet (X) (W : Window) : openSky U g W.p →
    ∀ᶠ i in U.f, (r.wStage X W i).Sound ∧ (r.wStage X W i).rank = 1
  dBound (X) : ∀ᶠ i in U.f, (r.dBase X i).Bounded
  wBound (X) (W : Window) : openSky U g W.p → ∀ᶠ i in U.f, (r.wBase X W i).Bounded

end Recipe

/-- Action through an access. -/
structure Swizzle {L : I → Type} {M : Type} [CompleteLattice M] [Ranked M]
    (a : GradeAccess L M) (f : ∀ i, L i → L i) where
  raw : RankHom a.Raw a.Raw
  final : RankHom M M
  one : raw.scale = 1
  scale : final.scale = 1
  gut (x) : raw (a.gut x) = a.gut (fun i => f i (x i))
  write {x y} : a.write x y → a.write (raw x) (final y)

variable {R : Arith} {P : PrimePlaces R}

/-- Final data, after choosing a tape. -/
structure Cake (r : Recipe U g κ) (t : ETape P crumb) where
  factor : ℝ → ℝ
  dry (w) (X) : GradeAccess (r.dCut X) (Cell t w X)
  glaze (w) (X) (W : Window) : (∀ i, r.wCut X W i) → Bay t w X W.p W.a W.b

namespace Cake
variable [R.Full] {r : Recipe U g κ} {t : ETape P crumb} (c : Cake r t)

abbrev wet (w X W) := GradeAccess.total (c.glaze w X W)

/-- Level correspondence (dry). -/
def DLevel (w X) (m : r.Script) (z : ℝ) : Cell t w X → Prop :=
  (c.dry w X).Read (fun i => (r.dRead X m i).ge z)

/-- Corresponding level (wet). -/
def wLevel (w X) (W : Window) (j : ℤ) (m : r.Script) (z : ℝ) :
    Bay t w X W.p W.a W.b :=
  c.glaze w X W (fun i => (r.wRead X W j m i).ge z)

/-- Travel for a script level (dry: when visible). -/
structure Travels (m : r.Script) (z : ℝ) : Prop where
  larger {w} {X Y : Crumb} {x y} : X.mass < w → Y.mass < w → X ≤ Y →
    c.DLevel w X m z x → c.DLevel w Y m z y → x.val ≤ y.val
  rad (p) {u w} {X : Crumb} {x y} : X.mass < u → u ≤ w →
    c.DLevel w X m z x → c.DLevel u X m z y →
    (t.radTG p u w).push x.val ≤ y.val
  largerWet {w} {X Y : Crumb} (W : Window) (j) :
    openSky U g W.p → X.mass < w → Y.mass < w → X ≤ Y →
    (c.wLevel w X W j m z).val ≤ (c.wLevel w Y W j m z).val
  cross {w} {X Y : Crumb} (W : Window) (j) {k} :
    openSky U g W.p → X.mass < w → Y.mass < w → Cross W.p k Y X W.a W.b →
    (c.wLevel w X W j m z).val ≤ (c.wLevel w Y W (j+k) m z).val
  away {q u w} {X : Crumb} (W : Window) (j) :
    openSky U g W.p → X.mass < u → u ≤ w → q ≠ W.p →
    ((P.reduce W.p W.a W.b).map (t.radT q u w)).push (c.wLevel w X W j m z).val ≤
      (c.wLevel u X W j m z).val
  slide {w} {X : Crumb} {p a b a' b'} (h h' j) :
    openSky U g p → X.mass < w → a ≤ a' → b ≤ b' →
    ((P.place p).slide a b a' b' (t.T w).obj).push (c.wLevel w X ⟨p,a,b,h⟩ j m z).val ≤
      (c.wLevel w X ⟨p,a',b',h'⟩ j m z).val
  move {w} {X : Crumb} {p a b a' b'} (h h' j)
      (e : Arith.width a b = Arith.width a' b') :
    openSky U g p → X.mass < w →
    (P.place p).translate e (t.T w).obj (c.wLevel w X ⟨p,a,b,h⟩ j m z).val ≤
      (c.wLevel w X ⟨p,a',b',h'⟩ j m z).val

/-- Backing for a family of static cuts. -/
structure Plinth (d : ∀ i, (g i).S.Cut (r.label i)) (h : ∀ w, (t.T w).Cut) : Prop where
  clear {w} : 0 ≤ w → (t.T w).Clear (h w)
  rank {w} : 0 ≤ w → Tendsto (fun i => rk (d i) * w) U.f (𝓝 (rk (h w)))
  rad (p) {u w} : 0 ≤ u → u ≤ w → (t.radTG p u w).push (h w) ≤ h u
  dry {w} {X : Crumb} : X.mass < w →
    ∃ x, (c.dry w X).Read (fun i => (r.dStage X i).st (d i)) x ∧ x.val ≤ h w
  wet {w} {X : Crumb} (W : Window) : openSky U g W.p → X.mass < w →
    (c.glaze w X W (fun i => (r.wStage X W i).st (d i))).val ≤
      P.sp W.p W.a W.b (t.T w) (h w)

/-- Raw proxy for a script level. -/
def Proxy (w : ℝ) (X : Crumb) (m : r.Script) (z ε fee : ℝ) : Prop :=
  ∃ u v, (c.dry w X).write u v ∧
    rdist ((c.dry w X).gut (fun i => (r.dRead X m i).ge z)) u ≤ ε ∧
    Fwd.Paid (t.T w) v.val fee ∧
    ∀ W : Window, openSky U g W.p →
      rdist (c.wLevel w X W 0 m z).val (P.sp W.p W.a W.b (t.T w) v.val) ≤
        W.len * (ε * X.mass) + fee

structure Valid (b : I → Bins) : Prop where
  tape : t.Valid
  mult : t.mult = 1
  dry {w} {X : Crumb} : X.mass < w → (c.dry w X).Tuned U (r.dBase X) b
  wet {w} {X : Crumb} {W : Window} : X.mass < w → openSky U g W.p →
    (c.wet w X W).Tuned U (r.wBase X W) b
  travels (m z) : c.Travels m z
  plinth (d) : ∃ h, c.Plinth d h
  turnDry {w} {X : Crumb} {f} : X.mass < w → r.Fixed f →
    Nonempty (Swizzle (c.dry w X) (fun i => (r.dStage X i).push (r.port f i)))
  turnWet {w} {X : Crumb} {W : Window} {f} : X.mass < w → openSky U g W.p → r.Fixed f →
    Nonempty (Swizzle (c.wet w X W) (fun i => (r.wStage X W i).push (r.port f i)))
  factor {C} : 0 < C → 0 < c.factor C
  proxy {w} {X : Crumb} {m z ε C} : X.mass < w → 0 < C → r.Stub X m z ε C →
    c.Proxy w X m z ε (c.factor C * tariff w X)

end Cake

def Recipe.Served (r : Recipe U g κ) (b : I → Bins) : Prop :=
  ∃ (A : Base) (_ : A.Valid) (t : ETape A.P crumb), ∃ c : Cake r t, c.Valid b

/-- Bake: for any valid choice of base pressure, fresh bath and octave,
for sufficiently suitable bins, there is a final tape with valid readings. -/
structure Bake (s : Frame U) (g : I → Geo) (κ : ∀ i, Skyview (g i)) : Prop where
  warm {r : Recipe U g κ} : r.Good s → r.Warm
  serve {r : Recipe U g κ} : r.Good s → ∀ᶠ b in Bins.many U, r.Served b

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
