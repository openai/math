module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.AdmissionTicket

/-!
# Trait bridge: convention and checkpoint
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

/-- Arbitrary parameter space, parameter and tag tuple for frame changes. -/
structure Backdrop (S : Shape R) where
  base : Space R.k
  param : base ⟶ R.line
  tag : base ⟶ S.inputs
  allowed {A} (b : base A) : Allowed (param.app b) (tag.app b)

namespace Backdrop
variable (D : Backdrop S) (O)

abbrev locus := pb O.t D.param

def input : D.locus O ⟶ S.inputs := pb.snd .. ≫ D.tag

lemma permit {A} (x : D.locus O A) :
    Allowed (O.t.app x.val.1) ((D.input O).app x) :=
  x.property.symm ▸ D.allowed _

def reframe : Reframe O.level (D.input O) where
  act _ x h := ⟨(O.lift _ _ x.val.1 h (D.permit O x), x.val.2),
    (O.t_lift ..).trans x.property⟩
  app_act _ _ _ := rfl
  map_act _ _ _ _ := Subtype.ext (Prod.ext
    ((O.map_lift ..).trans (O.lift_congr (D.tag.naturality ..).symm rfl rfl)) rfl)
  act_one _ := Subtype.ext (Prod.ext (O.lift_one ..) rfl)
  act_mul _ _ _ _ _ := Subtype.ext (Prod.ext (O.lift_mul ..) rfl)

end Backdrop

/-- Equivariant model data over a backdrop. -/
abbrev Relative (O : Layer S) (D : Backdrop S) := Stage (D.reframe O)

namespace Relative
variable {D : Backdrop S} (Y : Relative O D)

/-- Structure map into the layer. -/
def over : Y.space ⟶ O.space := Y.map ≫ pb.fst ..

def base : Y.space ⟶ D.base := Y.map ≫ pb.snd ..

def t : Y.space ⟶ R.line := Y.base ≫ D.param

lemma fix_here {A} (a : S.Actor O.level A) (y : Y.space A) h :
    Y.base.app (Y.act.act a y h) = Y.base.app y :=
  (congrArg (pb.snd ..).app (Y.equivariant.act a y h) : _)

def param : Parameter Y.gd where
  val y := core.proj R.p _ (Y.t.app y)
  map φ x := by
    rw [Y.t.naturality]
    exact congrArg (fun h => h.hom (Y.t.app x)) (core.map_proj R.p φ).symm
  inv := by
    rintro A _ _ a ⟨rfl,rfl⟩
    exact congrArg (fun b => core.proj R.p _ (D.param.app b)) (Y.fix_here _ _ _).symm

/-- Hypotheses on a relative model. -/
structure Projective : Prop where
  perfect : IsPerfect R.p Y.space
  fpqc : FpqcSheaf Y.space
  ample : ∃ L, RelAmple Y.map L
  closed : UniversallyClosed Y.map
  iso : IsoAbove Y.map (ptMap (pb.fst ..) ⁻¹' O.generic)
  dense : Dense (ptMap Y.over ⁻¹' O.generic)
  special : Charted (pb Y.over O.spIncl)

end Relative

/-- Polynomial approximation with margin, for a backdrop in general. -/
def Matches (D : Backdrop S) (T : Trait S) (N : Precision S)
    (e : D.base ⟶ S.inputs) : Prop :=
  ∀ {A} (b : D.base A), D.tag.app b = T.adjust N (D.param.app b) (e.app b)

variable {D : Backdrop S}

/-- Comparison of a relative model to a polynomial model.
Both pullback squares are on total spaces, second identifying
the special fiber and compatible with its action. -/
structure Comparison (Y : Relative O D) (M : Model O T) where
  map : Y.space ⟶ M.space
  pb : IsPullback map Y.map M.map (pb.fst O.t D.param)
  special : M.special.space ⟶ Y.space
  incl : special ≫ map = M.spIncl
  fiber : IsPullback special M.special.map Y.over O.spIncl
  action : M.special.act.Equivariant Y.act special

namespace Comparison
variable {Y : Relative O D} {M : Model O T} (c : Comparison Y M)

lemma t {A} (y : Y.space A) :
    M.flexBase.app (c.map.app y) = Y.t.app y :=
  (congrArg (fun f => O.t.app (Space.Hom.app f y)) c.pb.w).trans (Y.map.app y).property

lemma tag {e} (h : Matches D T N e) {A} (y : Y.space A) :
    Y.input.app y = T.adjust N (M.flexBase.app (c.map.app y)) (e.app (Y.base.app y)) := by
  rw [c.t]
  exact (Y.equivariant.inputs y).symm.trans (h _)

lemma away : Y.param.Away M.farm.param c.map := by
  intro _ y hy
  change IsUnit (core.proj R.p _ (M.flexBase.app (c.map.app y)))
  rw [c.t]
  exact hy

/-- Conclusions on maps and vertical lines.
For real coefficients take linear extension in these assertions. -/
structure Good (N : Precision S) : Prop where
  /-- The motion on the model for this spelling is the original action. -/
  motion (u : M.FlexLift N) {e} (h : Matches D T N e)
      {A} (y : Y.space A) (a : S.Actor O.level A) (ha : a.Fits (Y.input.app y)) :
    c.map.app (Y.act.act a y ha) =
      u.lift (c.map.app y) (e.app (Y.base.app y)) a ((c.tag h y) ▸ ha)
  /-- Maps of models descend, e.g. the datum of being
  over a particular incidence modification. -/
  desc {P : Layer S} (f : O.Map P) (_ : f.e = 1) {U} (Z : Model P U)
      (_ : Z.Valid) (g : Y.space ⟶ Z.space)
      (_ : g ≫ Z.map = Y.over ≫ f.map) :
    ∃ z, c.map ≫ z = g ∧ z ≫ Z.map = M.map ≫ f.map
  /-- Vertical divisors, nonequivariant, do not change. -/
  vertical :
    Function.Bijective (VDiv.barePull (u := M.farm.param.bare) c.away)
  /-- In case of normality, linearization also works on the relative side,
  and the special restrictions match also as linearized bundles. -/
  equivariant : NormalP Y.space →
    Function.Bijective (VDiv.bare (t := Y.param)) ∧
    ∀ d e, VDiv.barePull c.away d = VDiv.bare e →
      EPic.pull M.farm.gdSp (VDiv.cls d) =
        EPic.pull c.action.map (VDiv.cls e)

end Comparison

/-- Ring form of a relative trait point. The coordinates simply
use the core convention as in `Ground.line`, `Shape.inputs`. -/
structure TraitPoint (S : Shape R) where
  B : R.Alg
  t : R.Coord B
  q : S.inputs B
  allowed : Allowed t q

namespace TraitPoint
variable (b : TraitPoint S)

def backdrop : Backdrop S where
  base := Spec b.B
  param := ofPoint b.t
  tag := ofPoint b.q
  allowed f := Allowed.map b.allowed f

/-- Ordinary ring element of the point. -/
def π : b.B := core.proj R.p _ b.t

/-- Perfect, domain; π a nonzero nonunit; inverting it gives a field;
every element approximable to any power of π by perfection of polynomials.

The density condition is encoded as:
for every x and n, we can approximate x mod π^n
by some y whose p^m-th power is polynomial in π (for some m).
-/
structure Admissible : Prop where
  perfect : PerfectRing b.B R.p
  domain : IsDomain b.B
  nonzero : b.π ≠ 0
  nonunit : ¬ IsUnit b.π
  division (x : b.B) : x ≠ 0 → ∃ n : ℕ, x ∣ b.π ^ n
  density (x : b.B) (n : ℕ) :
    ∃ (y : b.B) (m : ℕ) (P : Polynomial R.k),
      b.π ^ n ∣ x - y ∧ y ^ (R.p ^ m) = Polynomial.aeval b.π P

end TraitPoint

/-- At sufficiently fine polynomial precision the relative model
is literally from the polynomial setting. -/
def Algebraizes (Y : Relative O D) : Prop :=
  ∃ d, ∀ T N, Crewed.Deep N d →
    (∃ e, Matches D T N e) →
    ∃ (M : Model O T) (c : Comparison Y M),
      M.Cylinder ∧ M.Loose N ∧ c.Good N ∧
      (NormalP Y.space → NormalP M.space)

def Algebraization : Prop :=
  ∀ {R : Roster} {S : Shape R} (b : TraitPoint S), b.Admissible →
    ∀ {O : Layer S}, O.Valid →
    ∀ Y : Relative O b.backdrop, Y.Projective → Algebraizes Y

/-- Tag data over an equal-characteristic DVR with residue k.
We take elementary properties in place of any bundled DVR condition. -/
structure Disk (S : Shape R) where
  A : R.Alg
  domain : IsDomain A
  π : A
  nonzero : π ≠ 0
  nonunit : ¬ IsUnit π
  division (x : A) : x ≠ 0 → ∃ n : ℕ, x ∣ π ^ n
  residue (x : A) : ∃ r : R.k, π ∣ x - algebraMap _ _ r
  q : S.Panel → A
  small (i) : π ∣ q i

/-- Trait point on the perfection of the disk ring. -/
structure Disk.Realizes (d : Disk S) (b : TraitPoint S)
    (f : d.A →ₐ[R.k] b.B) : Prop where
  injective : Function.Injective f
  perfect : PerfectRing b.B R.p
  root (y : b.B) : ∃ (x : d.A) (m : ℕ), y ^ (R.p ^ m) = f x
  param : b.π = f d.π
  tag (i) : core.proj R.p _ (b.q i) = f (d.q i)

/-- Disk instance of the admissible-point setting, with polynomial
spelling available at every finite precision and optionally
prescribed exact entries. -/
def DiskReady : Prop :=
  ∀ {R : Roster} {S : Shape R} (d : Disk S),
    (∃ b f, d.Realizes b f) ∧
    ∀ b f, d.Realizes b f →
      b.Admissible ∧
      ∀ (N : Precision S) (T : Trait S), (∀ i, N i = none → d.q i = T.eval d.π i) →
        ∃ U : Trait S, (∀ i, N i = none → U.q i = T.q i) ∧
          ∃ e, Matches b.backdrop U N e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
