module

public import OAI.NumberTheory.Transcendence.Curves.Algebra
public import OAI.NumberTheory.Transcendence.Curves.PeriodDefs
public import OAI.NumberTheory.Transcendence.Geo.Point.Aff
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Topology.Homotopy.Path


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Conn

open KaehlerDifferential Matrix CategoryTheory AlgebraicGeometry

-- Cache standard instances throughout this namespace, to save on typeclass search.
abbrev qbarCommRing : CommRing qbar := inferInstance
abbrev qbarCommSemiring : CommSemiring qbar := inferInstance
attribute [scoped instance 2000] qbarCommRing qbarCommSemiring

/-! ### Notation and conventions -/

abbrev Sq (n : ℕ) (V : Type) := Matrix (Fin n) (Fin n) V
abbrev GLn (n : ℕ) (A : Type) [CommRing A] := GL (Fin n) A

abbrev Form (n : ℕ) (A : Type) [CommRing A] [Algebra qbar A] :=
  Sq n Ω[A⁄qbar]

abbrev Test (X : SchFT qbar) (A : Type) [CommRing A] [Algebra qbar A] :=
  X.pt (Sp.pt (algebraMap qbar A))

variable {n : ℕ} {X Y : SchFT qbar}
variable {A B : Type} [CommRing A] [CommRing B] [Algebra qbar A] [Algebra qbar B]

def testMap (f : A →ₐ[qbar] B) (x : Test X A) : Test X B :=
  ⟨x.1.map f.toRingHom, by
    rw [Scheme.pt.pt_map, x.property, Sp.pt_map]
    exact congrArg Sp.pt (RingHom.ext f.commutes)⟩

abbrev glMap (f : A →ₐ[qbar] B) : GLn n A →* GLn n B :=
  GeneralLinearGroup.map f.toRingHom

namespace Form

def pull (f : A →ₐ[qbar] B) (w : Form n A) : Form n B :=
  w.map (omegaMap f)

def left (g : GLn n A) (w : Form n A) : Form n A :=
  .of fun i j => ∑ k, g.val i k • w k j

def right (w : Form n A) (g : GLn n A) : Form n A :=
  .of fun i j => ∑ k, g.val k j • w i k

def grad (g : GLn n A) : Form n A :=
  g.val.map (D qbar A)

/-- Form in new coordinates g U, for equation d U = w U. -/
def gauge (g : GLn n A) (w : Form n A) : Form n A :=
  right (grad g + left g w) g⁻¹

end Form

/-! ### Connections by cocycle data -/

/-- A framed affine open. -/
structure Patch (X : SchFT qbar) (n : ℕ) where
  Ring : Type
  [instRing : CommRing Ring]
  [instAlg : Algebra qbar Ring]
  pt : Test X Ring
  openImm : IsOpenImmersion pt.val.hom
  form : Form n Ring

attribute [instance] Patch.instRing Patch.instAlg

structure Atlas (X : SchFT qbar) (n : ℕ) where
  Index : Type
  patch : Index → Patch X n
  cover : ∀ p : X.X, ∃ i, p ∈ Set.range (patch i).pt.val.hom

/-- A-valued point of an atlas patch. -/
structure Tag (L : Atlas X n) (A : Type) [CommRing A] [Algebra qbar A] where
  idx : L.Index
  coords : (L.patch idx).Ring →ₐ[qbar] A

variable {L : Atlas X n}

def Tag.pt (x : Tag L A) : Test X A :=
  testMap x.coords (L.patch x.idx).pt

def Tag.form (x : Tag L A) : Form n A :=
  Form.pull x.coords (L.patch x.idx).form

def Tag.map (f : A →ₐ[qbar] B) (x : Tag L A) : Tag L B :=
  ⟨x.idx, f.comp x.coords⟩

/-- A rank n algebraic connection on X.

Sign: coordinate columns, horizontality d U = form · U. Transition
`change x y` converts coordinates in y to coordinates in x; used only
when x and y present the same point. The transition matrices on patch
intersections are specified by functor of points.
-/
structure Connection (X : SchFT qbar) (n : ℕ) where
  atlas : Atlas X n
  change {A : Type} [CommRing A] [Algebra qbar A] (x y : Tag atlas A) : GLn n A
  cocycle {A : Type} [CommRing A] [Algebra qbar A] (x y z : Tag atlas A) :
    x.pt = y.pt → y.pt = z.pt → change x y * change y z = change x z
  natural {A B : Type} [CommRing A] [CommRing B] [Algebra qbar A] [Algebra qbar B]
      (f : A →ₐ[qbar] B) (x y : Tag atlas A) :
    x.pt = y.pt → change (x.map f) (y.map f) = glMap f (change x y)
  rule {A : Type} [CommRing A] [Algebra qbar A] (x y : Tag atlas A) :
    x.pt = y.pt → x.form = Form.gauge (change x y) y.form

/-- A frame on an affine test contained in an atlas patch. -/
structure Frame (c : Connection X n) (A : Type) [CommRing A] [Algebra qbar A] where
  tag : Tag c.atlas A
  /-- Conversion from the atlas coordinates. -/
  g : GLn n A

variable {c : Connection X n}

def Frame.map (f : A →ₐ[qbar] B) (x : Frame c A) : Frame c B :=
  ⟨x.tag.map f, glMap f x.g⟩

def Frame.pt (x : Frame c A) : Test X A := x.tag.pt

def Frame.form (x : Frame c A) : Form n A := Form.gauge x.g x.tag.form

def wire (x y : Frame c A) : GLn n A :=
  x.g * c.change x.tag y.tag * y.g⁻¹

/-! ### Hypotheses -/

abbrev Expressions (n : ℕ) (A : Type) := Sq n (List (A × A))

def expressed (l : Expressions n A) : Form n A :=
  l.map (omegaExpr qbar)

def contract (d : Derivation qbar A A) (w : Form n A) : Sq n A :=
  w.map d.liftKaehlerDifferential

/-- d w = w ∧ w, on vector fields. Used on smooth affine charts. -/
def Form.Flat (w : Form n A) : Prop :=
  ∀ d e : Derivation qbar A A,
    (contract e w).map d - (contract d w).map e - contract ⁅d, e⁆ w =
      contract d w * contract e w - contract e w * contract d w

def Flat (c : Connection X n) : Prop :=
  ∀ i, Form.Flat (c.atlas.patch i).form

def Strict {V : Type} [Zero V] (M : Sq n V) : Prop :=
  ∀ i j, j ≤ i → M i j = 0

structure Adapter (c : Connection X n) (f : Y ⟶ X) where
  Ring : Type
  [instRing : CommRing Ring]
  [instAlg : Algebra qbar Ring]
  pt : Test Y Ring
  openImm : IsOpenImmersion pt.val.hom
  frame : Frame c Ring
  over : frame.pt = f.pt pt
  strict : Strict frame.form

attribute [instance] Adapter.instRing Adapter.instAlg

/-- Full flag with trivialized graded. -/
def UnipotentOn (c : Connection X n) (f : Y ⟶ X) : Prop :=
  ∃ S : Set (Adapter c f),
    (∀ p : Y.X, ∃ i ∈ S, p ∈ Set.range i.pt.val.hom) ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ (A : Type) [CommRing A] [Algebra qbar A]
      (g : i.Ring →ₐ[qbar] A) (h : j.Ring →ₐ[qbar] A),
        testMap g i.pt = testMap h j.pt →
          Strict ((wire (i.frame.map g) (j.frame.map h)).val - 1)

def Unipotent (c : Connection X n) : Prop := UnipotentOn c (𝟙 X)

/-! ### Transport -/

open Filter Topology

/-- Coefficient of dz after pullback. -/
def evalList (p : ℂ → A →ₐ[qbar] ℂ) (z : ℂ) (l : List (A × A)) : ℂ :=
  (l.map fun e => p z e.1 * deriv (fun u => p u e.2) z).sum

def evalMat (p : ℂ → A →ₐ[qbar] ℂ) (z : ℂ) (l : Expressions n A) : Sq n ℂ :=
  l.map (evalList p z)

/-- Holomorphic family near z. -/
def Disc {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : E → A →ₐ[qbar] ℂ) (z : E) : Prop :=
  ∀ᶠ u in 𝓝 z, ∀ a, AnalyticAt ℂ (fun t => p t a) u

/-- Horizontal fundamental matrices on an open. Test the equation
on holomorphic discs. -/
structure Horizontal (s : Set (Test X ℂ)) (F : Frame c ℂ → GLn n ℂ) : Prop where
  coord (x y) : x.pt ∈ s → x.pt = y.pt → F x = wire x y * F y
  hol (A : Type) [CommRing A] [Algebra qbar A]
      (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (e : Frame c A) (p : E → A →ₐ[qbar] ℂ) (z : E) :
    Disc p z → (e.map (p z)).pt ∈ s →
      ∀ i j, AnalyticAt ℂ (fun t => (F (e.map (p t))).val i j) z
  eqn (A : Type) [CommRing A] [Algebra qbar A]
      (e : Frame c A) (p : ℂ → A →ₐ[qbar] ℂ) (z : ℂ) :
    Disc p z → (e.map (p z)).pt ∈ s →
    ∀ l : Expressions n A, expressed l = e.form →
      HasDerivAt (fun t => (F (e.map (p t))).val)
        (evalMat p z l * (F (e.map (p z))).val) z

/-- Analytic continuation along γ, in given frames at the ends. -/
def Transport (x y : Frame c ℂ) (γ : unitInterval → Test X ℂ) (M : GLn n ℂ) : Prop :=
  Continuous γ ∧ γ 0 = x.pt ∧ γ 1 = y.pt ∧
    ∃ H : unitInterval → Frame c ℂ → GLn n ℂ, H 0 x = 1 ∧ H 1 y = M ∧
      ∀ t, ∃ s F, IsOpen s ∧ γ t ∈ s ∧ Horizontal s F ∧
        ∀ᶠ u in 𝓝 t, ∀ f, f.pt = γ u → H u f = F f

def Frame.complex (x : Frame c qbar) : Frame c ℂ :=
  x.map (Algebra.ofId qbar ℂ)

def HasPeriods (M : GLn n ℂ) : Prop :=
  ∀ i j, M.val i j ∈ periodField

/-- The ordinary transport assertions. -/
structure Ordinary (c : Connection X n) : Prop where
  frames (F : Type) [Field F] [Algebra qbar F] (p : Test X F) :
    ∃ e : Frame c F, e.pt = p
  defined (x y : Frame c ℂ) (γ) :
    Continuous γ → γ 0 = x.pt → γ 1 = y.pt → ∃! M, Transport x y γ M
  compose (x y z : Frame c ℂ) (p : Path x.pt y.pt) (q : Path y.pt z.pt) (M N) :
    Transport x y p M → Transport y z q N → Transport x z (p.trans q) (N * M)
  stationary (x y : Frame c ℂ) :
    x.pt = y.pt → Transport x y (fun _ => x.pt) (wire y x)
  homotopy (x y : Frame c ℂ) (p q : Path x.pt y.pt) (M) :
    p.Homotopic q → Transport x y p M → Transport x y q M
  periods (x y : Frame c qbar) (γ M) :
    Transport x.complex y.complex γ M → HasPeriods M

/-- Higher transport corollary. -/
def HigherClaim : Prop :=
  ∀ (X : SchFT qbar) [Smooth X.π] (n : ℕ) (c : Connection X n), Flat c →
  ∀ (Y : SchFT qbar) (f : Y ⟶ X)
    [Surjective f.hom] [Etale f.hom] [IsFinite f.hom], UnipotentOn c f →
  Ordinary c

/-! ### Tangential endpoints

Use a smooth affine pointed curve (for instance, affine neighbourhood
of the puncture), a nonzero tangent, and a parameter t compatible with
that tangent. We allow any map from t ≠ 0 into X. Thus endpoints are
given by local presentations; quantify over *all* such algebraic data.
Use exactly meromorphic normalizations with algebraic Laurent coefficients,
nilpotent residues over the algebraic numbers.
-/

/-- Tangent vector at b, as derivation. -/
def NonzeroTangent (b : A →ₐ[qbar] qbar) (v : A →ₗ[qbar] qbar) : Prop :=
  v ≠ 0 ∧ ∀ x y, v (x * y) = b x * v y + b y * v x

def Parameter (b : A →ₐ[qbar] qbar) (v : A →ₗ[qbar] qbar) (t : A) : Prop :=
  b t = 0 ∧ v t = 1

structure Mark (X : SchFT qbar) where
  Ring : Type
  [instRing : CommRing Ring]
  [instAlg : Algebra qbar Ring]
  [curve : SmoothCurve qbar Ring]
  b : Ring →ₐ[qbar] qbar
  v : Ring →ₗ[qbar] qbar
  tangent : NonzeroTangent b v
  t : Ring
  param : Parameter b v t
  pt : Test X (Localization.Away t)

attribute [instance] Mark.instRing Mark.instAlg Mark.curve

abbrev Mark.Punct (m : Mark X) := Localization.Away m.t

abbrev away (s : A) : A →ₐ[qbar] Localization.Away s :=
  IsScalarTower.toAlgHom qbar _ _

/-- Analytic parametrization, and punctured version. -/
structure Branch (m : Mark X) where
  map : ℂ → m.Ring →ₐ[qbar] ℂ
  center : map 0 = (Algebra.ofId qbar ℂ).comp m.b
  hol : Disc map 0
  coord : ∀ᶠ z in 𝓝 0, map z m.t = z
  punct : ℂ → m.Punct →ₐ[qbar] ℂ
  extendsMap : ∀ᶠ z in 𝓝[≠] 0, (punct z).comp (away m.t) = map z

/-- An algebraic frame along the punctured branch (defined after
further principal restriction, allowed provided it still contains
the branch near the puncture). -/
structure Lens (c : Connection X n) (m : Mark X) where
  branch : Branch m
  s : m.Punct
  frame : Frame c (Localization.Away s)
  pt : frame.pt = testMap (away s) m.pt
  map : ℂ → (Localization.Away s) →ₐ[qbar] ℂ
  extendsPunct : ∀ᶠ z in 𝓝[≠] 0, (map z).comp (away s) = branch.punct z

variable {m : Mark X}

def Lens.anchor (l : Lens c m) (z : ℂ) : Frame c ℂ :=
  l.frame.map (l.map z)

def AlgLaurent (f : ℂ → ℂ) : Prop :=
  ∃ p : LaurentSeries ℂ, (∀ i, p.coeff i ∈ qbar) ∧
    ∀ᶠ z in 𝓝[≠] 0, HasSum (fun i : ℤ => p.coeff i * z ^ i) (f z)

structure Normalization (l : Lens c m) where
  G : ℂ → GLn n ℂ
  R : Sq n ℂ
  laurent (i j) : AlgLaurent (fun z => (G z).val i j)
  alg (i j) : R i j ∈ qbar
  nilpotent : IsNilpotent R
  eqn : ∀ᶠ z in 𝓝[≠] 0, ∀ e, expressed e = l.frame.form →
    HasDerivAt (fun u => (G u).val)
      (evalMat l.map z e * (G z).val - z⁻¹ • ((G z).val * R)) z

/-- Two normalizations at the same mark differ by a constant
algebraic intertwiner. -/
def Compatible {l l' : Lens c m} (N : Normalization l) (N' : Normalization l') : Prop :=
  ∃ P : GLn n ℂ, (∀ i j, P.val i j ∈ qbar) ∧ N.R * P.val = P.val * N'.R ∧
    ∀ᶠ z in 𝓝[≠] 0, (l.anchor z).pt = (l'.anchor z).pt ∧
      N.G z * P = wire (l.anchor z) (l'.anchor z) * N'.G z

def expGL (a : Sq n ℂ) : GLn n ℂ :=
  (Matrix.isUnit_exp a).unit

inductive Endpoint (c : Connection X n)
  | ordinary : Frame c qbar → Endpoint c
  | tangential (m : Mark X) (l : Lens c m) (N : Normalization l)

def Endpoint.anchor (e : Endpoint c) (t : ℝ) : Frame c ℂ :=
  match e with
  | .ordinary f => f.complex
  | .tangential _ l _ => l.anchor t

/-- Conversion from endpoint coordinates to anchor coordinates. -/
def Endpoint.toRay (e : Endpoint c) (t : ℝ) : GLn n ℂ :=
  match e with
  | .ordinary _ => 1
  | .tangential _ _ N => N.G t * expGL ((Real.log t : ℂ) • N.R)

/-- Transport between endpoints, presented by a path between anchors
at small positive s, t. -/
def Endpoint.normalized (e f : Endpoint c) (s t : ℝ) (M : GLn n ℂ) : GLn n ℂ :=
  (f.toRay t)⁻¹ * M * e.toRay s

structure Tangential (c : Connection X n) : Prop where
  branch (m : Mark X) : Nonempty (Branch m)
  branchDeriv (m : Mark X) (b : Branch m) (a : m.Ring) :
    HasDerivAt (fun z => b.map z a) (m.v a : ℂ) (0 : ℂ)
  uniqueBranch (m : Mark X) (b b' : Branch m) :
    ∀ᶠ z in 𝓝 0, b.map z = b'.map z
  lens (m : Mark X) (b : Branch m) :
    ∃ l : Lens c m, l.branch = b
  normalization (m : Mark X) (l : Lens c m) :
    Nonempty (Normalization l)
  compatible (m : Mark X) (l l' : Lens c m) (N : Normalization l) (N' : Normalization l') :
    Compatible N N'
  ray (e : Endpoint c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Set.Ioo 0 ε, ∀ t ∈ Set.Ioo 0 ε,
      Transport (e.anchor s) (e.anchor t)
        (fun u => (e.anchor ((1 - u.val) * s + u.val * t)).pt)
        (e.toRay t * (e.toRay s)⁻¹)
  periods (e f : Endpoint c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Set.Ioo 0 ε, ∀ t ∈ Set.Ioo 0 ε,
      ∀ γ M, Transport (e.anchor s) (f.anchor t) γ M →
        HasPeriods (e.normalized f s t M)

/-- Last assertion of the loop-field proposition, plus a converse inclusion:
indeed even ordinary transports of unipotent connections include
all the generating periods in our definition of the period field. -/
structure CurveClaim : Prop where
  parameter (A : Type) [CommRing A] [Algebra qbar A] (b : A →ₐ[qbar] qbar)
      (v : A →ₗ[qbar] qbar) :
    NonzeroTangent b v → ∃ t, Parameter b v t
  transports (A : Type) [CommRing A] [Algebra qbar A] [SmoothCurve qbar A] (n : ℕ)
      (c : Connection (SFT.aff qbar A) n) :
    Unipotent c → Ordinary c ∧ Tangential c
  generates (z : ℂ) : z ∈ Curves.periods →
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra qbar A) (_ : SmoothCurve qbar A) (n : ℕ)
      (c : Connection (SFT.aff qbar A) n),
      Unipotent c ∧ ∃ (x y : Frame c qbar), ∃ γ M i j,
        Transport x.complex y.complex γ M ∧ M.val i j = z

end OAI.NumberTheory.Transcendence.Curves.Conn
