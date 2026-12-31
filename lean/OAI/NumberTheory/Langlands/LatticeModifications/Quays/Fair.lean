module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FlatArc
public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Play
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.WallTune
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.EvalReg

/-!
# Sweeps and flat tests on ordinary sampling arcs

To define potential hypotheses using actual arcs.
-/

@[expose] public section
noncomputable section

open OAI.AlgebraicGeometry.Langlands

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays

open Wall

variable {R : Roster} {H : Shape R} {F : FieldOver R.toGround} {C : Scene H F}

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

variable (C A) in
/-- Frames for the lattice arc on one affinoid domain. -/
structure Aisle where
  area : Set (Berk A)
  B : AffinoidAlg F.K
  [ne : Nontrivial B]
  map : A →ₐ[F.K] B
  dom : Affinoid.IsDom area map
  frame : C.Tune (F.perf B)

attribute [instance] Aisle.ne

/-- Matches given classical values in Strings. -/
def Aisle.Fits (x : Aisle C A) (z : (A →ₐ[F.K] F.K) → C.Strings) : Prop :=
  ∀ y : x.B →ₐ[F.K] F.K, ∀ i, z (y.comp x.map) i = ((x.frame.map (F.eval y)) i).string

/-- Change of frames on overlaps (test on all refinements). -/
def Aisle.Same (x y : Aisle C A) : Prop :=
  ∀ {Q : Osc F} (f : Osc.Hom (F.perf x.B) Q) (g : Osc.Hom (F.perf y.B) Q),
    f.comp (F.mapPerf x.map) = g.comp (F.mapPerf y.map) →
      ∀ i, ∃! a, ((x.frame.map f) i).act a = ((y.frame.map g) i)

/-- The family lifts to analytic frames on a finite affinoid cover,
with the framed strings agreeing on overlaps. -/
def Yard (z : (A →ₐ[F.K] F.K) → C.Strings) : Prop :=
  ∃ s : Finset (Aisle C A), (∀ p, ∃ x ∈ s, p ∈ x.area) ∧
    (∀ x ∈ s, x.Fits z) ∧ ∀ x ∈ s, ∀ y ∈ s, x.Same y

end OAI.NumberTheory.Langlands.LatticeModifications.Quays

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays
open _root_.CategoryTheory AG Wall Shape _root_.OAI.NumberTheory.Langlands.Witt Gauge

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Wall.Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}
  {V E : R.Alg}

/-- Reading marked reduction at a valued point.

`φ` evaluates analytic coefficients in `V`, ordinarily a valuation ring;
`k` its restriction to constant coefficients; `ρ` reduces modulo its maximal ideal.
`p` is the promised reduction. Require `y`, a model point over `V`,
using the given analytic frame,
with reduction `p`. Check atlas coordinates, marked rational gauge,
and the point on model. For the rational gauge, require each entry matches any Laurent approximant of
the closing frame through depth 1; reduction kills that ideal.

Usually need additionally that `p` has prescribed label in event
(which then pins down layer), σ empty.
-/
structure Ink (ct : Y.Activation r C) (x : C.Tune Q)
    (φ : Q.ball →+* V) (k : F.ring ⟶ V) (ρ : V ⟶ E)
    (p : RootPt Y.special E) (d : S.atlas ⊤ V) (y : Y.space V) : Prop where
  full : S.full d = Matrices.map (WittVector.map φ) x.data
  layer : O.base.app (Y.map.app y) = (S.forget le_top).app d
  time : core.proj R.p _ (Y.t.app y) = k ct.t
  red_point : Y.space.map ρ y = Y.spIncl.app p.pt
  red_atlas : (S.atlas ⊤).map ρ d = p.badge.data
  approx (i e j l) : ∃ b : Laurent R.p Q.ball,
    matrix (x.close i) e j l - Frame.of b ∈ Frame.ideal R.p _ 1
  red_close (i e j l) (b : Laurent R.p Q.ball)
      (h : matrix (x.close i) e j l - Frame.of b ∈ Frame.ideal R.p _ 1) :
    matrix (p.badge.g i) e j l =
      Laurent.map (ρ.hom.toRingHom.comp φ) b

def Reach (p q : RootPt Y.special E) : Prop :=
  ∃ a h, p.act a h = q

/-- Reduction equals the prescribed mark up to actor (check badge and model; with event, this includes label). -/
def Drawn (ct : Y.Activation r C) (x : C.Tune Q)
    (φ : Q.ball →+* V) (k : F.ring ⟶ V) (ρ : V ⟶ E)
    (p : RootPt Y.special E) : Prop :=
  ∃ a h d y, Ink ct x φ k ρ (p.act a h) d y

end OAI.NumberTheory.Langlands.LatticeModifications.Quays

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays
open _root_.CategoryTheory AG Wall Shape _root_.OAI.NumberTheory.Langlands.Witt Gauge

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Wall.Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}
  {V E : R.Alg}

/-- Valued extension representing evaluation at a given spectral point
on the perfected base. -/
structure Sea (Q : Osc F) (x : Berk Q.B) where
  V : R.Alg
  E : R.Alg
  [dom : IsDomain V]
  val (a b : V) : a ∣ b ∨ b ∣ a
  fld : IsField E
  perfect : PerfectRing V R.p
  residue_perfect : PerfectRing E R.p
  ρ : V ⟶ E
  surj : Function.Surjective ρ
  k : F.ring ⟶ V
  φ : Q.ball →+* V
  const (a) : φ (Q.incl.ball a) = k a
  cmp (a b : Q.ball) : φ a ∣ φ b ↔ x b ≤ x a

abbrev Sea.Frac {x} (s : Sea Q x) := FractionRing s.V
def Sea.ι {x} (s : Sea Q x) := algebraMap s.V s.Frac

structure Sea.Pour {x} (s : Sea Q x) where
  val : Q.B →+* s.Frac
  integral (a : Q.ball) : val a = s.ι (s.φ a)

/-- Every spectral point has prescribed constant mark in reduction. -/
def Stationary (ct : Y.Activation r C) (p : RootPt Y.special R.home)
    (u : C.Tune Q) : Prop :=
  ∀ x : Berk Q.B, ∃ s : Sea Q x, Nonempty s.Pour ∧
    Drawn ct u s.φ s.k s.ρ (p.map (CommAlgCat.ofHom (Algebra.ofId R.k s.E)))

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

variable {L : CFF.FunctionField R.k} {T U : Finset L.Places}

/-- Reduction factors via regular functions of the main open. -/
def Mainland {x} {s : Sea (F.perf A) x} (Γ : CFF.Frame F.K U A) (e : s.Pour)
    (v : L.Reg T ⟶ s.V) : Prop :=
  ∃ h : T ⊆ U, ∀ a, e.val (F.evalReg L Γ h a) = s.ι (v a)

/-- The value in the constant curve factors through a satellite. -/
def Island {x} {s : Sea (F.perf A) x} (Γ : CFF.Frame F.K U A) (e : s.Pour)
    {w} (v : L.Loc w ⟶ s.V) : Prop :=
  ∃ g : L.Gen →+* s.Frac,
    (∀ a, g (L.regGen U a) = e.val (F.evalReg L Γ (Finset.Subset.refl U) a)) ∧
    (∀ d, g (L.locGen w d) = s.ι (v d))

/-- Track the prescribed marked curve on one affinoid.

Require at every spectral point of the perfected affinoid: via some
valuation extension representing it, the marked reduction agrees
with that from the given curve, at the reduction of the Γ value. -/
def Beacon (ct : Y.Activation r C) (b : BG Y.special L T) (Γ : CFF.Frame F.K U A)
    (u : C.Tune (F.perf A)) : Prop :=
  ∀ x : Berk (F.perf A).B, ∃ s : Sea (F.perf A) x, ∃ e : s.Pour,
    (∃ v, Mainland Γ e (T := T) v ∧
       Drawn ct u s.φ s.k s.ρ (b.main.map (v ≫ s.ρ))) ∨
    (∃ w ∈ T, ∃ v, Island Γ e (w := w) v ∧
       Drawn ct u s.φ s.k s.ρ ((b.sat w).map (v ≫ s.ρ)))

end OAI.NumberTheory.Langlands.LatticeModifications.Quays

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays
open AG Space Wall Berk MulOpposite

variable {R : Roster} {S : Shape R} {O : Layer S}
  {Y : Wall.Deck O Empty} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F}

variable (ct : Y.Activation r C)

section
variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

/-- Arc following a prescribed special marked curve on reduction. -/
def Underway {L : CFF.FunctionField R.k} {T U : Finset L.Places} (b : BG Y.special L T)
    (Γ : CFF.Frame F.K U A) (z : (A →ₐ[F.K] F.K) → C.Strings) : Prop :=
  T ⊆ U ∧ U.Nonempty ∧ Yard z ∧
    ∀ x : Aisle C A, x.Fits z → Beacon ct b (Γ.pull x.map) x.frame

end

end OAI.NumberTheory.Langlands.LatticeModifications.Quays
