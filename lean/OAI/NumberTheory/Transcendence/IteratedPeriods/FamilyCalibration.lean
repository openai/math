module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFamily
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSDefs
public import Mathlib.Analysis.Matrix.Normed
public import OAI.NumberTheory.Transcendence.Geo.Log.LogHol

/-!
# Fiber comparisons, connections and analytic patches

These properties record the comparison of geometric fibers with chosen
Betti and de Rham frames. They identify the Gauss–Manin connection in a
global frame and describe local analytic transport on patches.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open AlgebraicGeometry CategoryTheory Groups Module Matrix

local notation "Πp" => Path.Homotopic.Quotient

/-! ## CohomologyFiber comparison -/

open CohomologyFiber in
structure CohomologyFiberFiltrations : Prop where
  cut {S : Scheme.{0}} (X : Cell (SFT S)) (s : S.pt ℂ) (d w : ℤ) (h : SmoothProjectiveCell X) :
    W X s d w = (Cell.pullB s ℂ d (X.through (d-w-1)).proj).range
  hol {R : Type} [CommRing R] (X : Cell (SchFT R)) (s : R →+* ℂ) (d p : ℤ)
    (h : SmoothProjectiveCell X)
    (x : X.HB (Sp.pt s) ℂ d) {y} (z : Cell.Zig x y) :
    x ∈ F X (Sp.pt s) d p ↔
      ∃ u, (X.cohNat (Geo.Holinc s p)).H d u = (X.cohNat (Geo.toHol s)).H d y
  hol_inj {R : Type} [CommRing R] (X : Cell (SchFT R)) (s : R →+* ℂ) (d p : ℤ)
    (h : SmoothProjectiveCell X) :
    Function.Injective ((X.cohNat (Geo.Holinc s p)).H d)

/-! ## Calibrating families -/

section FamilyProperties

variable {ι : Type} {B : RationalPrincipalOpen ι} {n m : Type}

namespace CohomologyFamily

variable (X : CohomologyFamily B) {x : B.domain} {k : Type} [Field k] {s : k →+* ℂ}
  {φ : B.R →+* k} {Y : Cell (SchFT k)}

lemma pt_eq (h : s.comp φ = B.evaluate x) :
    (Sp.map φ).pt (Sp.pt s) = B.toPoint x := by
  change _ = Sp.pt _
  rw [Sp.map_pt, Sp.toRingHom_pt, h]

structure HasFiberFrames (f : Y.Along X.cell (Sp.map φ)) (h : s.comp φ = B.evaluate x)
    (e : X.Frame n) (b : X.Mark n x) (r : Y.Frames s X.d n) : Prop where
  d (i) : r.d i = Y.fromN X.d (f.pullN X.d (e i))
  b (i) : r.b i = f.pullB ℚ X.d (pt_eq h) (b i)

/-- As `realization`, omitting the period slot. -/
def trivialComparison [DecidableEq n] [Fintype n] (b : X.Mark n x) : RSys ⊤ HT n where
  P := 1
  T := X.hodgeAction b

end CohomologyFamily

open CohomologyFamily

structure FiberComparison (X : CohomologyFamily B) (n : Type) [DecidableEq n] [Fintype n] : Prop where
  vec_bij {x} (b : X.Mark n x) : Function.Bijective (X.vec b)
  displays (e : X.Frame n) {x} (b : X.Mark n x) (P) :
    X.Displays e b P ↔ P = X.comparison e b
  exists_reads {k : Type} [Field k] {s : k →+* ℂ} {x}
    {φ : B.R →+* k} {Y : Cell (SchFT k)}
    (f : Y.Along X.cell (Sp.map φ)) (hf : f.IsCart) (h : s.comp φ = B.evaluate x)
    (e : X.Frame n) (b : X.Mark n x) :
    ∃ r, X.HasFiberFrames f h e b r
  arch {k : Type} [Field k] {s : k →+* ℂ} {x}
    {φ : B.R →+* k} {Y : Cell (SchFT k)}
    {f : Y.Along X.cell (Sp.map φ)} (hf : f.IsCart) {h : s.comp φ = B.evaluate x}
    {e : X.Frame n} {b : X.Mark n x} {r} (hr : X.HasFiberFrames f h e b r) :
    r.arch ⊤ = X.realization e b
  flags {k : Type} [Field k] {s : k →+* ℂ} {x}
    {φ : B.R →+* k} {Y : Cell (SchFT k)}
    {f : Y.Along X.cell (Sp.map φ)} (hf : f.IsCart) (h : s.comp φ = B.evaluate x)
    (b : X.Mark n x) (r : Y.Frames s X.d n)
    (hb : ∀ i, r.b i = f.pullB ℚ X.d (pt_eq h) (b i)) :
    r.W = X.W b ∧ r.F = X.F b
  opposed {x} (b : X.Mark n x) :
    IsOpposed (X.W b) (X.F b) (fun p => conjSub (X.F b p))
  rational {x} (b : X.Mark n x) (w) : DefinedOver ℚ (SetLike.coe (X.W b w))
  isMHS (e : X.Frame n) {x} (b : X.Mark n x) : (X.realization e b).IsMHS id
  trivialComparison_isMHS {x} (b : X.Mark n x) : (X.trivialComparison b).IsMHS id
  realization_W (e : X.Frame n) {x} (b : X.Mark n x) : (X.realization e b).W id = X.W b
  realization_F (e : X.Frame n) {x} (b : X.Mark n x) : (X.realization e b).F id = X.F b
  trivialComparison_W {x} (b : X.Mark n x) : (X.trivialComparison b).W id = X.W b
  trivialComparison_F {x} (b : X.Mark n x) : (X.trivialComparison b).F id = X.F b
  W_transportFrame {x y : B.domain} (p : Πp x y) (b : X.Mark n x) : X.W (X.transportFrame p b) = X.W b
  integral_transportFrame {x y : B.domain} (p : Πp x y) {b : X.Mark n x} :
    X.Integral b → X.Integral (X.transportFrame p b)
  exists_integral (e : X.Frame n) (x) : ∃ b : X.Mark n x, X.Integral b

/-- Sections forming a frame wherever a given function is invertible,
universally. -/
def IsFrameOn (X : CohomologyFamily B) (a : B.R) (e : n → X.HN) : Prop :=
  ∀ {R : Type} [CommRing R] {σ : B.R →+* R}
    {Y : Cell (SchFT R)} (f : Y.Along X.cell (Sp.map σ)) (_ : f.IsCart)
    (_ : IsUnit (σ a)),
    ∃ b : Basis n R (Y.HN X.d), ∀ i, b i = f.pullN X.d (e i)

structure CalibratedFamily (X : CohomologyFamily B) : Prop where
  well (n : Type) [DecidableEq n] [Fintype n] : FiberComparison X n
  rank (x : B.domain) : ∃ (n : ℕ) (b : X.Mark (Fin n) x), X.Integral b
  shrink {n : Type} [Fintype n] {x} (b : X.Mark n x) (S : Finset B.domain) :
    ∃ D : MvPolynomial ι ℚ, (∀ y ∈ S, MvPolynomial.aeval y.val D ≠ 0) ∧ D ≠ 0 ∧
      ∃ e : n → X.HN, IsFrameOn X (algebraMap _ _ D) e
  frame {n : Type} [Fintype n] (e : X.Frame n) : IsFrameOn X 1 e

def FamilyCalibration : Prop :=
  ∀ {ι : Type} [Fintype ι] {B : RationalPrincipalOpen ι} (X : CohomologyFamily B), CalibratedFamily X

def CohomologyFamily.mhs [Fintype ι] (X : CohomologyFamily B) (h : FamilyCalibration) [DecidableEq n] [Fintype n]
    {x} (b : X.Mark n x) : MHS n where
  W := X.W b
  F := X.F b
  opposed := ((h X).well n).opposed b
  defined_W := ((h X).well n).rational b

/-! ## Frames, projectors, connection -/

open scoped Matrix.Norms.Elementwise
open MumfordTate.H.VHS

variable [Fintype ι] [DecidableEq n] [Fintype n]

section
variable (X : CohomologyFamily B) (e : X.Frame n)

/-- Matrix of the connection in a global frame (convention d+A). -/
def IsConnection (A : ι → Matrix n n B.R) : Prop :=
  ∀ {U : Set (ι → ℂ)} (p : X.Patch n U) (x : U) (v : ι → ℂ),
    fderiv ℂ (fun y => ((p.comparisonFamily e).comparison y).val) x.val v =
      - ((∑ i, v i • (A i).map (B.evaluate (p.inc x))) * (X.comparison e (p.b x)).val)

open Classical in
def CohomologyFamily.connection : ι → Matrix n n B.R :=
  if h : ∃ A, IsConnection X e A then h.choose else 0

structure FrameProperties : Prop where
  analytic {U : Set (ι → ℂ)} (p : X.Patch n U) :
    AnalyticOnNhd ℂ (fun y => ((p.comparisonFamily e).comparison y).val) U
  isConn : IsConnection X e (X.connection e)
  projF (p : ℤ) :
    ∃ D : Matrix n n B.R, IsIdempotentElem D ∧ ∀ (x : B.domain) (b : X.Mark n x),
      (X.realization e b).dRSub (X.F b p) = (D.map (B.evaluate x)).mulVecLin.range
  projW (w : ℤ) :
    ∃ D : Matrix n n B.R, IsIdempotentElem D ∧ ∀ (x : B.domain) (b : X.Mark n x),
      (X.realization e b).dRSub (X.W b w) = (D.map (B.evaluate x)).mulVecLin.range

end


section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set E} {X : CohomologyFamily B} {u : C(U,B.domain)}

structure PullProperties (s : X.Sheet n u) (f : E → ι → ℂ) : Prop where
  horizontal (g : E → Fil (n → ℂ)) (hg : ∀ x : U, g x.val = X.F (s.b x))
    (x : U) : Horizontal g x.val
  continuous_hod (t : HT) :
    Continuous (fun x => X.hodgeAction (s.b x) t)
  ode (e : X.Frame n) (c : E → Matrix n n ℂ)
    (hc : ∀ x : U, c x.val = (X.comparison e (s.b x)).val) :
    AnalyticOnNhd ℂ c U ∧ ∀ (x : U) (v : E),
      fderiv ℂ c x.val v =
        - ((∑ i, fderiv ℂ f x.val v i • (X.connection e i).map (B.evaluate (u x))) * c x.val)

end

structure Varies (X : CohomologyFamily B) (n : Type) [DecidableEq n] [Fintype n] : Prop where
  frame (e : X.Frame n) : FrameProperties X e
  pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (ho : IsOpen U) {u : C(U,B.domain)}
    (s : X.Sheet n u) (f : E → ι → ℂ)
    (hf : ∀ x : U, f x.val = (u x).val) (ha : AnalyticOnNhd ℂ f U) :
    PullProperties s f
  rank {x y} (b : X.Mark n x) (b' : X.Mark n y) (p w : ℤ) :
    finrank ℂ ↥(X.F b p ⊓ X.W b w) = finrank ℂ ↥(X.F b' p ⊓ X.W b' w)

def FamilyVariation : Prop :=
  ∀ {ι : Type} [Fintype ι] {B : RationalPrincipalOpen ι} (X : CohomologyFamily B)
    (n : Type) [DecidableEq n] [Fintype n], Varies X n

end FamilyProperties

/-! ## Analytic patches -/

section PatchProperties

variable {ι n : Type} {B : RationalPrincipalOpen ι} {U : Set (ι → ℂ)}

abbrev CohomologyFamily.Patch.Integral {X : CohomologyFamily B} (p : X.Patch n U) :=
  ∀ x, X.Integral (p.b x)

def CohomologyFamily.HasCoordinateWeights [Fintype n] (X : CohomologyFamily B) {x} (b : X.Mark n x)
    (wt : n → ℤ) : Prop :=
  ∀ k v, v ∈ X.W b k ↔ ∀ i, k < wt i → v i = 0

variable [Fintype ι]

structure Patches (X : CohomologyFamily B) (n : Type) [DecidableEq n] [Fintype n] : Prop where
  good {U : Set (ι → ℂ)} (p : X.Patch n U) (e : X.Frame n) : (p.comparisonFamily e).IsAnalytic
  bevel {U : Set (ι → ℂ)} (p : X.Patch n U) (e : X.Frame n) :
    ∃ N, ∀ x ∈ U, HasHodgeBounds ((p.comparisonFamily e).fiber x) N
  adapted {x} (b : X.Mark n x) : ∃ (b : X.Mark n x) (wt : n → ℤ),
    X.Integral b ∧ X.HasCoordinateWeights b wt
  patch (e : X.Frame n) (x y : B.domain) :
    ∃ (U : Set (ι → ℂ)) (p : X.Patch n U), x.val ∈ U ∧ y.val ∈ U ∧ IsConnected U ∧
      p.Integral ∧ ∃ wt, (p.comparisonFamily e).HasCoordinateWeights wt

def AnalyticPatches : Prop :=
  ∀ {ι : Type} [Fintype ι] {B : RationalPrincipalOpen ι} (X : CohomologyFamily B)
    (n : Type) [DecidableEq n] [Fintype n], Patches X n

end PatchProperties

end OAI.NumberTheory.Transcendence.IteratedPeriods
