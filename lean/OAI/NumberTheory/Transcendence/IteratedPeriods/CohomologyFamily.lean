module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.RationalPrincipalOpen
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonFamily
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.Cell.RelativePeriods
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometryProof
import OAI.NumberTheory.Transcendence.Lefschetz.CellProofs
import Mathlib.Analysis.Convex.Contractible

/-!
# Cohomology families and local period comparisons

A smooth projective cell over a rational principal open gives Betti fibers
and relative de Rham cohomology. Transport gives a rational Betti frame on a
simply connected open set. Together with a de Rham frame it defines a family
of comparison matrices with Deligne torus actions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open AlgebraicGeometry CategoryTheory Groups Module Matrix

/-! ## CohomologyFiber -/

structure SmoothProjectiveCell {S : Scheme.{0}} (X : Cell (SFT S)) : Prop where
  smooth (j) : Smooth (X.X j).π
  projective (j) : IsProjective (X.X j).π

variable {n m : Type}

namespace CohomologyFiber

variable {S : Scheme.{0}} (X : Cell (SFT S)) (s : S.pt ℂ) (d : ℤ)

/-- Fiber at s. -/
abbrev cell : Cell (SchFT ℂ) := X.bch s.hom

abbrev idpt := Sp.pt (RingHom.id ℂ)

lemma idpt_pt : s.hom.pt idpt = s :=
  Scheme.pt.ext (by rw [Scheme.pt.hom_pt, idpt, Sp.hom_pt, Sp.map_id, Category.id_comp])

abbrev bch (R : Type) [Ring R] : X.HB s R d ≃ₗ[R] (cell X s).HB idpt R d :=
  (X.isCart_bc _).pullBEquiv R d (idpt_pt s)

def W (w : ℤ) : Submodule ℂ (X.HB s ℂ d) :=
  ((cell X s).W (RingHom.id _) ℂ d w).comap (bch X s d ℂ).toLinearMap

def F (p : ℤ) : Submodule ℂ (X.HB s ℂ d) :=
  ((cell X s).F (RingHom.id _) d p).comap (bch X s d ℂ).toLinearMap

end CohomologyFiber

/-! ## Varying -/

variable {ι : Type} {B : RationalPrincipalOpen ι}

structure CohomologyFamily (B : RationalPrincipalOpen ι) where
  cell : Cell (SchFT B.R)
  d : ℤ
  good : SmoothProjectiveCell cell

namespace CohomologyFamily

variable (X : CohomologyFamily B) {x y z : B.domain}

/-- The basis types. -/
abbrev HN := X.cell.HN X.d
abbrev HB (x : B.domain) (R : Type) [Ring R] := X.cell.HB (B.toPoint x) R X.d
abbrev Frame (n : Type) := Basis n B.R X.HN
abbrev Mark (n : Type) (x : B.domain) := Basis n ℚ (X.HB x ℚ)

abbrev Integral (b : X.Mark n x) :=
  X.cell.IntegralBasis _ _ b

abbrev castB (x : B.domain) := X.cell.castB (B.toPoint x) X.d ℚ ℂ

abbrev period (x : B.domain) : X.HN →ₛₗ[B.evaluate x] X.HB x ℂ :=
  X.cell.periodN (B.evaluate x) X.d

section

variable [Fintype n]

def vec (b : X.Mark n x) : (n → ℂ) →ₗ[ℂ] X.HB x ℂ where
  toFun v := ∑ i, v i • X.castB x (b i)
  map_add' := by intro; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intro; simp [smul_smul, Finset.smul_sum]

/-- Flags in Betti coordinates. -/
def W (b : X.Mark n x) (w : ℤ) : Submodule ℂ (n → ℂ) :=
  (CohomologyFiber.W _ _ _ w).comap (X.vec b)

def F (b : X.Mark n x) (p : ℤ) : Submodule ℂ (n → ℂ) :=
  (CohomologyFiber.F _ _ _ p).comap (X.vec b)

/-- Deligne torus. -/
def hodgeAction [DecidableEq n] (b : X.Mark n x) : HT →* GL n ℂ :=
  Groups.hodgeAction (X.W b) (X.F b)

end

section
variable [DecidableEq n] [Fintype n]

/-- Comparison convention Betti → de Rham. -/
def Displays (e : X.Frame n) (b : X.Mark n x) (P : GL n ℂ) : Prop :=
  ∀ j, X.castB x (b j) = ∑ i, P.val i j • X.period x (e i)

open Classical in
def comparison (e : X.Frame n) (b : X.Mark n x) : GL n ℂ :=
  if h : ∃ P, X.Displays e b P then h.choose else 1

def realization (e : X.Frame n) (b : X.Mark n x) : RSys ⊤ HT n where
  P := X.comparison e b
  T := X.hodgeAction b

end

/-! ## Travel -/

open Betti in
lemma stiff_geometry : StiffGeometry :=
  @StiffGeometry.assemblyStep AnalyticMoves.assemblyStep StiffTopology.assemblyStep

lemma proper (j) : IsProper (X.cell.X j).π := by
  have := X.good.projective j
  exact IsProjective.isProper _

lemma stiff : X.cell.Stiff (SFT.anOver _) B.toPoint := by
  have := stiff_geometry
  exact X.cell.stiff_of_smooth _ X.proper X.good.smooth

variable (R : Type) [Ring R]

local notation "Πp" => Path.Homotopic.Quotient

def transport (p : Πp x y) : X.HB x R ≃ₗ[R] X.HB y R :=
  X.stiff.tr R X.d p

def transportFrame (p : Πp x y) (b : X.Mark n x) : X.Mark n y :=
  b.map (X.transport ℚ p)

lemma transportFrame_apply (p : Πp x y) (b : X.Mark n x) (i) :
    X.transportFrame p b i = X.transport ℚ p (b i) :=
  Basis.map_apply ..

@[simp] lemma transport_refl : X.transport R (.refl x) = .refl .. :=
  X.stiff.tr_refl R X.d

@[simp] lemma transport_trans (p : Πp x y) (q : Πp y z) :
    X.transport R (p.trans q) = (X.transport R p).trans (X.transport R q) :=
  X.stiff.tr_trans ..

@[simp] lemma transport_symm (p : Πp x y) : X.transport R p.symm = (X.transport R p).symm :=
  X.stiff.tr_symm ..

@[simp] lemma transportFrame_refl (b : X.Mark n x) : X.transportFrame (.refl x) b = b := by
  ext; simp [transportFrame_apply]

lemma transportFrame_trans (p : Πp x y) (q : Πp y z) (b : X.Mark n x) :
    X.transportFrame (p.trans q) b = X.transportFrame q (X.transportFrame p b) := by
  ext; simp [transportFrame_apply]

lemma castB_transport (p : Πp x y) (v : X.HB x ℚ) :
    X.castB y (X.transport ℚ p v) = X.transport ℂ p (X.castB x v) :=
  X.stiff.postS_tr ℚ X.d (algebraMap ℚ ℂ).toAddMonoidHom p v

lemma vec_def [Fintype n] (b : X.Mark n x) (v) :
    X.vec b v = ∑ i, v i • X.castB x (b i) := rfl
lemma vec_transportFrame [Fintype n] (p : Πp x y) (b : X.Mark n x) (v) :
    X.vec (X.transportFrame p b) v = X.transport ℂ p (X.vec b v) := by
  simp only [vec_def, transportFrame_apply, castB_transport, map_sum, map_smul]

/-! ## Sheets -/

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
  {u : C(T,B.domain)}

structure Sheet (n : Type) (u : C(T,B.domain)) where
  b (x : T) : X.Mark n (u x)
  travels {x y : T} (p : Πp x y) : X.transportFrame (p.map u) (b x) = b y

theorem exists_sheet [SimplyConnectedSpace T] (u : C(T,B.domain)) (x : T)
    (b : X.Mark n (u x)) :
    ∃ S : X.Sheet n u, S.b x = b := by
  let q (y : T) : Πp x y := .mk (PathConnectedSpace.somePath x y)
  let s y := X.transportFrame ((q y).map u) b
  refine ⟨⟨s, fun {y z} p => ?_⟩, ?_⟩
  · unfold s
    have map (v : Πp x y) : (v.trans p).map u = (v.map u).trans (p.map u) := by
      induction v with | mk v =>
      induction p with | mk p =>
      exact congrArg Path.Homotopic.Quotient.mk (v.map_trans p u.continuous)
    rw [← transportFrame_trans, ← map, Subsingleton.elim ((q y).trans p) (q z)]
  · change X.transportFrame ((q x).map u) b = _
    rw [Subsingleton.elim (q x) (.refl x)]
    exact X.transportFrame_refl b

def Sheet.pull {X : CohomologyFamily B} (s : X.Sheet n u) (f : C(S,T)) :
    X.Sheet n (u.comp f) where
  b x := s.b (f x)
  travels p := by
    induction p with | mk p => exact s.travels ((Path.Homotopic.Quotient.mk p).map f)

variable {U V : Set (ι → ℂ)}

abbrev incl (h : U ⊆ B.domain) : C(U,B.domain) :=
  ⟨Set.inclusion h, continuous_inclusion _⟩

structure Patch (n : Type) (U : Set (ι → ℂ)) where
  isOpen : IsOpen U
  sub : U ⊆ B.domain
  sheet : X.Sheet n (incl sub)

namespace Patch

variable {X} (p : X.Patch n U)

abbrev inc : C(U,B.domain) := incl p.sub

abbrev b (x : U) : X.Mark n (p.inc x) := p.sheet.b x

lemma travels {x y : U} (q : Πp x y) : X.transportFrame (q.map p.inc) (p.b x) = p.b y :=
  p.sheet.travels q

def restrict (ho : IsOpen V) (h : V ⊆ U) : X.Patch n V where
  isOpen := ho
  sub := Set.Subset.trans h p.sub
  sheet := p.sheet.pull ⟨Set.inclusion h, continuous_inclusion _⟩

variable [DecidableEq n] [Fintype n] (e : X.Frame n)

open Classical in
def comparisonFamily : ComparisonFamily U n where
  comparison x := if h : x ∈ U then X.comparison e (p.b ⟨x, h⟩) else 1
  hodgeAction x := if h : x ∈ U then X.hodgeAction (p.b ⟨x, h⟩) else 1

lemma comparisonFamily_comparison (x : U) : (p.comparisonFamily e).comparison x.val = X.comparison e (p.b x) :=
  dite_eq_left x.property

lemma comparisonFamily_hodgeAction (x : U) : (p.comparisonFamily e).hodgeAction x.val = X.hodgeAction (p.b x) :=
  dite_eq_left x.property

lemma comparisonFamily_fiber (x : U) : (p.comparisonFamily e).fiber x.val = X.realization e (p.b x) := by
  rw [ComparisonFamily.fiber, comparisonFamily_comparison, comparisonFamily_hodgeAction]; rfl

end Patch

/-- Patch through any given marking. -/
theorem exists_patch [Fintype ι] (x : B.domain) (b : X.Mark n x) :
    ∃ (U : Set (ι → ℂ)) (hx : x.val ∈ U) (p : X.Patch n U),
      Convex ℝ U ∧ p.b ⟨x.val, hx⟩ = b := by
  obtain ⟨ε,hε,h⟩ := Metric.isOpen_iff.mp B.isOpen_domain x.val x.property
  let U := Metric.ball x.val ε
  have hx : x.val ∈ U := Metric.mem_ball_self hε
  have co : Convex ℝ U := convex_ball _ _
  have := co.contractibleSpace ⟨_,hx⟩
  obtain ⟨s,hs⟩ := X.exists_sheet (T := U) (incl h) ⟨_,hx⟩ b
  exact ⟨_,hx,⟨Metric.isOpen_ball,h,s⟩,co,hs⟩

/-- A connected patch through two points and given marking at one. -/
theorem exists_patch_two (x y : B.domain) (b : X.Mark n x) :
    ∃ (U : Set (ι → ℂ)) (hx : x.val ∈ U) (_ : y.val ∈ U) (p : X.Patch n U),
      SimplyConnectedSpace U ∧ p.b ⟨x.val, hx⟩ = b := by
  obtain ⟨z,hx,hy⟩ := (B.dense_visible y).inter_open_nonempty _ (B.isOpen_visible x)
    (B.dense_visible x).nonempty
  let z' : B.domain := ⟨z, B.visible_subset x hx⟩
  have hx' : x.val ∈ B.visible z' := B.visible_symm hx
  have := (B.starConvex_visible z').contractibleSpace ⟨_,hx'⟩
  obtain ⟨s,hs⟩ := X.exists_sheet (incl (B.visible_subset z')) ⟨x.val, hx'⟩ b
  exact ⟨_,hx',B.visible_symm hy,⟨B.isOpen_visible z',_,s⟩,inferInstance,hs⟩

end CohomologyFamily
end OAI.NumberTheory.Transcendence.IteratedPeriods
