module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Scan
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.Separate
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Signal

/-!
# Scan criterion for detection

For a rack of tests with a prime at the top we require: every principal
neighborhood there admits a scan in which disjoint column sets are
price separated. No compatibility of different scans required.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open Analysis.Langlands

open CategoryTheory FundamentalCurve Forms Sites Filter Topology

variable {k : Type} [Field k] [Points k] {D : Display k}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V : Type} [AddCommGroup V] [Module ℝ V] [Lattice V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (U : Setup D V) (h : H →ₗ[ℝ] Γₘ U.family.O)
  (wT : PSquare ℝ H →L[ℝ] W) (wP : V →ₗ[ℝ] W)

open Measured Measured.TilePrices

variable [Uncountable k] [Points.HeightAPI k] [RatPSD.StepAction] [HaveOmega k]


open Rack
variable {U h wT wP} {γ : PSquare ℝ H → ℝ}

/-- Separating scan. -/
def Scan.Splits {C : Rack D} {S} {X} (s : U.Scan h wT γ X) (f : X ⟶ C.box S) : Prop :=
  ∀ i j (hi : i ≤ S) (hj : j ≤ S), Disjoint i.val j.val →
    s.T.Separate ((baseMap (f ≫ C.go hi)).unop ≫ s.f) ((baseMap (f ≫ C.go hj)).unop ≫ s.f)

variable [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] [IsSite D] [U.Good]
  {Y : D.Test} (hy : ∀ X, Nonempty (X ⟶ Y))
  (hp : U.family.HasPatterns h) {C : Rack D} {ξ : C.whole.base.space}

include hy hp

lemma separating_of_scan (ha : U.Alibi Y h wT wP)
    {l : C.Seat ξ} (s : U.Scan h wT γ l.X) (hs : s.Splits l.f) :
    U.Separating h wT wP l := by
  obtain ⟨r,hr⟩ := ha.linear_reference hy
  have fill X q : ∃ t, ∃ x : VAt U.ds X, U.red.Presented t q x :=
    let ⟨_,_,hx⟩ := ha.fill q
    ⟨_,_,hx.res (hy X).some⟩

  intro x hx null
  refine s.ink_test hr hp ?_ hx
  by_contra hi
  obtain ⟨f,nz,sep⟩ := signal (s.ink r) (fun z c =>
    let ⟨_,hc⟩ := exists_nat_gt |c|
    ⟨_, s.ink_smul r z hc⟩) hi
  refine nz (null ⟨f,?_⟩)
  intro i j hi hj d x y
  apply sep
  have t := hs _ _ (less hi) (less hj) d
  rw [← edge_f hi,← edge_f hj] at t
  exact t.meet
    (s.ink_shield hr (fill _) i.principal (C.closed _) _ _)
    (s.ink_shield hr (fill _) j.principal (C.closed _) _ _)

theorem illuminates_of_scan (ξ : C.whole.base.space)
    (scan : ∀ {X} (f : X ⟶ C.whole) {a}, Cartesian f →
      IsPrincipal (baseMap f) a → a ∉ ξ.asIdeal →
      ∃ s : U.Scan h wT γ X, s.Splits f) :
    U.Illuminates (C := C) h wT ξ Y := by
  have get (l : C.Seat ξ) (hl : l.S = Sect.total) : ∃ s : U.Scan h wT γ l.X, s.Splits l.f := by
    obtain ⟨S,X,f,c,_,p,g⟩ := l
    change S = _ at hl
    subst S
    rw [point_all] at g
    exact scan f c p g
  obtain ⟨s,_⟩ := get (C.start ξ Sect.total) rfl
  refine ⟨s.forms (hy _).some, s.patterns hp, fun wP a => displays ξ (fun l hl => ?_)⟩
  obtain ⟨s,hs⟩ := get l hl
  exact separating_of_scan hy hp a s hs

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
