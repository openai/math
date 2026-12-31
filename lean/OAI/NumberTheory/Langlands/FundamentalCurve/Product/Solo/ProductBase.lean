module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.ProductSolo
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension.Boundary
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.LeafUse
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Packets

/-! The pairing inclusion and hyperplane lift before taking invariants.
We give them on presheaf representatives. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo

open Analysis.Langlands
open scoped CompactlySupported
attribute [local instance low] InnerProductSpace.complexToReal
open CategoryTheory Sites Forms HeckeLFunctions HeckeLFunctions.Lift

variable {k : Type} [Field k] [Points k]
  {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {D : Display k} {S : Deck D G.Z}
  {U : Setup D (Div G)} {H : Harmonic G.K}
  {l : U.Leaf H} {deg : Div G →ₗ[ℝ] ℝ}
  (s : Solo G S l deg)
include s

lemma mem_domain {x} : x ∈ l.domain ↔ x ∈ plane G H deg := by
  rw [plane_iff]
  obtain ⟨_,r⟩ := s.ready
  exact ⟨fun h => s.trace.necessary (r.globalLift h), fun h => s.trace.attain h⟩

/-- Pairs yield labels lifting locally. -/
def valid : Pairs G H →ₗ[ℝ] U.ext.valid :=
  l.label.codRestrict _ (fun x => s.ready.choose_spec.has x)

/-- The inclusion. -/
def includeB : Pairs G H →ₗ[ℝ] Γₘ U.ext.B :=
  U.ext.validSections.comp s.valid

theorem includeB_app (x X) :
    ((s.includeB x).app X).val = ((l.tensor x.1).app X, x.2) := rfl

theorem includeB_via {t a} (h : PSquare.Via t a) (p X) :
    ((s.includeB (t,p)).app X).val =
      ((U.dec X).tsq (fun i => Square.map (l.formsAt X) (a i)), p) :=
  Prod.ext (s.ready.choose_spec.tensor_app h X) rfl

/-- Lift of the inclusion on the plane. -/
def planeLift : (plane G H deg) →ₗ[ℝ] Γₘ U.ext.C where
  toFun x := (s.ready.choose_spec.globalLift (s.mem_domain.mpr x.property)).liftSection
  map_add' x y := Γₘ.ext fun X => Subtype.ext (Prod.ext
    (congrArg (fun b => (b.app X).val) (map_add s.includeB x.val y.val))
    (congrArg (fun d => d.app X) (map_add l.emit x.val y.val)))
  map_smul' c x := Γₘ.ext fun X => Subtype.ext (Prod.ext
    (congrArg (fun b => (b.app X).val) (map_smul s.includeB c x.val))
    (congrArg (fun d => d.app X) (map_smul l.emit c x.val)))

theorem planeLift_π (x) :
    Γₘ.map U.ext.seq.p (s.planeLift x) = s.includeB x.val := rfl

theorem planeLift_app (x X) :
    ((s.planeLift x).app X).val =
      (((s.includeB x.val).app X).val, (l.emit x.val).app X) := rfl

/-- Connecting product before descent. -/
def delta : Pairs G H →ₗ[ℝ] H1 D.J U.ext.A :=
  U.ext.seq.boundary.comp s.includeB

theorem delta_zero_iff [IsSite D] (x) :
    s.delta x = 0 ↔ PSquare.trace x.1 = deg x.2 := by
  have := s.good
  change U.ext.boundary (s.valid x) = 0 ↔ _
  rw [U.ext.boundary_zero_iff U.ds_sheaf]
  exact ⟨fun ⟨_,h⟩ => s.trace.necessary h, fun h =>
    ⟨_,s.ready.choose_spec.globalLift (s.trace.attain h)⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo
