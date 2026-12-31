module

import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.PriceExists

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Fly
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Probe
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Infra
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pencil
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.ClockRead
import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Day
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Criterion

/-!
# Physical scan assembled
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open CategoryTheory FundamentalCurve Pairing Measured

variable {k : Type} [Field k] {K : Kit k} {n : ℕ} (X : Axes K n)

open Lift Forms Sites

attribute [local instance low] InnerProductSpace.complexToReal

variable {D : Display k} {V : Type} {U : Setup D V}
  {y : D.Obj (Opposite.op (K.A (K.ord n)))}
  (hy : Metering.Airfield (K := K) (n := n) U y)
  (F : (K.g.stage (K.ord n).c).Mill y)

variable [Points k] [Uncountable k] [Points.HeightAPI k] [RatPSD.StepAction]
  [HaveComponent k] [HaveOmega k] [ClockRead k]
  {m : Metering K} {X F} (v : K.Valid) (i : X.Infra m)
  [K.g.model.Pencils] (hd : K.g.model.HasDiffuse K.s) [NeZero n]

include v i hd

section
variable (t : X.Trip (X.engine F))

omit [Uncountable k] [Points.HeightAPI k] [RatPSD.StepAction]
  [HaveComponent k] [HaveOmega k] [ClockRead k] in
lemma Trip.splits (M : t.L.Measurement)
    {S T : Setup.Sect} (d : Disjoint S.val T.val) :
    M.T.Separate
      ((baseMap (F.rack.proj S)).unop ≫ t.e ≫ M.A.inc ⊤)
      ((baseMap (F.rack.proj T)).unop ≫ t.e ≫ M.A.inc ⊤) := by
  intro x y
  obtain ⟨_,_,d,hx,hy⟩ := F.sparse d x y
  exact meet_transfer M (t.meet_raw (fun x => ⟨_,F.eq x⟩) v hd i.separates d hx hy)

variable {o : K.V n →ₗ[ℝ] Γₘ U.family.O}
  (ho : m.Placements (n := n) U y o)
  [AddCommGroup V] [Module ℝ V] [Lattice V] [U.Good]
include hy ho

lemma Trip.scan (M : t.L.Measurement)
    {Z : D.Test} {f : Z ⟶ F.rack.whole} {a}
    (hf : IsPrincipal (baseMap f) a) (ha : IsUnit (t.e a)) :
    ∃ s : U.Scan o (wtT K.H.quat) (X.umbra m) Z, s.Splits f := by
  obtain ⟨l,e⟩ := hf.exists_lift t.e ha

  change (baseMap f).unop ≫ l = t.e at e
  have sq : (baseMap f).unop ≫ l ≫ M.A.inc ⊤ = t.e ≫ M.A.inc ⊤ := by rw [← Category.assoc,e]
  have wd := t.wide hy i.horizon i.law M
  obtain ⟨wz,u⟩ := t.wideAt hy i.horizon i.law M hf e
  obtain ⟨B,read⟩ := t.bearing hy v ho M i wd

  have readz x : M.T.read wz (U.family.atO o _ x) = M.hear ⊤ (B.j t.L.rt x) := by
    rw [← read,← U.family.atO_nat o f x]
    symm
    exact M.T.map_read wd (U.family.hom f) wz sq _
  refine ⟨B.scan M wz u readz,?_⟩
  intro S T _ _ d
  change M.T.Separate
    ((baseMap (f ≫ F.rack.proj S)).unop ≫ l ≫ M.A.inc ⊤)
    ((baseMap (f ≫ F.rack.proj T)).unop ≫ l ≫ M.A.inc ⊤)
  simp only [baseMap_comp,unop_comp,Category.assoc,sq]
  exact t.splits v i hd M d

variable [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] [IsSite D]

/-- There is a point of the total column carrying the vector lattice detector. -/
public theorem Infra.illuminates (hp : U.family.HasPatterns o) :
    ∃ ξ : F.rack.whole.base.space,
      U.Illuminates (C := F.rack) o (wtT K.H.quat) ξ ⟨_,y⟩ := by
  obtain ⟨p,h⟩ := i.trips (a := X.engine F) (fun _ => i.law.rat _)
  refine ⟨p,Setup.illuminates_of_scan (γ := X.umbra m) (C := F.rack) hy.reach hp p ?_⟩
  intro Z f a _ hf ha
  obtain ⟨t,ht⟩ := h a ha
  have := havePrices k
  obtain ⟨M⟩ := HavePrices.exists_measurement t.L
  exact t.scan hy v i hd ho M hf ht

end

public theorem Infra.flies : m.Flies n := by
  rintro V D _ _ _ _ _ _ U y _ hy ⟨F⟩ o ho hp
  obtain ⟨_,l⟩ := i.illuminates (F := F) hy v hd ho hp
  exact l.detective

omit i in
public theorem Has.flies (h : Has m n) : m.Flies n :=
  let ⟨_,i⟩ := h
  i.flies v hd

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
