module

public import OAI.NumberTheory.Langlands.Post
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Test
public import OAI.NumberTheory.Langlands.WireSys.HorizontalHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.HilbRep.Attains

/-!
# Specialization of slots: input data

Slots are unary framed lists with labels
predicting columns for all marks simultaneously. We want these along *all*
horizontal translates of profiles shrinking to 1. On each translate we
have a cap on the total cost, and predictions of the mixed price/charge
when paired with the reference frame.

This API abstracts away from profiles; input only their means and moments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections Arith ED MeasureTheory Filter
open scoped Ac Analysis.Langlands.Frobenius InnerProductSpace Topology

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G]
  {d : Type} [Fintype d] [Division]

section

section Motion

/-! ### Lifting to horizontal translates -/

variable [R.NeutralTensor] {P : R.N}
  (D : R.wires.SubRightAct (TimeGroup G))
  (s : Scalar R) (close : Bool)
  {Y : Type} [MeasurableSpace Y]

/-- A slot in horizontal arithmetic. -/
abbrev LocalSlot (D : R.wires.SubRightAct (TimeGroup G)) (close : Bool) (P : R.N)
    (d Y : Type) [Fintype d] [MeasurableSpace Y] :=
  FramedList ((D.sub.horiz close).F P) d Y

def realize (F : LocalSlot D close P d Y) : FramedList (R.nIncl P) d Y :=
  let m := (D.sub.horiz close).realize
  F.post m.toTMap m.rank_eq (m.iso.app P)

def shift (z : TimeGroup G) (h : (D.translate close z).PreservesRank)
    (F : LocalSlot D close P d Y) : LocalSlot D close P d Y :=
  F.post (D.translate close z).toTMap h ((D.translate close z).iso.app P)

/-- An ambient frame and its translate arising up to isomorphism
from a horizontal slot and its translate. -/
def Cohere (z : TimeGroup G) (F Fz : FramedList (R.nIncl P) d Y) : Prop :=
  ∃ F' : LocalSlot D close P d Y,
    (D.sub.scalar s close).Horizontal F'.A ∧
    F'.full.Paints F'.m ∧
    (realize D close F').IsIso F ∧
    ∀ h, (realize D close (shift D close z h F')).IsIso Fz

structure Motion : Prop where
  action : D.HeightAction s close (D.heightAct s close)
  rank (z) : (D.translate close z).PreservesRank

end Motion

/-- Mode frame labels, with columns depending linearly on phase. -/
abbrev Columns (p : TimeMode G) (d V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  d → (p.Mat →L[ℝ] V)

variable {a V : Type} [Fintype a] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] {p : TimeMode G}

structure GoodColumns (K : Set (Columns p d V)) : Prop where
  compact : IsCompact K
  ind : ∀ y ∈ K, LinearIndependent ℝ (fun j => y j 1)
  law : ∀ y ∈ K, ∀ j z, ‖y j (p.S z)‖ ^ 2 = TimeGroup.scale z * ‖y j 1‖ ^ 2


section

variable {P : R.B} (s : Scalar R) (r : Label (P ⊗ₒ P) (Rotation V))

/-- One slot's predictions of charges, by pairing with reference. -/
structure GoodSlot (ref : Test P a V)
    (K : Set (Columns p d V)) (mat : p.Mat) (moment : ℝ) (j : d)
    (F : FramedList P Unit (Columns p d V)) : Prop where
  valid : F.Valid s r
  support : ∀ᵐ y ∂F.m.law, y ∈ K
  total : (gram F.A 1 1).re = moment * ∫ y, ‖y j 1‖ ^ 2 ∂F.m.law
  mixed : ∀ (x : a → ℤ) E, MeasurableSet E →
    (F.crossPrice s ref r (leftRow 1) (rightRow (fun i => x i)) E).re =
      ∫ y in E, ⟪y.1.1 j mat, y.2 (combo x y.1.2)⟫_ℝ ∂(F.weave ref r).law

end

variable [R.NeutralTensor] {P : R.N}
  (D : R.wires.SubRightAct (TimeGroup G)) (s : Scalar R) (close : Bool)

/-- All translates available with slots for each mark sharing a label at base. -/
def Ready (r : Label (R.nIncl P ⊗ₒ R.nIncl P) (Rotation V)) (ref : Test (R.nIncl P) a V)
    (K : Set (Columns p d V)) (mat : TimeGroup G → p.Mat) (moment : TimeGroup G → ℝ) : Prop :=
  ∃ F : TimeGroup G → d → FramedList (R.nIncl P) Unit (Columns p d V),
    (∀ z j, GoodSlot s r ref K (mat z) (moment z) j (F z j)) ∧
    (∀ j k, (F 1 j).Same (F 1 k)) ∧
    ∀ z j, Cohere D s close z (F 1 j) (F z j)

/-- Availability of slots as profiles localize. -/
def HasSlots (r : Label (R.nIncl P ⊗ₒ R.nIncl P) (Rotation V)) (ref : Test (R.nIncl P) a V)
    (p : TimeMode G) (d : Type) [Fintype d] : Prop :=
  ∃ (K : Set (Columns p d V)) (_ : GoodColumns K)
    (mat : ℕ → TimeGroup G → p.Mat) (moment : ℕ → TimeGroup G → ℝ),
    (∀ z, Tendsto (fun n => mat n z) atTop (𝓝 (p.S z))) ∧
    (∀ z, Tendsto (fun n => moment n z) atTop (𝓝 (TimeGroup.scale z))) ∧
    ∀ n, Ready D s close r ref K (mat n) (moment n)


end

/-- Attainment from slots in arithmetic with split edge. -/
class SlotAPI : Prop where
  attain
    {R : Arith} [R.Full] {G : Type} [Group G] [TopologicalSpace G]
    {P : R.N} {d a V : Type} [Fintype d] [Fintype a]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
    [FiniteDimensional ℝ V] [BorelSpace V]
    {D : R.wires.SubRightAct (TimeGroup G)} {s : Scalar R} {close : Bool}
    {r : Label (R.nIncl P ⊗ₒ R.nIncl P) (Rotation V)} {ref : Test (R.nIncl P) a V}
    {p : TimeMode G}
    (hs : s.Valid) (hm : Motion D s close) (hr : Edge r)
    (hu : ∃ u : Label (R.nIncl P) (Rotation V), Clear u ∧ r = u.edge)
    (href : Reference s r ref) (hc : Firm ref)
    (h : HasSlots D s close r ref p d) :
    (D.heightRep s close).Attains p (Fintype.card d)

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

