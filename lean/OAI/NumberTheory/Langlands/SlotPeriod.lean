module

public import OAI.NumberTheory.Langlands.FreshChart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.StageSlots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
public import OAI.NumberTheory.Langlands.Regularize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Local.Locality
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPSupport
import OAI.NumberTheory.Langlands.PacketSplit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.FlatSpan
import OAI.NumberTheory.Langlands.CopiesCost
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-!
# Fresh charts are flat and split
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

open Set _root_.Filter Langlands.TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {i j : ι} {S : Space}

section
omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

theorem _root_.OAI.NumberTheory.Langlands.Finsupp.fresh_single (e : i < j) (f : Profile G) :
    (Finsupp.single i f).Fresh j := by
  classical
  intro k hk
  have : k = i := by
    by_contra ne
    exact Finsupp.mem_support_iff.mp hk (Finsupp.single_eq_of_ne ne)
  exact this.symm ▸ e

theorem Chart.Fresh.smul {P : Chart G ι} (hp : P.Fresh j) (g : Sym) :
    (g • P).Fresh j := hp

theorem _root_.OAI.NumberTheory.Langlands.Finsupp.Fresh.zero {X : MP G ι} (hx : X.Fresh j) :
    X j = 0 :=
  Finsupp.notMem_support_iff.mp fun hj => lt_irrefl j (hx j hj)

theorem _root_.OAI.NumberTheory.Langlands.Finsupp.Fresh.add_single {X : MP G ι} (hx : X.Fresh j) (f : Profile G) :
    X + Finsupp.single j f = X ⊔ Finsupp.single j f :=
  MP.add_single_sup hx.zero

end

section
variable [NoMinOrder ι]

theorem MP.exists_fresh_mass_sup (j : ι) (X : MP G ι) {r : ℝ} (hr : 0 ≤ r) :
    ∃ Y : MP G ι, Y.mass = r ∧ Y.Fresh j ∧ (X ⊔ Y).mass = X.mass + Y.mass := by
  obtain ⟨f, hf⟩ := exists_profile_mass G hr
  obtain ⟨i, hi, he⟩ := (Set.Iio_infinite j).exists_notMem_finset X.support
  refine ⟨_, (mass_single i f).trans hf, Finsupp.fresh_single hi _, ?_⟩
  rw [← MP.add_single_sup (Finsupp.notMem_support_iff.mp he), MP.mass_add]

variable (G)

theorem Chart.exists_width_fresh (j : ι) (r : ℝ) :
    ∃ P : Chart G ι, P.width = r ∧ P.Fresh j := by
  obtain ⟨p, hp⟩ := Pack.exists_size r
  obtain ⟨Y, hy, fy, -⟩ := MP.exists_fresh_mass_sup (G := G) j 0 (sub_nonneg.mpr hp.le)
  exact ⟨⟨p, Y⟩, by simp [width, hy], fy⟩

theorem Local.exists_width_fresh {s : Set Wire} (h : Local s) (j : ι) (r : ℝ) :
    ∃ P : Chart G ι, P.width = r ∧ P.Fresh j ∧ P.wire ∉ s := by
  obtain ⟨P, hp, fp⟩ := Chart.exists_width_fresh G j r
  obtain ⟨g, hg⟩ := h.exists_fresh_chart P
  exact ⟨_, (Chart.width_smul ..).trans hp, fp.smul g, hg⟩

end

/-- Interpolation with a chosen epoch's gauge and freshness of earlier epochs.
No fee or horizon assumptions. -/
structure Slots.Period (A : Slots G ι S) (h : S.Gauge) (j : ι) : Prop where
  mds : A.MDS
  mobile : A.Mobile
  fresh (p : Pack) (f : Profile G) {i : ι} (e : i < j) :
    h (A.core p (.single i f)) = 0

theorem Stage.mobile (T : Stage G ι S) : T.slots.Mobile :=
  fun g p f => (T.slot_smul g p f).symm

theorem Stage.period (T : Stage G ι S) (j) : T.slots.Period (T.gauge j) j :=
  ⟨T.mds, T.mobile, fun p f => T.fresh p f⟩

namespace Slots

theorem MDS.slot_single {A : Slots G ι S} (h : A.MDS) {P : Chart G ι}
    (hp : P.Fresh j) (f : Profile G) :
    A.slot P (.single j f) = (A.obj P).lo ⊔ A.atPack P.pack (.single j f) := by
  rw [slot_eq, Finsupp.Fresh.add_single hp f, h.atPack_sup]
  rfl

namespace Period
variable {A : Slots G ι S} {h : S.Gauge} (u : A.Period h j)
    {P Q : Chart G ι} {X Y : MP G ι}
include u

theorem flat_atPack (p : Pack) (hx : X.Fresh j) :
    h.Flat (A.atPack p X) := by
  rw [← MP.support_sup_single X, u.mds.atPack_finset_sup]
  exact h.flat_finset_sup fun i hi => h.flat_copies (u.fresh p _ (hx i hi)) _

theorem flat_obj (hp : P.Fresh j) : h.FlatI (A.obj P) :=
  ⟨u.flat_atPack _ hp, h.flat_axis _⟩

theorem flat_slot (hp : P.Fresh j) (hx : X.Fresh j) : h.Flat (A.slot P X) :=
  (u.flat_obj (hp.cut hx)).1

theorem flat_box (hp : P.Fresh j) (hq : Q.Fresh j) :
    h.FlatI (A.box P Q) :=
  (u.flat_obj hp).tensor (u.flat_obj hq)

theorem flat_rect (hp : P.Fresh j) (hq : Q.Fresh j)
    (hx : X.Fresh j) (hy : Y.Fresh j) :
    h.Flat (A.rect P Q X Y) :=
  (u.flat_obj hp).rect (u.flat_obj hq) (u.flat_slot hp hx) (u.flat_slot hq hy)

theorem flat_menu {κ : Type} [Fintype κ] {X Y : κ → MP G ι}
    (hp : P.Fresh j) (hq : Q.Fresh j) (hx : ∀ k, (X k).Fresh j) (hy : ∀ k, (Y k).Fresh j) :
    h.Flat (A.menu P Q X Y) :=
  (u.flat_box hp hq).1.sup
    (h.flat_finset_sup fun k _ => u.flat_rect hp hq (hx k) (hy k))

theorem flat_triOn (hp : P.Fresh j) (hq : Q.Fresh j) (f : Profile G)
    {E : Set ι} (e : E ⊆ Iio j) :
    h.Flat (A.triOn P Q f E) := by
  refine A.triOn_induction _ _ _ _ h.closed_flat ?_
  intro κ _ i _ _ hi _
  exact u.flat_menu hp hq (fun k => Finsupp.fresh_single (e (hi k)) _)
    (fun k => Finsupp.fresh_single (e (hi k)) _)

variable [NoMinOrder ι]

theorem flat_tri (g : A.Generated) (hpq : P.wire ≠ Q.wire)
    (hp : P.Fresh j) (hq : Q.Fresh j) (f : Profile G) :
    h.Flat (A.tri P Q f) := by
  rw [← g.generate hpq f (Set.Iio_infinite j)]
  exact u.flat_triOn hp hq f Subset.rfl

theorem flat_kernel (g : A.Generated) (hpq : P.wire ≠ Q.wire)
    (hp : P.Fresh j) (hq : Q.Fresh j) (f : Profile G)
    (hx : X.Fresh j) (hy : Y.Fresh j) :
    h.Flat (A.kernel P Q f X Y) :=
  (u.flat_tri g hpq hp hq f).inf (u.flat_box (hp.cut hx) (hq.cut hy)).1

theorem split_atPack (p : Pack) (hx : X.Fresh j) : h.Split (A.atPack p X) := by
  obtain ⟨Y, m, f, d⟩ := MP.exists_fresh_mass_sup j X (le_max_right (p.size - X.mass) 0)
  obtain ⟨hd, e⟩ := u.mds.atPack_compl p m d
  exact ⟨u.flat_atPack p hx, _, _, u.flat_atPack p f, e, hd⟩

theorem split_obj (hp : P.Fresh j) : h.SplitI (A.obj P) :=
  ⟨u.split_atPack _ hp, h.split_axis _⟩

theorem split_slot (hp : P.Fresh j) (hx : X.Fresh j) : h.Split (A.slot P X) :=
  (u.split_obj (hp.cut hx)).1

end Period
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
