module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.WingDry
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.FreeAxis
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts

/-! # Projection axis for taking a transverse curve -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type} {Y : Deck O σ}
    {s : Y.special.gd.Pixel} {d : ℕ} {H : Hasse s d} [NeZero O.level]

open Shape

structure Pulse (H : Hasse s d) {j} (h : j ≤ d) extends Axis H h where
  vane : Tail O d j
  aim : S.atlas O.level R.home
  picks : ∀ i, ∃ w ≠ vane, extra w = feathers aim toPane i
  reach : Set Y.space.Pt
  isOpen : IsOpen reach
  belongs : reach ⊆ toPane.range
  lean : ∀ z ∈ reach, LeanSlice aim (ptMap (dataMap Y) z)

namespace Pulse

variable [ChartDimAPI R.k] [SprayAPI R.toGround] [WingIsolation R] [RoomLaw R]
  [MeadowQP R.toGround] [Clearance R.toGround]
  (v : Y.Firm d) (P : H.Proper (S.overhead O.level))
include v P

lemma site {j} (lt : j < d) (z : Y.special.space R.home)
    (hz : point z ⊥ ∈ (H.step j).set) :
    ∃ a : Pulse H lt.le, ptMap Y.spIncl (point z ⊥) ∈ a.reach := by
  let h := lt.le
  let a := (dataMap Y).app (Y.spIncl.app z)
  let i : Tail O d j ≃ S.Wing O.level ⊕ Fin (d-j) :=
    Fintype.equivOfCardEq (by simp [Tail,Layer.count,Nat.add_sub_assoc h])
  obtain ⟨p,x,e,c⟩ :
      ∃ (p : Face H) (x : p.A ⟶ R.home), p.point x = Y.spIncl.app z ∧ CapAt (pin x)
        (cutBy (cutBy {q | p.clock ∈ q.asIdeal} (feathers a p.toPane)) (p.wire.head h)) (d-j) := by
    obtain ⟨p,x,e⟩ := Face.exists_face H v (Y.spIncl.app z)
    obtain ⟨w,c⟩ := wingTrim a v P p x (by rw [e])
      (isClosed_cutBy p.closed_clock (feathers a p.toPane)) (fun _ => id) h
    exact ⟨⟨p.toPane,w⟩,x,e,c⟩
  have := p.noeth
  obtain ⟨f,g,c⟩ := c.slice (pin_max x)
    (isClosed_cutBy (isClosed_cutBy p.closed_clock _) _)
  obtain ⟨t,l⟩ := p.step_values v P x e h hz
  let extra := Sum.elim (feathers a p.toPane) f ∘ i
  have I (w) : extra (i.symm (.inl w)) = feathers a p.toPane w := by simp [extra]
  have J (w) : extra (i.symm (.inr w)) = f w := by simp [extra]

  obtain ⟨r,n,nz⟩ := Nozzle.exists_away (f := p.dial h extra) x (by
    rintro (_|(k|k))
    · exact t
    · exact l k
    · change x (extra k) = 0
      obtain ⟨w|w,rfl⟩ := i.symm.surjective k
      · have h := riser_wing a (A := R.home) (fun _ => 0)
        rw [riser_zero] at h
        rw [I, feathers_map]
        change core.proj R.p _ ((wing a).app ((dataMap Y).app (p.point x)) w) = 0
        rw [e,h]
        exact map_zero _
      · rw [J]
        exact g w) (by
      rintro q ⟨_,m⟩
      refine c q ⟨⟨⟨m none,fun w => ?_⟩,fun k => m (.some (.inl k))⟩,fun w => ?_⟩
      · rw [← I]
        exact m (.some (.inr _))
      · rw [← J]
        exact m (.some (.inr _)))
    p.chart.domain (by
      have le : j ≤ O.count d := h.trans (Nat.le_add_left ..)
      simpa [Dial,Tail,Nat.card_eq_fintype_card,Nat.add_sub_of_le le] using p.pure v)
  obtain ⟨b,f⟩ := exists_liftAway r x (isUnit_iff_ne_zero.mpr n)
  let φ : p.A ⟶ (p.away r).A := toAway r
  have eq : (p.away r).dial h (φ ∘ extra) = φ ∘ p.dial h extra := by
    ext (_|(i|i))
    · exact (p.clock_eq φ).symm
    · rfl
    · rfl
  have nr : Nonempty (Nozzle ((p.away r).dial h (φ ∘ extra))) := by rw [eq]; exact nz
  obtain ⟨N⟩ := nr
  obtain ⟨U,o,mem,g⟩ := leanSlice_local a
  refine ⟨⟨⟨p.away r,_,N⟩, i.symm (.inr ⟨0,by omega⟩), a,?_,_,
    (p.away r).isOpen_range.inter (o.preimage (continuous_ptMap (dataMap Y))),
    Set.inter_subset_left,fun z hz => g _ hz.2⟩,⟨pin b,?_⟩,?_⟩
  · exact fun w => ⟨_,by simp, (congrArg φ (I w)).trans (feathers_map ..)⟩
  · rw [ptMap_point, ←e]
    change point (Y.space.map (toAway r) p.x) (primeMap b ⊥) = _
    rw [← point_map b _ ⊥,← Y.space.map_comp,f]
    rfl
  · rw [Set.mem_preimage,ptMap_point,ptMap_point]
    exact mem

lemma bank {j} (h : j < d) :
    ∃ K : Set (Pulse H h.le), K.Finite ∧
      ∀ z ∈ (H.step j).set, ∃ a ∈ K, ptMap Y.spIncl z ∈ a.reach := by
  have cov (z) (hz : z ∈ (H.step j).set) :
      ∃ a : Pulse H h.le, ptMap Y.spIncl z ∈ a.reach := by
    obtain ⟨x,g⟩ := v.sp.exists_ratPt isClosed_closure.isLocallyClosed
      (show (closure ({z} : Set _)).Nonempty from
        ⟨z,subset_closure (Set.mem_singleton _)⟩)
    have k := specializes_iff_mem_closure.mpr g
    obtain ⟨a,ha⟩ := site v P h x (k.mem_closed (H.step j).closed hz)
    exact ⟨a,(k.map (continuous_ptMap _)).mem_open a.isOpen ha⟩
  have := Pane.compact v.sp
  obtain ⟨K,c⟩ := (H.step j).closed.isCompact.elim_finite_subcover _
    (fun a : Pulse H h.le => a.isOpen.preimage (continuous_ptMap Y.spIncl))
    (fun z hz => Set.mem_iUnion.mpr (cov z hz))
  refine ⟨_,K.finite_toSet,fun z hz => ?_⟩
  obtain ⟨a,i,e⟩ := Set.mem_iUnion₂.mp (c hz)
  exact ⟨a,i,e⟩

end Pulse

def Pulsed (B : Set (Face H)) : Prop :=
  ∀ j, ∀ h : j < d, ∀ z ∈ (H.step j).set,
    ∃ a : Pulse H h.le, a.toFace ∈ B ∧ ptMap Y.spIncl z ∈ a.reach

lemma pulsed_exists [ChartDimAPI R.k] [SprayAPI R.toGround] [WingIsolation R]
    [RoomLaw R] [MeadowQP R.toGround] [Clearance R.toGround]
    (v : Y.Firm d) (P : H.Proper (S.overhead O.level))
    {B₀ : Set (Face H)} (fin : B₀.Finite) :
    ∃ B, B₀ ⊆ B ∧ B.Finite ∧ Pulsed B := by
  choose K f g using fun j : Fin d => Pulse.bank v P j.isLt
  refine ⟨_,Set.subset_union_left,fin.union (Set.finite_iUnion fun j => (f j).image (fun a => a.toFace)),?_⟩
  intro j h z hz
  obtain ⟨a,i,e⟩ := g ⟨j,by omega⟩ z hz
  exact ⟨a,.inr (Set.mem_iUnion.mpr ⟨_,a,i,rfl⟩),e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
