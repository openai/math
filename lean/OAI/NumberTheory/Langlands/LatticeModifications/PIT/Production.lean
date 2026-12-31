module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Checks
public import OAI.NumberTheory.Langlands.LatticeModifications.Correct
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook

/-! # Production hypotheses -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I D ι : Type} {M : Machine I}

namespace Playbill

/-- Synchronization of seed and tester regions. -/
structure Setup (B : Playbill M D ι) : Prop where
  station : B.grove.hedge.st = B.edict.st
  roles : ∀ᶠ i in B.edict.st.U.f, Disjoint (B.grove.hedge.roles i) (B.edict.roles i)
  regions : ∀ᶠ i in B.edict.st.U.f, Disjoint (B.grove.hedge.region i) (B.edict.region i)
  guard : B.grove.hedge.guard = B.edict.guard
  grown : B.grove.Good
  stamp : B.stamp.Final B.edict.st

variable [AddCommGroup D] (B : Playbill M D ι)

structure Stocked (b : ℕ) : Prop extends B.Setup where
  basic : B.edict.Basic
  rise : B.edict.Rise
  verified : B.reader.Verified B.edict
  rich : B.test.Rich b

/-- Standing station hypotheses on a board. No modes yet. -/
structure Production (L : Lab ι) (b : ℕ) : Prop extends B.Stocked b where
  inside : L.tube ⊆ B.edict.head.cone.tube
  plank : B.studio.Plank L

end Playbill

namespace Grain

variable {N : I → Ac.{0}} (x : Grain N)

theorem token (i : I) (j : (x.box i).idx) : word ((x.box i).term j) = x.w i := by
  change undeg (deg _) = _
  have h : ∃ a, deg a = deg (x.w i) := ⟨_,rfl⟩
  rw [undeg,dite_eq_left h]
  exact deg_injective h.choose_spec


theorem box_use : x.box.use = x.w := by
  funext i
  let : Unique (x.box i).idx := inferInstanceAs (Unique Unit)
  simp [Batch.use,x.token]

theorem weight_box (y : Grain M.N) (i : I) :
    weight M y.box i = (M.bench i).rank (y.aux i) := by
  let : Unique (y.box i).idx := inferInstanceAs (Unique Unit)
  rw [weight,Fintype.sum_unique]
  rfl

end Grain

theorem Hedge.Grown.parcel {H : Hedge M} {x} (h : H.Grown x) (d : D) :
    Parcel M H.st H.roles (x.sheet d) := by
  have u : Usage H.st.U H.st.K H.st.F H.roles x.box.use := x.box_use.symm ▸ h.usage
  refine ⟨⟨h.width,u.toAllowed,Eventually.of_forall ?_⟩,u,?_⟩
  · intro i j
    have e : word (((x.sheet d).box i).term j) = _ := x.token i j
    constructor <;> rw [e] <;> rfl
  · obtain ⟨c,v⟩ := h.bound
    exact ⟨c,v.mono fun i hi => (x.weight_box i).le.trans hi⟩

namespace Playbill

variable [AddCommGroup D] {B : Playbill M D ι}

namespace Setup

variable (s : B.Setup)
include s

theorem parcel (x : B.seeds.Obj) :
    Parcel M B.edict.st B.grove.hedge.roles (B.grove.sheet x) :=
  s.station ▸ (s.grown x.1).parcel x.2

theorem context (x : B.seeds.Obj) : (B.context x).OK B.edict.st := by
  have p := s.parcel x
  refine ⟨s.stamp.1,⟨p.toClear,?_,p.bound⟩,
    s.stamp.2 _ p.allowed p.usage.spare⟩
  exact ⟨p.allowed,p.usage.regular,Eventually.of_forall (fun _ _ _ => trivial),p.usage.spare⟩

theorem use (x : B.seeds.Obj) (p : B.edict.Packet) :
    (B.context x).Use B.edict.st p.val.box.use := by
  have q : B.edict.loom.OK _ := p.ok
  refine ⟨?_,s.stamp.2 _ q.allowed q.usage.spare⟩
  filter_upwards [s.roles, (s.parcel x).usage.roles, q.usage.roles] with i d u v
  exact Finset.disjoint_left.mpr fun t a b => Set.disjoint_left.mp d (u t a) (v t b)

end Setup

theorem plate_width (B : Playbill M D ι) (x : B.seeds.Obj) (p : Sheet M.N D) :
    (B.plate x p).tag.width = (B.grove.sheet x).tag.width + p.tag.width := by
  change 0 + _ + _ = _
  rw [zero_add]
  rfl

theorem plate_yaw (B : Playbill M D ι) (x : B.seeds.Obj) (p : Sheet M.N D) :
    (B.plate x p).tag.yaw = x.2 + p.tag.yaw := by
  change 0 + x.2 + _ = _
  rw [zero_add]

def label (B : Playbill M D ι) (x : B.seeds.Obj) :=
  B.edict.head.lab (B.grove.sheet x).tag

theorem Setup.live (s : B.Setup) (h : B.edict.head.Valid B.edict.st.F)
    (x : B.seeds.Obj) (p : B.edict.Packet)
    (pos : B.test.cone.Pos (Lab.qr (B.label x) + Lab.qr (B.test.label p))) :
    B.roll.live x p := by
  have q : B.edict.loom.OK _ := p.ok
  change B.edict.head.live (B.plate x p.val).tag.width (B.plate x p.val).tag.yaw
  rw [plate_width,plate_yaw]
  apply h.live_of_pos ((s.parcel x).approaches.supports.add q.approaches.supports)
  rw [Heading.pos,h.label_add,map_add]
  exact pos

theorem Setup.tail (s : B.Setup) (h : B.edict.head.Valid B.edict.st.F)
    (x : B.seeds.Obj) : B.test.Tail (B.roll.live x) := by
  refine ⟨-Lab.qr (B.label x),fun p k => s.live h x p ?_⟩
  rwa [sub_neg_eq_add,add_comm] at k

end Playbill
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
