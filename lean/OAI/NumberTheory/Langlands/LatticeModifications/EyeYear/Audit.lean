module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

@[expose] public noncomputable section

/-! # Plate audit -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open Filter Supply PIT
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {M : Machine I} {D ι : Type} [AddCommGroup D]
  (B : Playbill M D ι) (w : B.seeds.Obj) (p : B.test.Packet)

/-- Ordered tester batch index → port terms. -/
def index (i) : (p.val.box i).idx ≃ ((B.plate w p.val).box i).idx where
  toFun j := (((),()),j)
  invFun k := k.2
  left_inv _ := rfl
  right_inv _ := rfl

abbrev stem := B.grove.grain w.1

abbrev portStamp : Stamping (B.plate w p.val).box := fun i _ => B.stamp.mark i

abbrev seedRate := rank M B.edict.st.U (stem B w).box

/-- Plate word audit:
positive or not, this is the union, marked. -/
structure Audit : Prop where
  stamp : B.stamp.Final B.edict.st
  seed : Parcel M B.edict.st B.grove.hedge.roles (B.grove.sheet w)
  tester : Parcel M B.edict.st B.edict.roles p.val
  marked : Marked B.edict.st B.stamp.mark (B.plate w p.val)
  width : (B.plate w p.val).tag.width = (stem B w).width + p.val.tag.width
  fresh :
    ∀ᶠ i in B.edict.st.U.f,
      Disjoint (B.stamp.text i) ((stem B w).w i) ∧
      Disjoint (B.stamp.text i ∪ (stem B w).w i) (p.val.box.use i)

  word :
    ∀ᶠ i in B.edict.st.U.f, ∀ j,
      (B.plate w p.val).box.words i (index B w p i j) =
        B.stamp.text i ∪ (stem B w).w i ∪ p.val.box.words i j
  aux (i j) :
      (((B.plate w p.val).box i).term (index B w p i j)).aux =
        (B.stamp.aux i ⊗ₒ (stem B w).aux i) ⊗ₒ ((p.val.box i).term j).aux
  seed_rate : Tendsto (fun i => (M.bench i).rank ((stem B w).aux i))
    B.edict.st.U.f (𝓝 (seedRate B w))
  tester_rate : Tendsto (weight M p.val.box) B.edict.st.U.f (𝓝 (B.test.rank p))
  mass : Tendsto (Stamping.mass B.edict.st (portStamp B w p))
    B.edict.st.U.f (𝓝 (seedRate B w * B.test.rank p))
  floats : B.edict.st.F.White (B.plate w p.val).tag.width →
    Floats B.edict.st (B.plate w p.val).tag.width (portStamp B w p)

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

/-! # Plate audit proof -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open Filter Supply PIT
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {M : Machine I} {D ι : Type} [AddCommGroup D]
  {B : Playbill M D ι} (w : B.seeds.Obj) (p : B.test.Packet)

theorem audit (setup : B.Setup) (pad : 0 ≤ B.edict.st.pad) : Audit B w p := by
  have se := setup.parcel w
  have c := setup.context w
  have u := setup.use w p
  have t : B.edict.loom.OK _ := p.ok
  have te := t.toParcel
  have ma := c.marked_mul te u
  have sd : ∀ᶠ i in B.edict.st.U.f,
      Disjoint (B.stamp.text i) ((stem B w).w i) ∧
      Disjoint (B.stamp.text i ∪ (stem B w).w i) (p.val.box.use i) := by
    filter_upwards [c.before.disjoint,u.1,u.2.disjoint] with i d e f
    rw [← Grain.box_use]
    exact ⟨d.symm, Finset.disjoint_union_left.mpr ⟨f.symm,e⟩⟩
  have mass : Tendsto (Stamping.mass B.edict.st (portStamp B w p))
      B.edict.st.U.f (𝓝 (seedRate B w * B.test.rank p)) := by
    exact Tendsto.congr (fun i => by
      simp only [Stamping.mass,portStamp,← Finset.sum_mul]; rfl) (c.hasMass.mul te)
  refine ⟨setup.stamp,se,te,ma,B.plate_width _ _,sd,?_,fun _ _ => rfl,
    Tendsto.congr (fun i => (stem B w).weight_box i) se.tends, te.tends, mass,?_⟩

  · filter_upwards [sd,te.term] with i d t j
    apply word_of
    rw [Batch.words,deg_union (d.2.mono_right (Batch.subset_use ..)),deg_union d.1]
    rw [(t j).1]
    rfl
  · intro h
    exact ⟨(ma.swarm pad h).toShoal,h,
      ma.badge.mono fun _ b j => ⟨b.1 j,b.2.1.1,b.2.2⟩,
      bounded_above mass⟩

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear
