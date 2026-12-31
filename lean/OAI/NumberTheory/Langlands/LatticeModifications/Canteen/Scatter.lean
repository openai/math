module

public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Meal

import OAI.NumberTheory.Langlands.AG.StampIso
import OAI.NumberTheory.Langlands.AG.EStamp.Partition
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest

/-!
# Divide a discount according to root
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen
open _root_.CategoryTheory AG Space Wall Lintel

variable {R : Roster} {S : Shape R} {O : Layer S}

private lemma pick {X : Farm O} (u : Fire X) (hx : X.param.Good)
    {C : Set X.space.Pt} (cl : IsClosed C) (st : X.gd.Stable C)
    (other : IsClosed (u.stroke.zeros \ C)) :
    ∃ w : Fire X, w.stroke.zeros ⊆ C ∧
      ∀ a : X.param.Touch, a.center ∈ C → w.atTouch a = u.atTouch a := by
  obtain ⟨s, hv, e⟩ := u.ext.effective.stamp hx
  have sw : s.supp = u.stroke.zeros := by
    rw [← hv.supp hx.toRegular, e]; exact u.ext.supp hx.toRegular
  have cl_s : IsClosed s.supp := (hv.supp hx.toRegular) ▸ hv.effective.closed hx.toRegular
  obtain ⟨r, p, rs⟩ := s.exists_part (Set.inter_subset_left (t := C))
    (cl_s.inter cl) (by rwa [Set.sdiff_self_inter, sw])
    (s.stable_region.inter st)

  obtain ⟨b, _, g, t⟩ := p.complement
  have mul : (r.mul b).Vertical X.param := by
    intro _ _ _
    rw [g.ideal]
    exact hv _ ‹_›
  obtain ⟨vr, vb⟩ := EStamp.mul_vertical_iff.mp mul
  refine ⟨⟨_, _, vr.extends_sec, r.sec_inv⟩, ?_, fun a ha => ?_⟩
  · change r.sec.zeroSet ⊆ _
    erw [← vr.extends_sec.supp hx.toRegular]
    rw [← vr.supp hx.toRegular] at rs
    exact rs.le.trans Set.inter_subset_right
  · have empty : a.center ∉ vb.toVDiv.supp := by
      rw [vb.supp hx.toRegular, t, rs]
      exact fun h => h.2 ⟨h.1, ha⟩
    have zero : a.val vb.toVDiv = 0 := by
      refine le_antisymm (not_lt.mp ?_) (a.val_nonneg vb.effective)
      exact fun h => empty ((vb.effective.center hx.toRegular _ _ a.hx).mpr h)
    change a.val vr.toVDiv = a.val u.L.div
    rw [← e, ← mul.congr hv g, vr.toVDiv_mul vb, map_add, zero, add_zero]

private lemma split_aux {I : Type} [Fintype I] {X : Farm O} {d}
    (hx : X.Fertile d) (cart : X.gdSp.Cart)
    {u : Fire X} {b : I → _} (hp : Planted X u.stroke b) :
    ∃ w : I → Fire X,
      (∀ i, Planted X (w i).stroke (fun _ : Unit => b i)) ∧
      ∀ a, u.atTouch a = ∑ i, (w i).atTouch a := by
  let C (i) := ptMap X.spIncl ''
    (ptMap X.special.base ⁻¹' (b i).canopy O.level)
  have cl i : IsClosed (C i) :=
    hx.closed.pt.isClosedMap _ ((GD.isClosed_hull _ _).preimage (continuous_ptMap _))
  have st i : X.gd.Stable (C i) :=
    cart.image ((GD.stable_hull _ _).preimage X.special.baseMap)
  have apart {x i j} (ne : i ≠ j) (xi : x ∈ C i) : x ∉ C j := by
    rintro ⟨p, t, rfl⟩
    obtain ⟨p', t', e⟩ := xi
    obtain rfl := hx.closed.pt.injective e
    exact Set.disjoint_left.mp (hp.orchard.apart ne) t' t
  have cover {x} (h : x ∈ u.stroke.zeros) : ∃ i, x ∈ C i := by
    obtain ⟨p, rfl⟩ := hp.vertical h
    obtain ⟨i, t⟩ := Set.mem_iUnion.mp (hp.contains (a := p) h)
    exact ⟨i, p, t, rfl⟩

  have other i : IsClosed (u.stroke.zeros \ C i) := by
    have eq : u.stroke.zeros \ C i = u.stroke.zeros ∩ ⋃ j : {j // j ≠ i}, C j := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iUnion]
      refine ⟨fun ⟨h, n⟩ => ?_, fun ⟨h, ⟨j, t⟩⟩ => ⟨h, apart j.property t⟩⟩
      obtain ⟨j, t⟩ := cover h
      exact ⟨h, ⟨j, by rintro rfl; exact n t⟩, t⟩
    rw [eq]
    exact u.stroke.closed.inter (isClosed_iUnion_of_finite fun _ => cl _)
  choose w sup val using fun i => pick u hx.good (cl i) (st i) (other i)
  refine ⟨w, fun i => ⟨(w i).vertical hx, mono_orchard hp.orchard i, ?_⟩, fun a => ?_⟩
  · intro p h
    obtain ⟨y, t, e⟩ := sup i h
    obtain rfl := hx.closed.pt.injective e
    exact Set.mem_iUnion.mpr ⟨(), t⟩

  have miss (v : Fire X) (h : a.center ∉ v.stroke.zeros) : v.atTouch a = 0 :=
    le_antisymm (not_lt.mp ((v.through hx.good.toRegular a).not.mp h)) (v.nonneg a)
  by_cases h : ∃ i, a.center ∈ C i
  · obtain ⟨i, t⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact (val i a t).symm
    · exact fun j _ ne => miss _ (fun h => apart ne (sup j h) t)
  · rw [miss u (fun t => h (cover t))]
    exact (Finset.sum_eq_zero fun i _ => miss _ (fun t => h ⟨i, sup i t⟩)).symm

lemma scatter : SplitLaw S where
  split := by
    intro I _ O T X d hx b u hp
    exact split_aux hx (X.equivariant_spIncl.cart_of_level rfl) hp

end OAI.NumberTheory.Langlands.LatticeModifications.Canteen
