module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Toll
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterSlot

/-! # Cheap slot comparison (adapted from `TesterSlot`) -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

open DG Filter Program
open scoped Topology

variable {cheap : Addr I → Prop} {x : Word e} {p q : e.Packet}

lemma Comparing.edge (h : Comparing (Course.full e) p q) (P : cheap (addr p)) (Q : cheap (addr q))
    (l : e.program.test.label p = e.program.test.label q) (s : rk p = rk q) :
    SwitchPath e cheap p q := by
  obtain ⟨_,g⟩ := h
  exact .edge p q P Q l s _ g

namespace Slot

lemma footprint (h : Slot x p) : In e.st (addr p) x.text := by
  filter_upwards [h.grade] with i w
  refine Batch.use_subset _ _ fun j => ?_
  rw [word_of (w j).symm]

variable [RoofLaw] (z : Subsidy e cheap) (X : cheap x.text) (b : e.Basic)
include z X b

lemma pay_le (h : Slot x p) (k : Slot x q) (w : rk p = rk q) (l : wt p ≤ wt q) :
    SwitchPath e cheap p q := by
  have t : Tendsto (fun i => wt q i - wt p i) e.st.U.f (𝓝 0) := by
    simpa only [w,sub_self] using (wt_tends q).sub (wt_tends p)
  obtain ⟨r,j,u,s,_⟩ := single x _ (fun i => sub_nonneg.mpr (l i)) t

  have d := h.tag.trans j.tag.symm
  have eq : wt (plus d) = wt q := by
    funext i; rw [wt_plus, congrFun u i, add_sub_cancel]
  let c := Course.full e
  have a : c.Basics True := Course.basics_full _
  have i : Comparing c p (plus d) :=
    ⟨_,Plus.iso_inl d b (gen c) (zero_rank a r s)⟩
  have cmp := i.trans (.ofIso (of_weight b (h.sum j) k eq).some)
  exact cmp.edge (z.sub X h.footprint) (z.sub X k.footprint)
    (congrArg e.head.lab (h.tag.trans k.tag.symm)) w

lemma pay_rank (h : Slot x p) (k : Slot x q) (w : rk p = rk q) :
    SwitchPath e cheap p q := by
  have t : Tendsto (fun i => max (wt p i) (wt q i)) e.st.U.f (𝓝 (rk q)) := by
    simpa only [w,max_self] using (wt_tends p).max (wt_tends q)
  obtain ⟨r,j,u,s,_⟩ := single x _ (fun i => le_max_of_le_left (wt_nonneg p i)) t
  exact (pay_le z X b h j (w.trans s.symm) (by rw [u]; intro i; exact le_max_left ..)).trans
    (pay_le z X b k j s.symm (by rw [u]; intro i; exact le_max_right ..)).symm

end Slot

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
