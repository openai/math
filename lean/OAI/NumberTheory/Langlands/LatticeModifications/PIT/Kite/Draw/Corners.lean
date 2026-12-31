module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw.Axis
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ghost
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-! The three corners of a kite. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw

open Supply Filter Sack Spoke
open scoped Topology

variable {I : Type} {M : Machine I} (s : Station I)
  (b : I → Bank) (a : Stamp M)
  (Z : ∀ i, Fin (b i).n → M.N i)

@[instance_reducible]
def center : Sack M where
  box i := core _ (b i) (Z i)
  year := 0
  mark i := (b i).mark

@[instance_reducible]
def edge : Sack M :=
  uniform (fun i => wing _ (b i) (a.mark i) (a.aux i)) 0 a.mark

@[instance_reducible]
def shadow : Sack M where
  box i := ghost _ (b i) (a.mark i) (s.s i) (a.aux i)
  year := 0
  mark i j := (b i).mark ((Splice.number _).symm j).1

variable {s b a Z} {t : ℝ} {p : Lamps M}
  {Y : I → Tokens}

private def Simple (b : I → Bank) (d : Sack M) :=
  d.year = 0 ∧ ∀ i j, ((d.box i).term j).g = deg (d.mark i j).word ∧
    ∃ l, d.mark i j = (b i).mark l

variable {d : Sack M}

private theorem Simple.subset (h : Simple b d) (i j) :
    (d.mark i j).word ⊆ lot b i := by
  obtain ⟨l,e⟩ := (h.2 i j).2
  rw [e]
  exact (b i).subset _

private theorem Simple.use (h : Simple b d) (i) :
    d.box.use i ⊆ lot b i :=
  d.box.use_subset i fun j => by simpa [word,(h.2 i j).1] using h.subset i j

private theorem Simple.sailed (h : Simple b d)
    (u : Axis s b) (pad : 0 ≤ s.pad)
    (g : Tendsto (d.mass s) s.U.f (𝓝 t)) : d.Sailed s 0 t where
  near := h.1.symm ▸ Near.from_approach (.const s.F.supports_zero) pad
  allowed := u.allowed.mono (.of_forall h.use)
  spare := u.spare.mono (.of_forall h.use)
  term := by
    filter_upwards [u.stamp] with i k
    intro j
    obtain ⟨r,l,e⟩ := h.2 i j
    dsimp only [word]
    rw [r,undeg_deg,e,h.1]
    exact ⟨rfl,Marker.width _,Kit.marked_word _ _,k⟩
  converges := g

private theorem Simple.fit (h : Simple b d) (z : s.Before Y (lot b)) :
    d.Fit s Y :=
  z.mono fun i k => ⟨k.disjoint.symm.mono_left (h.use i), fun _ => k.mono (by rfl) (h.subset ..)⟩

private theorem simple_center : Simple b (center b Z) := ⟨rfl, fun _ _ => ⟨rfl,_,rfl⟩⟩
private theorem simple_shadow : Simple b (shadow s b a) := ⟨rfl, fun _ _ => ⟨rfl,_,rfl⟩⟩

theorem Ahead.center (h : Ahead s b a Y) :
    (Draw.center b Z).Fit s Y := simple_center.fit h.1

theorem Ahead.shadow (h : Ahead s b a Y) :
    (Draw.shadow s b a).Fit s Y := simple_shadow.fit h.1

private theorem use_edge : (edge b a).box.use = front b a :=
  Batch.use_word _ a.aux

theorem Ahead.stamp (h : Ahead s b a Y) : a.sack.Fit s Y := by
  filter_upwards [h.2] with i k
  exact ⟨by simpa [Stamp.sack,uniform,Stamp.batch] using k.disjoint.symm, fun _ => k⟩

theorem Ahead.edge (h : Ahead s b a Y) : (Draw.edge b a).Fit s Y := by
  filter_upwards [h.2,h.1] with i k l
  rw [use_edge]
  exact ⟨(k.union_right l).disjoint.symm, fun _ => k⟩

theorem Spoke.edge_sailed (u : Spoke s b a t) (pad : 0 ≤ s.pad) :
    (edge b a).Sailed s 0 t where
  near := (u.ticket.sailed pad).near
  allowed := use_edge.symm ▸ u.front_allowed
  spare := use_edge.symm ▸ u.front_spare
  term := by
    filter_upwards [u.ticket.mark,u.front_width,u.test le_rfl] with i k w e
    intro j
    dsimp only [edge,uniform,wing,Pkt.single,word]
    rw [undeg_deg]
    exact ⟨rfl,w,e.marked,k⟩
  converges := (u.ticket.sailed pad).converges

private theorem retained_blank (v : Scale) {b : Bank} {m : Marker}
    (h : m.slots = ∅) (k : b.template.slots = ∅) (g : b.n = 1) :
    retained v b m = 1 := by
  have u : v.unit m = 1 := by simp [Scale.unit,marker_blank h]
  have w (j) : v.unit (b.mark j) = 1 := by
    simp [Scale.unit,marker_blank (m := b.mark j) k]
  have c (j) : b.copies v m j = 1 := by simp [Bank.copies,u,w,g]
  simp [retained,c,u,w,g]

private theorem Spoke.retain (u : Spoke s b a t) (hp : Aboard s p) :
    Tendsto (fun i => retained (s.s i) (b i) (a.mark i)) s.U.f (𝓝 1) := by
  by_cases k : s.F.Nonempty
  · obtain ⟨_,pos⟩ := hp.positive
    apply Metric.tendsto_nhds.mpr
    intro ε h
    obtain ⟨_,_,_,check⟩ := pos.checks 0 _ _ (half_pos h) zero_lt_one
    filter_upwards [check,u.test le_rfl,u.fits,u.positive] with i c t f n
    rw [Real.dist_eq]
    exact ((clipped _ _ _ n).trans (c.ratio t k _ f)).trans_lt (half_lt_self h)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [u.ticket.mark,u.stamp,u.empty k] with i a b n
    exact (retained_blank _ (a.1.trans (slots_blank k)) (b.1.trans (slots_blank k)) n).symm

theorem Spoke.shadow_sailed (u : Spoke s b a t) (hp : Aboard s p) :
    (shadow s b a).Sailed s 0 t := by
  apply simple_shadow.sailed u.toAxis hp.pad
  have h := u.ticket.tends.mul (u.retain hp)
  rw [mul_one] at h
  refine h.congr' (.of_forall fun i => ?_)
  exact (ghost_mass (s.s i) (b i) (a.mark i) (Splice.number _).symm
    ((M.bench i).rank (a.aux i))).symm

theorem center_sailed {c : Stamp M}
    (u : Spoke s b a t) (v : Spoke s b c t) (pad : 0 ≤ s.pad)
    (hz : ∀ᶠ i in s.U.f, ∀ j, (M.bench i).rank (Z i j) =
      goal _ (b i) (a.mark i) (c.mark i) (s.s i) (a.aux i) (c.aux i) j) :
    (center b Z).Sailed s 0 t := by
  apply simple_center.sailed u.toAxis pad
  have h := u.ticket.tends.max v.ticket.tends
  rw [sup_idem] at h
  apply h.congr'
  filter_upwards [hz,u.positive] with i r n
  let z := target _ (a.mark i) (c.mark i) (s.s i) (a.aux i) (c.aux i)
  have w : 0 ≤ z :=
    (mul_nonneg (Scale.unit_pos ..).le (Bench.rank_nonneg ..)).trans le_sup_left
  refine (core_mass (M.bench i) (s.s i) (b i) w n).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [center,core]
  rw [r,rank_core _ _ _ w]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw
