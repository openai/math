module

public import OAI.NumberTheory.RankCircuits.Collision.Fleet
public import OAI.NumberTheory.RankCircuits.Por.Grove
public import OAI.NumberTheory.RankCircuits.Lens.Stencil

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Assembly.Chart
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Square Window Por Collision

variable {D : Dial} (C : Chart D)

theorem exists_rise (a : D.Arc) : ∃ n : ℤ, C.rise a = std n := by
  let m : ℤ := ⌈C.start / C.mesh.d⌉
  suffices C.rise a = std m ∨ C.rise a = std (m-1) from
    this.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  have k : 0 ≤ C.mesh.left a ∧ C.mesh.left a ≤ std C.mesh.d := by
    trop [C.mesh.placement a,C.mesh.short]
  standardize with k
  have pos := C.mesh.hd
  suffices ∀ x : ℝ, 0 ≤ x ∧ x ≤ C.mesh.d →
      ⌈(C.start-x)/C.mesh.d⌉ = m ∨ ⌈(C.start-x)/C.mesh.d⌉ = m-1 from this _ k
  intro x hx
  have u : ⌈(C.start-x)/C.mesh.d⌉ ≤ m :=
    Int.ceil_mono (div_le_div_of_nonneg_right (by linarith) pos.le)
  have l : ⌈C.start/C.mesh.d - 1⌉ ≤ ⌈(C.start-x)/C.mesh.d⌉ := by
    apply Int.ceil_mono
    rw [div_sub_one pos.ne']; gcongr; exact hx.2
  rw [Int.ceil_sub_one] at l
  omega

open Classical in
def clipStamp (s : Stamp) (I : Band) : Stamp :=
  if h : I.b ≤ 2*I.a then ⟨I,s.t,s.t_pos,h⟩ else s

@[internal] def recrop (s : Slot) (I : HB) : Slot := ★(clipStamp s I)

lemma recrop_I (s I) (h : I ⊆ s.I) : (recrop s I).I = I := by
  have k : I.b ≤ 2*I.a := by trop [HB.subset.mp h]
  standardize with k; norm_num at k; rw [clipStamp,dite_eq_left k]
lemma recrop_t (s I) : (recrop s I).t = s.t := by standardize; unfold clipStamp; split <;> rfl
lemma recrop_sub (s I) (h : I ⊆ s.I) : (recrop s I).RadSub s :=
  by
    rw [Slot.RadSub, Slot.a, Slot.b, Slot.a, Slot.b, recrop_I _ _ h, recrop_t]
    exact ⟨(HB.subset.mp h).1,(HB.subset.mp h).2,rfl⟩


@[internal] def lowSlot (ε) (a : D.Arc) := recrop (C.q.slot ε) (C.low a)
@[internal] def highSlot (ε) (a : D.Arc) := recrop (C.r.slot ε) (C.high a)

variable {ε : ℝˢ} {a : D.Arc}

lemma low_sub (h : C.Hit a) : (C.lowSlot ε a).RadSub (C.q.slot ε) :=
  recrop_sub _ _ (C.low_subset _ _ h)

lemma high_sub (h : C.Hit a) : (C.highSlot ε a).RadSub (C.r.slot ε) :=
  recrop_sub _ _ (C.high_subset _ _ h)

lemma lowSlot_I (h : C.Hit a) : (C.lowSlot ε a).I = C.low a :=
  recrop_I _ _ (C.low_subset _ _ h)

lemma highSlot_I (h : C.Hit a) : (C.highSlot ε a).I = C.high a :=
  recrop_I _ _ (C.high_subset _ _ h)

abbrev grove (a : D.Arc) := canopy D C.p.1 a

private lemma rail_tag {q : Strip} {s : Slot} {n : ℤ}
    (h : s.I = C.mesh.rail a n) (t : s.t = (q.slot ε).t) (he : 0 < ε) :
    (C.grove a).Tag ε n s := by
  rw [Grove.Tag,Slot.a,Slot.b,h,t,q.slot_t he]
  unfold Mesh.rail Mesh.arc
  rw [fence.a C.mesh.short.1, fence.b C.mesh.short.1]
  have pp : hexp ((n:ℝˢ)*std C.mesh.d) = (C.grove a).p.num ^ n := by
    change hexp ((n:ℝˢ)*std (logp C.p.1)) = HPrime.num (std C.p.1) ^ n
    standardize
    have p : (0 : ℝ) < C.p.1.val := by exact_mod_cast C.p.1.property.pos
    rw [logp,← Real.log_zpow, Real.exp_log (zpow_pos p _)]
  rw [← pp]
  refine ⟨?_,?_,?_⟩
  · change hexp (_ + _) = hexp (C.mesh.left a) * _
    standardize; rw [Real.exp_add]
  · change hexp ((_ + _) + _) = hexp (C.mesh.left a + C.mesh.ℓ) * _
    rw [add_right_comm]
    standardize; rw [Real.exp_add]
  · have hp := q.amp_pos
    shadow_part ℝˢ at hp
    trop


theorem tags (he : 0 < ε) (h : C.Hit a) (n : ℤ) (hr : C.rise a = std n) :
    (C.grove a).Tag ε n (C.lowSlot ε a) ∧
    (C.grove a).Tag ε (n + ppow C.p) (C.highSlot ε a) :=
  ⟨rail_tag C ((C.lowSlot_I h).trans (C.rail a n hr).1) (recrop_t _ _) he,
   rail_tag C ((C.highSlot_I h).trans (C.rail a n hr).2) (recrop_t _ _) he⟩

end OAI.NumberTheory.RankCircuits.Assembly.Chart
