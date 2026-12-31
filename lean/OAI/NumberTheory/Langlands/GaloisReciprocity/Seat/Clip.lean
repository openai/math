module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Hall
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Extend
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Clipping a specialized read by a pane

At an evaluation this is specializing the location-masked read.
In fact this holds at any mask whose two specialized pieces are disjoint.
These lemmas do not rely on existence of panes, and will also be used
to *prove* the pane law about zoned cuts.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Seat R K}
variable [Arith.EvalRank]
variable {C : R.Bundle} {w : ℝ} {p : Nat.Primes} {a b : ℝ}
variable {e : S.P.Eval p}

namespace Station

/-- A pair of specialized cuts sum directly at an evaluation. -/
@[expose] def Cold (S : Seat R K) (C : R.Bundle) (w : ℝ) (p : Nat.Primes) (a b : ℝ)
    (e : S.P.Eval p) (u v : S.Ecut C w) : Prop :=
  e.elength (S.sp C w p a b u ⊓ S.sp C w p a b v) ≤ 0

variable (s : S.Station p)
include s

omit s [Arith.EvalRank] in
theorem Cold.symm {u v} (h : Cold S C w p a b e u v) :
    Cold S C w p a b e v u := by
  rw [Cold, inf_comm]
  exact h

omit [Arith.EvalRank] in
theorem cold_mono {u v y z} (h : Cold S C w p a b e u v)
    (hy : y ≤ u) (hz : z ≤ v) : Cold S C w p a b e y z :=
  (e.elength_mono (inf_le_inf (s.sp_mono _ _ _ _ hy) (s.sp_mono _ _ _ _ hz))).trans h

theorem sp_sup_cold {u v} (h : Cold S C w p a b e u v) :
    e.eeq (S.sp C w p a b (u ⊔ v)) (S.sp C w p a b u ⊔ S.sp C w p a b v) := by
  refine Arith.Place.Eval.eeq.symm ((e.ele_of_le (sup_le (s.sp_mono _ _ _ _ le_sup_left)
    (s.sp_mono _ _ _ _ le_sup_right))).antisymm ?_)
  have k := e.elength_mod (S.sp C w p a b u) (S.sp C w p a b v)
  have r : rk (u ⊔ v) ≤ rk u + rk v := by
    rw [← rk_sup_add_rk_inf]
    exact le_add_of_nonneg_right ((rk_emit_bot _).symm.trans_le (rk_mono bot_le))
  rw [s.elength_sp, s.elength_sp] at k
  rw [s.elength_sp]
  refine (mul_le_mul_of_nonneg_left r (show 0 ≤ Arith.width a b from le_max_right ..)).trans ?_
  rw [mul_add, ← k]
  exact add_le_of_nonpos_right h

theorem sp_clip {u v x} (h : Cold S C w p a b e u v) (hx : Halves x u v) :
    e.eeq (S.sp C w p a b x ⊓ S.sp C w p a b u) (S.sp C w p a b (x ⊓ u)) := by
  conv_lhs => lhs; rhs; rw [← hx]
  refine ((s.sp_sup_cold (s.cold_mono h inf_le_right inf_le_right)).inf
    (e.eeq_refl _)).trans ?_
  rw [sup_inf_assoc_of_le _ (s.sp_mono _ _ _ _ inf_le_right)]
  conv_rhs => rw [← sup_bot_eq (S.sp C w p a b (x ⊓ u))]
  refine (e.eeq_refl _).sup (Arith.Place.Eval.eeq.symm ((e.ele_of_le bot_le).antisymm ?_))
  rw [e.elength_bot]
  exact s.cold_mono h.symm inf_le_right le_rfl

theorem sp_halves {u v x} (h : Cold S C w p a b e u v) (hx : Halves x u v) :
    e.eeq ((S.sp C w p a b x ⊓ S.sp C w p a b u) ⊔
      (S.sp C w p a b x ⊓ S.sp C w p a b v)) (S.sp C w p a b x) := by
  refine ((s.sp_clip h hx).sup (s.sp_clip h.symm hx.symm)).trans ?_
  conv_rhs => rhs; rw [← hx]
  exact (s.sp_sup_cold (s.cold_mono h inf_le_right inf_le_right)).symm

end Station

variable {F : Profile K.G} {x : S.Ecut C w} {M : S.Mask p}

/-- If cuts realizing all panes exist, splitting follows. -/
theorem Laws.zone (s : S.Laws) (hp : p ∈ S.m.retained) (hw : F.mass ≤ w)
    (pane : ∀ M (hm : S.Orbital p M) (e : S.P.Eval p),
      e.eeq (S.pane C w p a b F M) (S.aper C w p a b (F.restrict (hm.measurable e))))
    (hx : S.Split C F w x) : S.Zoned C w p a b F (S.sp C w p a b x) := by
  have t := s.station hp
  refine ⟨t.sp_mono _ _ _ _ (s.le_of_split (F.mass_nonneg.trans hw) hx), fun M hm =>
    (S.P.place p).eq_of_eeq fun e =>
      (((e.eeq_refl _).inf (pane M hm e)).sup
        ((e.eeq_refl _).inf (pane _ hm.compl e))).trans ?_⟩
  exact t.sp_halves (s.off_mask hp hw hm C a b e) (hx.halves _)

namespace Hall

variable (h : S.Hall p w F)
include h

theorem clip_sp (hx : S.Split C F w x) (hm : S.Orbital p M) (e : S.P.Eval p) :
    e.eeq (S.sp C w p a b x ⊓ S.pane C w p a b F M)
      (S.sp C w p a b (x ⊓ S.slot C w (F.restrict (hm.measurable e)))) :=
  ((e.eeq_refl _).inf (h.pane_spec C a b hm e)).trans
    (h.stop.sp_clip (h.off_mask h.hp h.broad hm C a b e) (hx.halves _))

theorem clip_sp_le (hx : S.Split C F w x) (hm : S.Orbital p M)
    {d : Set K.Z} (hd : MeasurableSet d)
    (inclusion : ∀ e, ∀ᵐ z ∂K.κ, F z ≠ 0 → z ∈ M e → z ∈ d) :
    S.sp C w p a b x ⊓ S.pane C w p a b F M ≤
      S.sp C w p a b (x ⊓ S.slot C w (F.restrict hd)) := by
  refine (S.P.place p).le_of_ele fun e =>
    (h.clip_sp hx hm e).1.trans (e.ele_of_le (h.stop.sp_mono _ _ _ _
      (inf_le_inf le_rfl (h.slot_mono C h.nonneg ?_))))
  filter_upwards [inclusion e] with z inc
  by_cases hz : F z = 0
  · by_cases hm : z ∈ M e <;> by_cases hd : z ∈ d <;> simp [hm, hd, hz]
  · by_cases hm : z ∈ M e
    · simp [hm, inc hz hm]
    · by_cases hd : z ∈ d <;> simp [hm,hd]

theorem clip_sp_crop (hx : S.Split C F w x) (hm : S.Orbital p M)
    {d : Set K.Z} (hd : MeasurableSet d)
    (inclusion : ∀ e, ∀ᵐ z ∂K.κ, F z ≠ 0 → z ∈ M e → z ∈ d) :
    S.sp C w p a b (x ⊓ S.slot C w (F.restrict hd)) ⊓ S.pane C w p a b F M =
      S.sp C w p a b x ⊓ S.pane C w p a b F M :=
  (inf_le_inf (h.stop.sp_mono _ _ _ _ inf_le_left) le_rfl).antisymm
    (le_inf (h.clip_sp_le hx hm hd inclusion) inf_le_right)

theorem pane_le_mask (hm : S.Orbital p M)
    {d : Set K.Z} (hd : MeasurableSet d)
    (inclusion : ∀ e, ∀ᵐ z ∂K.κ, F z ≠ 0 → z ∈ M e → z ∈ d) :
    S.pane C w p a b F M ≤ S.aper C w p a b (F.restrict hd) :=
  (le_inf (h.pane_le C a b hm) le_rfl).trans
    ((h.clip_sp_le (h.split_slot h.nonneg F) hm hd inclusion).trans
      (h.stop.sp_mono _ _ _ _ inf_le_right))

end Hall
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
