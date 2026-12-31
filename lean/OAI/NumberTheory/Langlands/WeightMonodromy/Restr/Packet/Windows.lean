module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Angles
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Strike
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Petals
import OAI.NumberTheory.Langlands.PhaseFold
import OAI.NumberTheory.Langlands.AR.Maps
import OAI.NumberTheory.Langlands.WeightMonodromy.Digits

/-!
# Reading clean and overlap tests in windows

Clean solar strips correspond exactly to disjointness in all windows.
When projecting to a different room and the kernel is clean against
one member, overlap area can only increase. We will use this to narrow
the width of a collision calculation without any new filler profiles.

We also give the entropy-side imprint and immediate consequences
of the canvas contact laws.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
open Chamber Real Set Fold Thick

namespace Chamber

variable {V : Type} {n : V → ℝ} {R : AR n} {d : R.Stationary} {v : V} {X Y : R.C}
variable (Q : R.Room d v X) {u w : Sb (R.gen X)}

lemma clean_iff :
    Clean Q.prism u w ↔ ∀ a b, R.sp v u a b ⊓ R.sp v w a b = ⊥ := by
  constructor
  · intro h a b
    rw [← le_bot_iff, ← Q.lift_le, Q.lift_inf, Q.lift_bot,
      ← Q.prism_strip, ← Q.prism_strip]
    rcases le_total a b with k|k
    · have e := shift_mono (h _ (sub_nonneg.mpr k)) (le_refl a)
      rwa [shift_inf, Q.prism.shift_strip, Q.prism.shift_strip, zero_add,
        sub_add_cancel] at e
    · rw [Q.prism.strip_le_case k]
      exact inf_le_left
  · intro h H _
    rw [Q.prism_strip, Q.prism_strip, ← Q.lift_inf, h, Q.lift_bot, shift_zero]

lemma window_area (u w : Sb (R.gen X)) (T) :
    area 0 (Q.prism.strip 0 T u ⊓ Q.prism.strip 0 T w) =
      rk (R.sp v u 0 T ⊓ R.sp v w 0 T) := by
  rw [Q.prism_strip, Q.prism_strip, ← Q.lift_inf, area, Q.rk_lift]
  simp

private lemma lost (h : R.Flat) (f : Mor X Y) (a b)
    (z : Sb (R.win v X a b)) :
    rk z = rk (((R.winAt v a b).map f).push z) ↔
      z ⊓ R.sp v (R.gen.map f).ker a b = ⊥ := by
  let g := (R.winAt v a b).map f
  have k : rk (g.push z) + rk (z ⊓ g.ker) = rk z := (len _).sb_push_add g z
  rw [(h.strict f).sp_ker, ← k, add_eq_left]
  constructor
  · intro e
    exact (eq_of_le_of_rk_ge bot_le (e.le.trans (rk_nonneg _))).symm
  · intro e; rw [e, Sb.rk_bot]

lemma area_le_push (h : R.Flat) (Q' : R.Room d v Y) (f : Mor X Y)
    (hk : Clean Q.prism u (R.gen.map f).ker)
    {u' w'} (hu : (R.gen.map f).push u ≤ u') (hw : (R.gen.map f).push w ≤ w') (T) :
    area 0 (Q.prism.strip 0 T u ⊓ Q.prism.strip 0 T w) ≤
      area 0 (Q'.prism.strip 0 T u' ⊓ Q'.prism.strip 0 T w') := by
  rw [window_area, window_area]
  let g := (R.winAt v 0 T).map f
  refine le_trans ?_ (rk_mono (le_inf
    ((g.push_mono (inf_le_left (b := R.sp v w 0 T))).trans (R.sp_naturalAt v f hu 0 T))
    ((g.push_mono inf_le_right).trans (R.sp_naturalAt v f hw 0 T))))
  apply le_of_eq
  refine (lost h f _ _ _).mpr (le_bot_iff.mp ?_)
  exact (inf_le_inf inf_le_left le_rfl).trans_eq ((clean_iff Q).mp hk 0 T)

end Chamber

namespace Press

variable {K P : GField} {r : Request K P} (s : Press r)

def imprint (D v) :
    Imprint K.G (Sb (s.R.gen (s.tile D))) (0 : s.rooms v (s.tile D)) where
  prism := s.prism D v
  mark := s.ink.mark D

namespace Law

variable {s} (h : s.Law) {D : ℝ} {v : FinPlace P} {x y : StepProfile K.G}
include h

lemma clean_apart (hx : (r.phase v).cost (x ⊔ y) ≤ D) (ha : (r.phase v).Apart x y) :
    Clean (s.prism D v) (s.ink.mark D x) (s.ink.mark D y) := by
  have hp := (r.label_valid v).L_pos
  apply (clean_iff _).mpr
  intro a b
  rw [h.sp_mark (((r.phase v).cost_mono hp le_sup_left).trans hx),
    h.sp_mark (((r.phase v).cost_mono hp le_sup_right).trans hx)]
  exact (h.contact v).apart (by rwa [h.phase]) (by rwa [h.phase]) a b

lemma clean_away {δ : Digits} (hδ : 0 ≤ δ) (hv : δ v.p = 0)
    (hx : (r.phase v).cost x + δ.total ≤ D) :
    Clean (s.prism D v) (s.ink.mark D x) (s.desk.digits K r.anchor D δ) := by
  let U := D - δ.total
  have he : U + δ.total = D := sub_add_cancel ..
  have h₀ : (r.phase v).cost x ≤ U := le_sub_iff_add_le.mpr hx
  have hcut : Desk.Cut D U δ :=
    ⟨((r.phase v).cost_nonneg (r.label_valid v).L_pos x).trans h₀, hδ, he.le⟩
  have h₁ := h₀.trans hcut.le_width
  apply (clean_iff _).mpr
  intro a b
  rw [← (h.desk.digits K r.anchor).proj_ker hcut he]
  apply (Chamber.lost h.flat _ _ _ _).mp
  rw [s.R.rk_sp, h.rk_mark h₁, h.sp_mark h₁, AR.winAt_map,
    (h.contact v).away hcut hv (by rwa [h.phase]), ← h.sp_mark h₀,
    s.R.rk_sp, h.rk_mark h₀]

lemma collision {l j b c} (hk : (r.phase v).Cluster l j b c x y)
    (he : (r.phase v).Exact j c x y)
    (hx : (r.phase v).cost x ≤ D) (hy : (r.phase v).cost y ≤ D) (p q : ℝ) :
    ((s.imprint D v).wing x p).Overlap ((s.imprint D v).wing y q) 0 (b*c*x.cost) := by
  intro t ht T _
  change area 0 ((s.prism D v).strip 0 T (s.ink.mark D (x.scale t)) ⊓
    (s.prism D v).strip 0 T (s.ink.mark D (y.scale (1-t)))) ≤ _
  rw [window_area, h.sp_mark (r.scale_fits v hx ht.2),
    h.sp_mark (r.scale_fits v hy (sub_le_self 1 ht.1))]
  exact (h.contact v).deficit (l := l) (j := j)
    (by rwa [h.phase]) (by rwa [h.phase]) (by rwa [h.phase]) (by rwa [h.phase])
    ht 0 T

end Law
end Press
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
