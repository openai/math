module

public import OAI.NumberTheory.ShaFiniteness.Chi.Pair
public import OAI.NumberTheory.ShaFiniteness.Activation.Dawn
public import OAI.NumberTheory.ShaFiniteness.Activation.Interest
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Action
import OAI.NumberTheory.ShaFiniteness.FS.Exact

/-!
# Old-window overlap rebate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open scoped BigOperators

namespace WC.Bundle

lemma rebate_patch {D : Script} {W : WC D.wt} [W.Sound] (A : W.Bundle)
    {X Y : A.obj.Cut} (h : IsCompl X Y) (hx : 0 ≤ A.deg X) (hy : 0 ≤ A.deg Y)
    (p : Nat.Primes) (t : ℝ) :
    (𝔼 w : FinEmb D.K p, gap ⊤ (A.trace ⟨_,w⟩ t X ⊔ A.trace ⟨_,w⟩ t Y)) ≤ A.mass := by
  have H := Sound.rebate A.integral_id X Y (D.patch {p})
    (fun v => gap ⊤ (A.trace v t X ⊔ A.trace v t Y)) (fun v _ => by
      refine ⟨_,t,A.spec_id v, ?_⟩
      simp [Spec.defect, A.bar_id, h.sup_eq_top, gap])
  simp only [D.patch_sum, Finset.sum_singleton, Stage.Obj.Hom.id_comap, Stage.Obj.Hom.id_map,
    h.inf_eq_bot, h.sup_eq_top, Sound.deg_bot, deg_top, zero_add, WithBot.coe_zero, add_zero] at H
  exact WithBot.coe_le_coe.mp ((le_add_of_nonneg_left (add_nonneg hx hy)).trans H)

end WC.Bundle



namespace Chi
variable {X Y : Type 1} [Flags X] [Flags Y]

lemma len_sum {A B : Obj X} (h : IsCompl A B) :
    len A + len B = rate X := by
  rw [← len_val, h.inf_eq_bot, h.sup_eq_top, len_bot, zero_add, len_top, total_obj]

lemma len_sum_through {c : ℝ} {r : Obj X → Obj Y} (hr : Grade c r)
    {A B : Obj X} (h : IsCompl A B) :
    len (r A) + len (r B) = rate Y := by
  rw [hr.len_eq, hr.len_eq, ← mul_add, len_sum h, hr.rate_eq]

lemma gap_eq_overlap {c : ℝ} {r : Obj X → Obj Y} (hr : Grade c r)
    {A B : Obj X} (h : IsCompl A B) :
    gap ⊤ (r A ⊔ r B) = len (r A ⊓ r B) := by
  rw [gap, top_inf_eq, len_top, total_obj, ← len_sum_through hr h, ← len_val,
    add_sub_cancel_right]

end Chi

namespace Activation.Scene
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)

open MeasureTheory

abbrev initial := c.P.can (actSlot c.q).width

lemma solvent {X : c.S.states} (hx : c.S.Cheap X) :
    0 ≤ c.initial.deg (c.S.realize c.slot X) := by
  have h := c.S.valid_nil.deg hx.nice.toFine c.slot
  rw [c.S.tape.deg_nil, hx.raw.ht, neg_zero, mul_zero, WithBot.coe_zero] at h
  exact h

namespace Duo
variable {c} (m : c.Duo) {r : ℝ} (hr : 0 ≤ r) (w : FinEmb d.K d.arena.p)

/-- Colength on the old bar, measured on the fixed pair of cuts. -/
def col (t : ℝ) : ℝ := gap ⊤ ((c.dawn w hr).trace (cut m.src t) ⊔
  (c.dawn w hr).trace (cut m.dst (-t)))

lemma col_nonneg (t) : 0 ≤ m.col hr w t := gap_nonneg ..


lemma col_int : IntegrableOn (m.col hr w) (band u) := by
  let e := c.dawn w hr
  refine (gap_cadd_clip (e.iris m.src) (e.iris m.dst) (scope_pos u).le).1.congr_fun
    (fun t _ => ?_) measurableSet_Icc
  dsimp only
  rw [e.cut_iris, e.cut_iris]
  exact (Chi.gap_eq_overlap (Y := F e.bar.Cut) e.grade (m.source.compl t)).symm

lemma col_ave (t) :
    (𝔼 w, m.col hr w t) ≤ c.initial.mass := by
  refine c.initial.rebate_patch (m.source.compl t) ?_ ?_ d.arena.p r
  · rw [src, showFlag, (c.S.embed_realize _).toPush.cut_push]
    exact c.solvent (c.cheap_marker _ t)
  · rw [dst, showFlag, (c.S.embed_realize _).toPush.cut_push]
    exact c.solvent (m.cheapNeg _)

lemma col_dest (t) :
    gap ⊤ ((c.dawn w hr).trace (cut (m.fst w) t) ⊔
      (c.dawn w hr).trace (cut (m.snd w) (-t))) = m.col hr w t := by
  let e := c.dawn w hr
  have h : ∀ σ, m.g w σ ∈ e.safe := fun _ => trivial
  rw [← e.cut_iris, ← e.cut_iris, fst, snd, e.iris_route h, e.iris_route h, cut_warpIso,
      cut_warpIso, e.cut_iris, e.cut_iris]
  let j := warpIso (e.see (d.script.gates (m.g w)))
  have h := j.embed
  rw [← h.sup, ← h.top, h.gap_eq, one_mul]
  rfl


lemma leak_ave (low : c.initial.mass ≤ scale c.q * u.L ^ 4) :
    (𝔼 w, u.L * leak u (m.col hr w)) ≤ scale c.q * u.X ^ 10 := by
  simp only [Finset.expect_eq_sum_div_card, ← Finset.mul_sum, mul_div_assoc, leak,
    ← integral_finsetSum _ (fun w _ => m.col_int hr w), ← integral_div]
  refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((integrable_finsetSum _ (fun w _ => m.col_int hr w)).div_const _)
    (integrable_const (scale c.q * u.L ^ 4)) measurableSet_Icc ?_)
      u.L_pos.le).trans ?_
  · intro t _
    simpa [Finset.expect_eq_sum_div_card] using (m.col_ave hr t).trans low

  · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
    money

end Duo
end Activation.Scene
end OAI.NumberTheory.ShaFiniteness
