module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Imprint
import OAI.NumberTheory.Langlands.BandMeasure
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Direct splitting of imprint points

On a clean split, panels (strips and bends) lie in the join of two
disjoint summands and split accordingly; thus even the intersection
area is additive.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber

open Real Set

section

variable {X : Type} [Lattice X] [Ranked X] {o : X}

def area (o z : X) := rk z - rk o

lemma area_mono (o : X) : Monotone (area o) :=
  fun _ _ h => sub_le_sub (rk_mono h) le_rfl

lemma area_mod (o x y : X) :
    area o (x ⊔ y) + area o (x ⊓ y) = area o x + area o y := by
  unfold area
  linarith only [rk_sup_add_rk_inf x y]

lemma add_area {x y : X} (h : x ⊓ y = o) : area o (x ⊔ y) = area o x + area o y := by
  rw [← area_mod, h, show area o o = 0 from sub_self _, add_zero]

lemma is_join {x y z : X} (h : x ⊓ y ≤ o) (hx : x ≤ z) (hy : y ≤ z)
    (ha : area o z ≤ area o x + area o y) :
    z = x ⊔ y := by
  refine (eq_of_le_of_rk_ge (sup_le hx hy) ?_).symm
  unfold area at ha
  linarith only [rk_sup_add_rk_inf x y, rk_mono h, ha]

private lemma cross_area {a b c d : X} (ha : o ≤ a) (hb : o ≤ b)
    (hc : o ≤ c) (hd : o ≤ d) (h : (a ⊔ c) ⊓ (b ⊔ d) ≤ o) :
    area o ((a ⊔ b) ⊓ (c ⊔ d)) = area o (a ⊓ c) + area o (b ⊓ d) := by
  have h₁ : a ⊓ b = o := le_antisymm
    ((inf_le_inf le_sup_left le_sup_left).trans h) (le_inf ha hb)
  have h₂ : c ⊓ d = o := le_antisymm
    ((inf_le_inf le_sup_right le_sup_right).trans h) (le_inf hc hd)
  have h₃ := le_antisymm h (le_inf (le_sup_of_le_left ha) (le_sup_of_le_left hb))
  have e := area_mod o (a ⊔ b) (c ⊔ d)
  rw [sup_sup_sup_comm, add_area h₃, add_area h₁, add_area h₂] at e
  linarith only [e, area_mod o a c, area_mod o b d]

end

variable {G L X : Type} [Lattice X] [Ranked X] [BT X] {o : X}
variable [CompleteLattice L] [Ranked L]

section

variable [CutOK L] [RankCC X]

lemma send_join {R : Prism L o} {f g : Score L} {x y z}
    (hx : R.Sends f x) (hy : R.Sends g y) (hz : R.Sends (f ⊔ g) z)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (h : x ⊓ y ≤ o) :
    z = x ⊔ y := by
  refine is_join h (hx.mono hz le_sup_left) (hy.mono hz le_sup_right) ?_
  unfold area
  rw [hx.rk_sub, hy.rk_sub, hz.rk_sub, ← Score.mean_add hx.l2.l1 hy.l2.l1]
  exact Score.mean_monotone hz.l2.l1 (hx.l2.l1.add hy.l2.l1)
    (sup_le (le_add_of_nonneg_right hg) (le_add_of_nonneg_left hf))

lemma needle_inside (R : Prism L o) {p m T H} (hp : IsRamp p m)
    (hT : 0 ≤ T) (hH : T ≤ H) :
    R.needle p T ≤ R.strip 0 H (p 1) := by
  apply R.needle_min hp hT
  intro t ht
  have k := (mul_le_of_le_one_right hT (sub_le_self 1 ht.1)).trans hH
  exact (R.strip_mono_right _ k _).trans
    (R.strip_mono _ _ (hp.mono ht ⟨zero_le_one, le_rfl⟩ ht.2))

end

namespace Imprint

lemma floor (R : Imprint G L o) (x H) : o ≤ R.rect x H := by
  simpa only [rect, shift_zero] using R.prism.le_strip 0 H (R.mark x)

namespace Good

variable {P : PhaseData G} {B : ℝ} {x y : StepProfile G} {a b t H p M : ℝ}
variable {R : Imprint G L o} (h : R.Good P B)
include h

lemma rect_le (hy : Fits P B y) (he : x ≤ y) (H) : R.rect x H ≤ R.rect y H :=
  R.prism.strip_mono _ _ (h.mono hy he)

lemma prefix_le (hx : Fits P B x) (ht : t ≤ 1) (H) :
    R.rect (x.scale t) H ≤ R.rect x H :=
  h.rect_le hx (scale_le _ ht) H

lemma area_rect (hx : Fits P B x) (hH : 0 ≤ H) : area o (R.rect x H) = H * x.mass := by
  rw [area, rect, R.prism.rk_strip hH, shift_zero, h.size hx, sub_zero, add_sub_cancel_left]

lemma area_prefix (hx : Fits P B x) (ht : t ∈ Icc (0 : ℝ) 1) (hH : 0 ≤ H) :
    area o (R.rect (x.scale t) H) = H * (t * x.mass) := by
  rw [h.area_rect (hx.mono (scale_le _ ht.2)) hH, StepProfile.mass_scale, max_eq_left ht.1]

lemma prefix_join [Finite G] (hx : Fits P B (x ⊔ y)) (hd : Disjoint x y)
    (ha : P.Apart x y) (ht : t ∈ Icc (0 : ℝ) 1)
    (hH : 0 ≤ H) :
    R.rect ((x ⊔ y).scale t) H = R.rect (x.scale t) H ⊔ R.rect (y.scale t) H := by
  have hu := hx.mono (scale_le _ ht.2)
  have hl := hx.mono le_sup_left
  have hr := hx.mono le_sup_right
  refine is_join (o := o) ?_
    (h.rect_le hu (StepProfile.scale_mono le_sup_left le_rfl) _)
    (h.rect_le hu (StepProfile.scale_mono le_sup_right le_rfl) _) ?_
  · exact (inf_le_inf (h.prefix_le hl ht.2 H) (h.prefix_le hr ht.2 H)).trans (h.apart hx ha hH)
  · rw [h.area_prefix hx ht hH, h.area_prefix hl ht hH, h.area_prefix hr ht hH,
      StepProfile.mass_sup hd, mul_add, mul_add]

variable [CutOK L] [RankCC X] (hp : 0 ≤ p) (hM : 0 ≤ M)
include hp hM

lemma bend_inside (hx : Fits P B x) (hs : x.support ≤ Band.Ico a b)
    (hH : rate p M b ≤ H) :
    R.bend x p M ≤ R.rect x H := by
  refine (h.bend_upper hp hM hx hs).trans ?_
  have e : R.stroke x 1 = R.mark x := by rw [stroke, StepProfile.scale_one]
  rw [rect, ← e]
  exact needle_inside _ (h.ramp hx) (rate_nonneg hp hM b) hH

lemma bend_join (hx : Fits P B (x ⊔ y)) (ha : P.Apart x y) :
    R.bend (x ⊔ y) p M = R.bend x p M ⊔ R.bend y p M := by
  have hl := hx.mono le_sup_left
  have hr := hx.mono le_sup_right
  have hz := h.sends hp hM hx
  rw [h.curve_join hp hM hx] at hz
  refine send_join (h.sends hp hM hl) (h.sends hp hM hr) hz
    (h.curve_nonneg hp hM hl) (h.curve_nonneg hp hM hr) ?_
  obtain ⟨l, hs⟩ := hx.interval
  rw [StepProfile.support_sup, sup_le_iff] at hs
  exact (inf_le_inf (h.bend_inside hp hM hl hs.1 le_rfl)
    (h.bend_inside hp hM hr hs.2 le_rfl)).trans (h.apart hx ha (rate_nonneg hp hM _))

lemma area_join [Finite G] (hx : Fits P B (x ⊔ y))
    (hs : (x ⊔ y).support ≤ Band.Ico a b)
    (hd : Disjoint x y) (ha : P.Apart x y)
    (ht : t ∈ Icc (0 : ℝ) 1) (hH : rate p M b ≤ H) :
    area o (R.bend (x ⊔ y) p M ⊓ R.rect ((x ⊔ y).scale t) H) =
      area o (R.bend x p M ⊓ R.rect (x.scale t) H) +
      area o (R.bend y p M ⊓ R.rect (y.scale t) H) := by
  have hl := hx.mono le_sup_left
  have hr := hx.mono le_sup_right
  have h₀ := (rate_nonneg hp hM b).trans hH
  rw [StepProfile.support_sup, sup_le_iff] at hs
  rw [h.bend_join hp hM hx ha, h.prefix_join hx hd ha ht h₀]
  apply cross_area (h.bend_floor hp hM hl) (h.bend_floor hp hM hr) (R.floor ..) (R.floor ..)
  exact (inf_le_inf
    (sup_le (h.bend_inside hp hM hl hs.1 hH) (h.prefix_le hl ht.2 H))
    (sup_le (h.bend_inside hp hM hr hs.2 hH) (h.prefix_le hr ht.2 H))).trans (h.apart hx ha h₀)

end Good
end Imprint

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber
