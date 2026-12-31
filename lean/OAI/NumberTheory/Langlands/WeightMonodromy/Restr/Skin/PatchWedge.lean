module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Skin.Patch
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Patch.PatchFill
import OAI.NumberTheory.Langlands.PhaseFold
import Mathlib.Tactic.Linarith

/-!
# Two filling wedges

Patch overlap upper bounds from full periods; show complementary prefixes
split above their common bend and jointly contain it.

Indeed there's always a lower bound on overlap from the area formulas for
intersection with the shared bend. Completing outside with exact matches
and applying that lower bound to the complement leaves only room for equality
on the original cluster.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open Real (exp)
namespace Skin

open Patch

variable {G R : Type*} [Lattice R] [Ranked R] {S : Skin G R}
  {P : PhaseData G} {B l b c t T : ℝ} {j : ℕ}
  {x y : StepProfile G}

lemma flip_unit (ht : t ∈ Set.Icc 0 1) : 1 - t ∈ Set.Icc 0 1 :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

private lemma scale_mono (h : x ≤ y) (s : ℝ) : x.scale s ≤ y.scale s := by
  rw [StepProfile.le_iff] at *
  simp only [StepProfile.scale_apply]
  exact fun r g => mul_le_mul_of_nonneg_left (h r g) (le_max_right ..)

private lemma scale_le (x : StepProfile G) (ht : t ∈ Set.Icc 0 1) : x.scale t ≤ x := by
  rw [StepProfile.le_iff]
  intro s g
  rw [StepProfile.scale_apply, max_eq_left ht.1]
  exact mul_le_of_le_one_left (x.nonneg ..) ht.2

lemma prefix_veil (hx : P.Veil l b x) (ht : t ∈ Set.Icc 0 1) :
    P.Veil l (t*b) (x.scale t) := by
  refine ⟨mul_nonneg ht.1 hx.nonneg,
    (StepProfile.support_mono (scale_le x ht)).trans hx.interval, ?_⟩
  intro s r
  rw [P.raw_scale, StepProfile.scale_apply, max_eq_left ht.1]
  rcases hx.flat s r with h|h <;> rw [h] <;> simp

namespace Good

variable (g : S.Good P B)
include g

lemma depth_mono (hx : P.Veil l b x) (fit : b ≤ B) (hT : 0 ≤ T)
    {U} (h : T ≤ U) : S.rect x T ≤ S.rect x U := by
  rw [g.clip hx fit hT h]
  exact inf_le_left

private lemma part (hx : P.Veil l b x) (fit : b ≤ B) (ht : t ∈ Set.Icc 0 1)
    (hT : 0 ≤ T) : S.rect (x.scale t) T ≤ S.rect x T :=
  g.mono (prefix_veil hx ht) hx (mul_le_of_le_one_left hx.nonneg ht.2) fit
    (scale_le x ht) hT

private lemma part_mono (hx : P.Veil l b x) (hy : P.Veil l b y) (fit : b ≤ B)
    (ht : t ∈ Set.Icc 0 1) (h : x ≤ y) (hT : 0 ≤ T) :
    S.rect (x.scale t) T ≤ S.rect (y.scale t) T :=
  g.mono (prefix_veil hx ht) (prefix_veil hy ht) le_rfl
    ((mul_le_of_le_one_left hx.nonneg ht.2).trans fit) (scale_mono h _) hT

end Good

/-- Narrower support period provided for reading splits sooner. -/
structure Strip (P : PhaseData G) (l : ℝ) (j : ℕ) (x y : StepProfile G)
    (u : ℝ) : Prop where
  lower : l ≤ u
  upper : u ≤ l + P.L
  left : x.support ≤ Band.Ico l u
  right : y.support ≤ Band.Ico (l + j * P.L) (u + j * P.L)

lemma period_strip (hL : 0 < P.L) (h : P.Cluster l j b c x y) :
    Strip P l j x y (l + P.L) :=
  ⟨le_add_of_nonneg_right hL.le, le_rfl, h.left.interval,
    by rw [add_right_comm l]; exact h.right.interval⟩

lemma shift_price (p u d : ℝ) : p * exp (-d) * exp (u + d) = p * exp u := by
  rw [mul_assoc, ← Real.exp_add, add_comm u d, neg_add_cancel_left]

variable {u : ℝ}

namespace Good

variable (g : S.Good P B)
include g

lemma fans (h : P.Cluster l j b c x y) (fit : b ≤ B) (s : Strip P l j x y u) :
    Fan S x (b*c) l u ∧ Fan S y ((b*c) * exp (-(j * P.L))) (l+j*P.L) (u+j*P.L) := by
  have hp := mul_nonneg h.left.nonneg h.nonneg
  refine ⟨g.fan h.left fit s.lower s.upper s.left hp, g.fan h.right fit
    (by gcongr; exact s.lower) ?_ s.right (mul_nonneg hp (Real.exp_pos _).le)⟩
  rw [add_right_comm l]
  gcongr
  exact s.upper

omit g in
private lemma charge (X Y Z : R) (pay : ℝ)
    (h : pay = S.area (Z ⊓ X) + S.area (Z ⊓ Y) - S.area Z) :
    pay ≤ S.area (X ⊓ Y) ∧
      (S.area (X ⊓ Y) ≤ pay → (Z ⊔ X) ⊓ (Z ⊔ Y) = Z ∧ Z ≤ X ⊔ Y) := by
  have eq : S.area (X ⊓ Y) - pay =
      (rk ((Z ⊔ X) ⊓ (Z ⊔ Y)) - rk Z) +
        (rk ((Z ⊔ X) ⊔ (Z ⊔ Y)) - rk (X ⊔ Y)) := by
    rw [h]
    unfold area
    linarith [rk_sup_add_rk_inf (Z ⊔ X) (Z ⊔ Y), rk_sup_add_rk_inf X Y,
      rk_sup_add_rk_inf Z X, rk_sup_add_rk_inf Z Y]
  have a : Z ≤ (Z ⊔ X) ⊓ (Z ⊔ Y) := le_inf le_sup_left le_sup_left
  have b' : X ⊔ Y ≤ (Z ⊔ X) ⊔ (Z ⊔ Y) := sup_le_sup le_sup_right le_sup_right
  constructor
  · linarith only [eq, rk_mono a, rk_mono b']
  intro hle
  refine ⟨(eq_of_le_of_rk_ge a (by linarith only [eq, hle, rk_mono b'])).symm, ?_⟩
  rw [eq_of_le_of_rk_ge b' (by linarith only [eq, hle, rk_mono a])]
  exact le_trans le_sup_left le_sup_left

private lemma lower (h : P.Cluster l j b c x y) (fit : b ≤ B)
    (ht : t ∈ Set.Icc 0 1) (s : Strip P l j x y u) (hT : b*c * exp u ≤ T) :
    let X := S.rect (x.scale t) T
    let Y := S.rect (y.scale (1-t)) T
    let Z := S.bend x (b*c)
    let pay := t * (1-t) * (b*c * x.cost)
    pay ≤ S.area (S.meet x y t T) ∧
      (S.area (S.meet x y t T) ≤ pay → (Z ⊔ X) ⊓ (Z ⊔ Y) = Z ∧ Z ≤ X ⊔ Y) := by
  dsimp only [meet]
  obtain ⟨f₁, f₂⟩ := g.fans h fit s
  apply charge
  have e : b*c * exp (-(j * P.L)) * y.cost = b*c * x.cost := by
    have h₀ := f₁.area
    rw [g.cluster h fit, f₂.area] at h₀
    linarith only [h₀]
  rw [f₁.inter hT ht, f₁.area, g.cluster h fit, f₂.inter _ (flip_unit ht), e]
  · ring
  · rw [shift_price]
    exact hT

omit g in
private lemma add_area {X Y Z : R} (h₁ : X ≤ Z) (h₂ : Y ≤ Z)
    (h : X ⊓ Y ≤ S.cap 0) : S.area X + S.area Y ≤ S.area Z := by
  unfold area
  linarith [rk_mono (sup_le h₁ h₂), rk_mono h, rk_sup_add_rk_inf X Y]

variable [Finite G]

theorem overlap (hL : 0 < P.L) (h : P.Cluster l j b c x y) (fit : b ≤ B)
    (he : P.Exact j c x y) (stock : Stock P j c)
    (ht : t ∈ Set.Icc 0 1) (hT : 0 ≤ T) :
    S.area (S.meet x y t T) ≤ t * (1-t) * (b*c * x.cost) := by
  let U := max T (b*c * exp (l + P.L))
  have le : T ≤ U := le_max_left ..
  have hi : b*c * exp (l + P.L) ≤ U := le_max_right ..
  have hU := hT.trans le
  have hfit : ∀ {s : ℝ}, s ∈ Set.Icc 0 1 → s * b ≤ B :=
    fun {_} hs => (mul_le_of_le_one_left h.left.nonneg hs.2).trans fit
  have ht' := flip_unit ht
  have le' : S.meet x y t T ≤ S.meet x y t U :=
    inf_le_inf (g.depth_mono (prefix_veil h.left ht) (hfit ht) hT le)
      (g.depth_mono (prefix_veil h.right ht') (hfit ht') hT le)
  have area : S.area (S.meet x y t T) ≤ S.area (S.meet x y t U) :=
    sub_le_sub (rk_mono le') le_rfl
  apply area.trans
  obtain ⟨z, w, k, a, ae, af, af', apart⟩ := complete hL h he stock
  have disj : S.meet x y t U ⊓ S.meet z w t U ≤ S.cap 0 :=
    le_trans (inf_le_inf (inf_le_left.trans (g.part h.left fit ht hU))
        (inf_le_left.trans (g.part k.left fit ht hU)))
      (g.apart h.left k.left a.left fit apart hU)
  have ha : S.area (S.meet x y t U) + S.area (S.meet z w t U) ≤
      S.area (S.meet (x+z) (y+w) t U) := by
    refine add_area ?_ ?_ disj
    · exact inf_le_inf (g.part_mono h.left a.left fit ht le_self_add hU)
        (g.part_mono h.right a.right fit ht' le_self_add hU)
    · exact inf_le_inf (g.part_mono k.left a.left fit ht le_add_self hU)
        (g.part_mono k.right a.right fit ht' le_add_self hU)
  have full := ha.trans (g.full a fit ae af af' ht hi)
  rw [StepProfile.cost_add, mul_add (b*c), mul_add] at full
  have low := (g.lower k fit ht (period_strip hL k) hi).1
  exact le_of_add_le_add_right ((add_le_add le_rfl low).trans full)

theorem sew (hL : 0 < P.L) (h : P.Cluster l j b c x y) (fit : b ≤ B)
    (he : P.Exact j c x y) (stock : Stock P j c)
    (ht : t ∈ Set.Icc 0 1) (s : Strip P l j x y u) (hT : b*c * exp u ≤ T) :
    let X := S.rect (x.scale t) T
    let Y := S.rect (y.scale (1-t)) T
    let Z := S.bend x (b*c)
    (Z ⊔ X) ⊓ (Z ⊔ Y) = Z ∧ Z ≤ X ⊔ Y := by
  have h0 : 0 ≤ T := le_trans
    (mul_nonneg (mul_nonneg h.left.nonneg h.nonneg) (Real.exp_pos u).le) hT
  exact (g.lower h fit ht s hT).2 (g.overlap hL h fit he stock ht h0)

end Good

namespace Good

variable (g : S.Good P B)
include g

private lemma tracks (hx : P.Veil l b x) (fit : b ≤ B)
    (ht : t ∈ Set.Icc 0 1) {p : ℝ} (f : Fan S x p l u)
    (hT : 0 ≤ T) (depth : T ≤ (1-t) * (p * exp l)) :
    S.rect (x.scale t) T ≤ S.bend x p ⊓ S.cap T := by
  rw [g.clip (prefix_veil hx ht) ((mul_le_of_le_one_left hx.nonneg ht.2).trans fit) hT depth]
  exact inf_le_inf (f.lower ht) le_rfl

private lemma narrow (hx : P.Veil l b x) (fit : b ≤ B)
    {p : ℝ} (f : Fan S x p l u) (hT : 0 ≤ T) :
    S.bend x p ⊓ S.cap T ≤ S.rect x T := by
  rw [g.clip hx fit hT (le_max_left _ (p * exp u))]
  exact inf_le_inf (f.inside (le_max_right ..)) le_rfl

lemma low (hL : 0 < P.L) (hx : P.Veil l b x) (fit : b ≤ B)
    (ht : t ∈ Set.Icc 0 1) {p : ℝ} (hp : 0 ≤ p)
    (hT : 0 ≤ T) (depth : T ≤ (1-t) * (p * exp l)) :
    S.rect (x.scale t) T ≤ S.bend x p := by
  have f := g.fan hx fit (le_add_of_nonneg_right hL.le) le_rfl hx.interval hp
  exact (g.tracks hx fit ht f hT depth).trans inf_le_left

lemma cross (hL : 0 < P.L) (h : P.Cluster l j b c x y) (fit : b ≤ B)
    (ht : t ∈ Set.Icc 0 1) (hT : 0 ≤ T) (depth : T ≤ (1-t) * (b*c * exp l)) :
    S.rect (x.scale t) T ≤ S.rect y T ∧ S.rect (y.scale t) T ≤ S.rect x T := by
  obtain ⟨f₁, f₂⟩ := g.fans h fit (period_strip hL h)
  constructor
  · apply (g.tracks h.left fit ht f₁ hT depth).trans
    rw [g.cluster h fit]
    exact g.narrow h.right fit f₂ hT
  · apply (g.tracks h.right fit ht f₂ hT (by rw [shift_price]; exact depth)).trans
    rw [← g.cluster h fit]
    exact g.narrow h.left fit f₁ hT

end Good

lemma portion {w : ℝ} (hw : 0 ≤ w) (le : w ≤ b) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, t * b = w := by
  rcases (hw.trans le).eq_or_lt with h | h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [zero_mul]; exact le_antisymm hw (le.trans h.ge)⟩
  exact ⟨w/b, ⟨div_nonneg hw h.le, (div_le_one h).mpr le⟩, div_mul_cancel₀ w h.ne'⟩

end Skin
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
