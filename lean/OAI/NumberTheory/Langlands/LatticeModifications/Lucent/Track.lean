module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Bands
import OAI.NumberTheory.Langlands.PressureBook

/-!
# Profile squeeze on a layer image
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open CategoryTheory.Langlands

open Filter Set
open scoped Topology


section
variable {α : Type*} [Lattice α] [Ranked α] [Lowers α] [OrderBot α]

/-- Clip in a receiving cut, after an extra shift killing the layer
bottom, is bounded by what it contributes to the layer plus the
layer's own deficit compared to the jet rate. -/
private lemma squeeze_layer (g l h j : α)
    (hl : l ≤ h) (hg : g ≤ j) (hh : h ≤ j)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : lower s h = l) (ht' : lower t l = ⊥) :
    clip (lower t g) ⊥ s ≤
      gap ((l ⊔ g) ⊓ h) l + (clip j ⊥ s - gap h l) := by
  have m : clip (lower t g) ⊥ s ≤ clip g l s := by
    rw [clip_eq_gap, clip_eq_gap, ← ht', ← lower_add hs ht, add_comm s t,
      lower_add ht hs, ← lower_sup]
    exact gap_lower_le ..
  have n : clip (h ⊔ g) l s ≤ clip j ⊥ s :=
    (clip_mono_left (sup_le hh hg) _ _).trans (clip_anti_right bot_le _ _)
  have eq : clip (h ⊔ g) l s - clip g l s =
      gap h l - gap ((l ⊔ g) ⊓ h) l := by
    rw [clip, clip, lower_sup, hs', gap_eq (l ⊔ _) l, sup_comm l, sup_right_idem,
      ← gap_eq]
    simp only [gap_eq]
    rw [sup_eq_left.mpr (hl.trans le_sup_left), sup_eq_left.mpr hl,
      sup_eq_left.mpr (le_inf le_sup_left hl), sup_comm g l]
    have k := rk_sup_add_rk_inf (l ⊔ g) h

    rw [sup_comm _ h, ← sup_assoc, sup_eq_left.mpr hl] at k
    linarith
  linarith

end

open Crystal
universe u
variable {I : Type u} {U : UFrame I} {J : Type} {V : UFrame J}
  {P : Depot J} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}]
  {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {F : Type} [Preorder F] [Zero F]

open Sky MeasureTheory
variable {o : Venue K} {f : Flight o} {A B : ℝ}

local notation "P₀" => P.outer I
local notation "v₀" => v.outer V
local notation "P₁" => deck (P.outer I)
local notation "v₁" => high (v.outer V)
variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, Subsingleton (Eval (C i))]
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
variable [(V.prod U).CI]
variable {X Y Z : Estate C V P v K F}

namespace Spot
variable (x : Spot o X B) (f : Flight o)

def mass (g : x.Row) :=
  ((elen _).eGap (x.image f g) (x.screen f).lo).toReal

lemma lim_mass (g : x.Row) :
    Tendsto (fun i => gap (x.input f g i) (x.raw f 0 0 i) / e.η i) W.f (𝓝 (x.mass f g)) := by
  have h := ((x.screen f).eGap_lt (x.layer f g).2 le_rfl).ne
  unfold mass
  rw [image_input, lo, plane] at h ⊢
  exact rise_gap _ _ _ h

lemma lim_rate :
    Tendsto (fun i => gap (x.raw f 0 1 i) (x.raw f 0 0 i) / e.η i) W.f
      (𝓝 (x.flag.shaft B).rate) := by
  have eq := x.layer_rate f
  rw [hi, lo, plane, plane] at eq
  conv_rhs => rw [← ENNReal.toReal_ofReal (x.flag.shaft B).nonneg, ← eq]
  exact rise_gap _ _ _ (by change (elen _).eGap (x.lift _) (x.lift _) ≠ ⊤
                           rw [eq]; exact ENNReal.ofReal_ne_top)

lemma lower_tail {H t} (hh : 0 < H) (g : x.Row) (hg : g ≤ x.flag.cut B H) (ht : 0 < t) :
    TailLE (lower t g) ⊥ (x.mass f g) := by
  intro s hs
  rw [← div_le_iff₀' hs]

  have lim := (x.lim_mass f g).add ((x.lim_rate f).const_sub (x.flag.shaft B).rate)
  rw [sub_self, add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [x.eventually_mem f 1 hh, x.eventually_mem f 0 ht,
    e.slim.eventually (ge_mem_nhds hh), e.slim.eventually (ge_mem_nhds hs)] with i hi hk he he'
  apply le_trans (clip_div_anti _ _ (e.pos i) he')
  have hz := squeeze_layer g _ _ _ (x.raw_mono f i) hg hi (e.pos i).le ht.le
    (x.raw_shift f i)
    (le_bot_iff.mp ((lower_mono _ hk).trans ((x.flag.shaft B).killed t).le))
  rw [JetFlag.cut, Shaft.clip_eq _ (e.pos i).le he] at hz
  refine (div_le_div_of_nonneg_right hz (e.pos i).le).trans ?_
  rw [add_div, sub_div, mul_div_cancel_left₀ _ (e.pos i).ne']
  exact le_rfl

lemma upper_secant (g : x.Row) {w t} (hw : 0 ≤ w) (ht : w ≤ t) :
    (t - w) * x.mass f (lower t g) ≤ gap (lower w g) (lower t g) := by
  rcases ht.eq_or_lt with eq|hl
  · subst t; simp
  have h := TailLE_of_lower (lower w g) ⊥ (sub_pos.mpr hl)
  rw [clip_eq_gap, sup_bot_eq, ← lower_add (sub_pos.mpr hl).le hw, sub_add_cancel] at h
  rw [← le_div_iff₀' (sub_pos.mpr hl)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (x.tail f h)).trans_eq
    (ENNReal.toReal_ofReal h.nonneg)

end Spot

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
