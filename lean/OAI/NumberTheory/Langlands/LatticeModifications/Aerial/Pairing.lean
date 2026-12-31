module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel
public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Film

/-!
# Pairing films through common width

Defined using any slope-controlled lift. The gap bound uses slopes
on one side only (both rates from the unprimed films).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Aerial

open CategoryTheory.Langlands

open scoped Ac Topology
open Filter Depths

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]

structure Pairing (X Y Z : Aerial C) where
  iso (i) : IsoA (X.bundle i ⊗ₒ Y.bundle i) (Z.bundle i)
  unit (i) : Z.unit i = X.unit i * Y.unit i

namespace Pairing

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {X Y Z : Aerial C} (e : Pairing X Y Z)
  (v : Viewport U)

def raw (h : ℝ) (x : X.Frames v) (y : Y.Frames v) : Z.Frames v :=
  fun i => enamel (e.iso i) (v.width i * h) (x i) (y i)

variable {v} {h r s r' s' : ℝ}
  {x x' : X.Frames v} {y y' : Y.Frames v}
  {a a' : X.Pic v} {b b' : Y.Pic v} {c c' : Z.Pic v}

omit [Serre.Available.{u}] in
lemma raw_rated (hx : X.Rated v h r x) (hy : Y.Rated v h s y) :
    Z.Rated v h (r * s) (e.raw v h x y) := by
  filter_upwards [hx, hy] with i hi gi
  rw [e.unit, mul_mul_mul_comm]
  exact hi.enamel _ (v.W_pos i).le gi

def Spec (v : Viewport U) (h r s : ℝ) (a : X.Pic v) (b : Y.Pic v) (c : Z.Pic v) :=
  ∃ x y, X.Rated v h r x ∧ Y.Rated v h s y ∧
    (X.sound v).Shows x a ∧ (Y.sound v).Shows y b ∧
    (Z.sound v).Shows (e.raw v h x y) c

-- Defined everywhere, using fallback outside films.
def cross (v : Viewport U) (h : ℝ) (a : X.Pic v) (b : Y.Pic v) : Z.Pic v :=
  Classical.epsilon (fun c => ∃ r s, e.Spec v h r s a b c)

private lemma spec_gap (h₁ : e.Spec v h r s a b c) (h₂ : e.Spec v h r' s' a' b' c') :
    gap c c' ≤ gap a a' * s + r * gap b b' := by
  obtain ⟨x, y, hx, hy, α, β, γ⟩ := h₁
  obtain ⟨x', y', hx', hy', α', β', γ'⟩ := h₂
  refine le_of_tendsto_of_tendsto (γ.gap γ')
    (((α.gap α').mul_const _).add ((β.gap β').const_mul _)) ?_
  filter_upwards [hx, hy, hx', hy'] with i hx hy hx' hy'
  have hraw := gap_enamel (e.iso i) (v.W_pos i).le hx.killed hy.killed hx'.killed hy'.killed
  apply (div_le_div_of_nonneg_right hraw (mul_nonneg (v.width_pos i).le (Z.unit_pos i).le)).trans
  have vp := v.width_pos i
  have xp := X.unit_pos i
  have yp := Y.unit_pos i
  rw [e.unit]
  apply (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hy.le (gap_nonneg ..))
    (mul_le_mul_of_nonneg_right hx.le (gap_nonneg ..))) _).trans
  · change _ ≤ _ / (v.width i * X.unit i) * s + r * (_ / (v.width i * Y.unit i))
    apply le_of_eq
    field_simp
  · positivity

lemma shows_raw (hx : X.Rated v h r x) (hy : Y.Rated v h s y)
    (α : (X.sound v).Shows x a) (β : (Y.sound v).Shows y b) :
    (Z.sound v).Shows (e.raw v h x y) (e.cross v h a b) := by
  let z := (Z.sound v).capture (e.raw v h x y)
  have γ := (e.raw_rated hx hy).shows_capture
  have hz : e.Spec v h r s a b z := ⟨x, y, hx, hy, α, β, γ⟩
  have hh : ∃ r' s', e.Spec v h r' s' a b (e.cross v h a b) :=
    Classical.epsilon_spec (show ∃ c, ∃ r' s', e.Spec v h r' s' a b c from ⟨z, r, s, hz⟩)
  obtain ⟨_, _, hw⟩ := hh
  have he : e.cross v h a b = z := by
    apply le_antisymm
    · simpa using e.spec_gap hw hz
    · simpa using e.spec_gap hz hw
  rw [he]
  exact γ

lemma spec (ha : X.Gloss v h r a) (hb : Y.Gloss v h s b) :
    e.Spec v h r s a b (e.cross v h a b) := by
  obtain ⟨x, α, hx⟩ := ha
  obtain ⟨y, β, hy⟩ := hb
  exact ⟨_, _, hx, hy, α, β, e.shows_raw hx hy α β⟩

lemma gloss (ha : X.Gloss v h r a) (hb : Y.Gloss v h s b) :
    Z.Gloss v h (r*s) (e.cross v h a b) := by
  obtain ⟨_, _, hx, hy, -, -, γ⟩ := e.spec ha hb
  exact ⟨_, γ, e.raw_rated hx hy⟩

lemma film (ha : X.Film v h a) (hb : Y.Film v h b) : Z.Film v h (e.cross v h a b) := by
  obtain ⟨_, hx⟩ := ha
  obtain ⟨_, hy⟩ := hb
  exact (e.gloss hx hy).film

lemma gap_bound (ha : X.Gloss v h r a) (hb : Y.Gloss v h s b)
    (ha' : X.Film v h a') (hb' : Y.Film v h b') :
    gap (e.cross v h a b) (e.cross v h a' b') ≤ gap a a' * s + r * gap b b' := by
  obtain ⟨_, hx⟩ := ha'
  obtain ⟨_, hy⟩ := hb'
  exact e.spec_gap (e.spec ha hb) (e.spec hx hy)

lemma mono (ha' : X.Film v h a') (hb' : Y.Film v h b') (ha : a ≤ a') (hb : b ≤ b') :
    e.cross v h a b ≤ e.cross v h a' b' := by
  obtain ⟨_, hx⟩ := ha'.sub ha
  obtain ⟨_, hy⟩ := hb'.sub hb
  simpa [gap_eq_zero.mpr ha, gap_eq_zero.mpr hb] using e.gap_bound hx hy ha' hb'

lemma bot_left (hb : Y.Film v h b) :
    e.cross v h ⊥ b = ⊥ := by
  obtain ⟨_, y, β, hy⟩ := hb
  refine (e.shows_raw Rated.bot hy (Sound.shows_bot _) β).eq (Sound.shows_bot _) ?_
  filter_upwards [hy] with i hi
  exact enamel_bot_left _ (v.W_pos i).le hi.killed

lemma bot_right (ha : X.Film v h a) :
    e.cross v h a ⊥ = ⊥ := by
  obtain ⟨_, x, α, hx⟩ := ha
  refine (e.shows_raw hx Rated.bot α (Sound.shows_bot _)).eq (Sound.shows_bot _) ?_
  filter_upwards [hx] with i hi
  exact enamel_bot_right _ (v.W_pos i).le hi.killed

lemma lower_left (ha : X.Film v h a) (hb : Y.Film v h b) (t) :
    e.cross v h (lower t a) b = lower t (e.cross v h a b) := by
  obtain ⟨_, x, α, hx⟩ := ha
  obtain ⟨_, y, β, hy⟩ := hb
  refine (e.shows_raw (hx.lower _) hy (α.lower _) β).eq ((e.shows_raw hx hy α β).lower _) ?_
  filter_upwards [hx, hy] with i hi gi
  exact enamel_tau_left _ (v.W_pos i).le hi.killed gi.killed _

lemma lower_right (ha : X.Film v h a) (hb : Y.Film v h b) (t) :
    e.cross v h a (lower t b) = lower t (e.cross v h a b) := by
  obtain ⟨_, x, α, hx⟩ := ha
  obtain ⟨_, y, β, hy⟩ := hb
  refine (e.shows_raw hx (hy.lower _) α (β.lower _)).eq ((e.shows_raw hx hy α β).lower _) ?_
  filter_upwards [hx, hy] with i hi gi
  exact enamel_tau_right _ (v.W_pos i).le hi.killed gi.killed _

lemma sup_left (ha : X.Film v h a) (ha' : X.Film v h a') (hb : Y.Film v h b) :
    e.cross v h (a ⊔ a') b = e.cross v h a b ⊔ e.cross v h a' b := by
  obtain ⟨_, x, α, hx⟩ := ha
  obtain ⟨_, x', α', hx'⟩ := ha'
  obtain ⟨_, y, β, hy⟩ := hb
  refine (e.shows_raw (hx.sup hx') hy (α.sup α') β).eq
    ((e.shows_raw hx hy α β).sup (e.shows_raw hx' hy α' β)) ?_
  filter_upwards [hx, hx', hy] with i hi hi' gi
  exact enamel_sup_left _ (v.W_pos i).le hi.killed hi'.killed gi.killed

lemma sup_right (ha : X.Film v h a) (hb : Y.Film v h b) (hb' : Y.Film v h b') :
    e.cross v h a (b ⊔ b') = e.cross v h a b ⊔ e.cross v h a b' := by
  obtain ⟨_, x, α, hx⟩ := ha
  obtain ⟨_, y, β, hy⟩ := hb
  obtain ⟨_, y', β', hy'⟩ := hb'
  refine (e.shows_raw hx (hy.sup hy') α (β.sup β')).eq
    ((e.shows_raw hx hy α β).sup (e.shows_raw hx hy' α β')) ?_
  filter_upwards [hx, hy, hy'] with i hi gi gi'
  exact enamel_sup_right _ (v.W_pos i).le hi.killed gi.killed gi'.killed

end Pairing

end OAI.NumberTheory.Langlands.LatticeModifications.Aerial
