module

public import OAI.NumberTheory.Langlands.Noise.Channel
import OAI.NumberTheory.Langlands.EN.PhysicalBasic
import OAI.NumberTheory.Langlands.FinLaw.MutualInfo

/-!
# Comparing channel states using output differences

As in Paper 8 `packet-C1-b` and `lem:packet-channel`, in arbitrary rate units.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Channel

open EN Lab FinLaw

variable {α : Type} [Finite α] [Nonempty α]
  {A : Type} [AddCommGroup A]

private lemma entropy_diff (q : FinLaw (A × A)) :
    let e := q.entropy (fun z => z.2 - z.1)
    q.condEntropy Prod.fst Prod.snd ≤ e ∧ q.condEntropy Prod.snd Prod.fst ≤ e := by
  constructor
  · refine sub_le_iff_le_add.mpr (le_trans (Refines.entropy_le ?_) (q.entropy_pair_le _ _))
    rintro ⟨x,y⟩ - ⟨u,v⟩ - h
    obtain ⟨e,rfl⟩ := Prod.mk.inj h
    exact Prod.ext (sub_right_inj.mp e) rfl
  · refine sub_le_iff_le_add.mpr (le_trans (Refines.entropy_le ?_) (q.entropy_pair_le _ _))
    rintro ⟨x,y⟩ - ⟨u,v⟩ - h
    obtain ⟨e,rfl⟩ := Prod.mk.inj h
    exact Prod.ext (sub_left_inj.mp e) rfl

private lemma entropy_le (q : FinLaw (A × A)) {s : Finset A}
    (h : ∀ z ∈ q.support, z.2 - z.1 ∈ s) :
    q.entropy (fun z => z.2 - z.1) ≤ Real.log s.card := by
  refine (shannon_le_log_support _).trans (Real.log_le_log
    (Nat.cast_pos.mpr (Finset.card_pos.mpr (support_nonempty _)))
    (Nat.cast_le.mpr (Finset.card_le_card ?_)))
  intro y hy
  obtain ⟨z,hz,rfl⟩ := (mem_support_map ..).mp hy
  exact h z hz

variable [Finite A] [Channels] {G : Geo finiteKit} (hG : Physical G) {w : ℝ} (hw : HasRate G w)
include hG hw

lemma dist_le_diff {C D : Channel α A} (c : Coupling C D) :
    dist (C.state G) (D.state G) ≤ 2 * √(w * c.out.entropy (fun z => z.2 - z.1)) := by
  obtain ⟨h,k⟩ := entropy_diff c.out
  rw [two_mul]
  exact ((laws hG).coupling hw c).trans
    (add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hw.nonneg))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left k hw.nonneg)))

lemma dist_le_list {C D : Channel α A} (c : Coupling C D) {s : Finset A} {B : ℝ}
    (h : ∀ x, ∀ z ∈ (c.kernel x).support, z.2 - z.1 ∈ s)
    (hc : (s.card : ℝ) ≤ Real.exp B) :
    dist (C.state G) (D.state G) ≤ 2 * √(w * B) := by
  have hs : ∀ z ∈ c.out.support, z.2 - z.1 ∈ s := by
    intro z hz
    obtain ⟨x,-,hx⟩ := (mem_support_bind ..).mp hz
    exact h x z hx
  have hp : (0 : ℝ) < s.card := by
    obtain ⟨z,hz⟩ := c.out.support_nonempty
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,hs z hz⟩)
  exact (dist_le_diff hG hw c).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      ((entropy_le c.out hs).trans ((Real.log_le_iff_le_exp hp).mpr hc)) hw.nonneg)) (by norm_num))

lemma dist_additive_list {ι : Type*} (r : FinLaw ι) (f g : ι → A)
    {p q : FinLaw A} (hf : r.map f = p) (hg : r.map g = q) {s : Finset A} {B : ℝ}
    (h : ∀ x ∈ r.support, g x - f x ∈ s)
    (hc : (s.card : ℝ) ≤ Real.exp B) :
    dist ((additive p).state G) ((additive q).state G) ≤ 2 * √(w * B) := by
  let c : Coupling (additive p) (additive q) := {
    kernel x := r.map (fun i => (x + f i, x + g i))
    fst x := by rw [map_map, additive_apply, ← hf, map_map]
    snd x := by rw [map_map, additive_apply, ← hg, map_map]
  }
  refine dist_le_list hG hw c (fun x z hz => ?_) hc
  obtain ⟨i,hi,rfl⟩ := (mem_support_map ..).mp hz
  simpa using h i hi

omit [Channels] hG hw in
lemma tv_additive (p q : FinLaw A) :
    (additive p).tv (additive q) ≤ p.tv q :=
  expect_le _ fun x _ => p.tv_map_le q (x + ·)

end OAI.NumberTheory.Langlands.Noise.Channel
