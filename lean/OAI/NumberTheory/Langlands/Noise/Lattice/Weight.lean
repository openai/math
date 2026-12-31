module

public import OAI.NumberTheory.Langlands.Noise.Channel

/-!
# Normalized weights

We need no asymptotics for lattice partition functions: to compare two
weighted channels, choose the direction with larger normalizer on the
source side. Good increments of substantial weight have nearly as much
weight at the target; the same comparison survives normalization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Lattice

open FinLaw

structure Weight (α : Type) where
  val : α → ℝ
  nonneg (x) : 0 ≤ val x
  le (x) : val x ≤ 1
  anchor : ∃ x, val x = 1

namespace Weight

variable {α β γ : Type} (w : Weight α)

def total := ∑ᶠ x, w.val x

lemma total_eq [Fintype α] : w.total = ∑ x, w.val x := finsum_eq_sum_of_fintype _

section

variable [Finite α] [Finite β] [Finite γ]

lemma one_le_total : 1 ≤ w.total := by
  cases nonempty_fintype α
  obtain ⟨x,hx⟩ := w.anchor
  rw [w.total_eq, ← hx]
  exact Finset.single_le_sum (fun i _ ↦ w.nonneg i) (Finset.mem_univ x)

lemma pos : 0 < w.total := one_pos.trans_le w.one_le_total

def law : FinLaw α :=
  letI := Fintype.ofFinite α
  .ofFintype (fun x ↦ w.val x / w.total) (fun x ↦ div_nonneg (w.nonneg _) w.pos.le)
    (by simp only [div_eq_mul_inv, ← Finset.sum_mul, ← total_eq, mul_inv_cancel₀ w.pos.ne'])

lemma mass (x) : w.law x = w.val x / w.total := rfl

lemma law_le (x) : w.law x ≤ w.val x :=
  div_le_self (w.nonneg _) w.one_le_total

lemma continuous {X : Type} [TopologicalSpace X] (v : X → Weight α)
    (h : ∀ i, Continuous fun x ↦ (v x).val i) :
    Continuous fun x ↦ (v x).law := by
  cases nonempty_fintype α
  apply FinLaw.continuous_iff.mpr
  intro i
  simp only [mass]
  refine (h i).div ?_ (fun _ ↦ (v _).pos.ne')
  simp only [total_eq]
  exact continuous_finsetSum _ fun _ _ ↦ h _

lemma transport (u : Weight β) (e : α ≃ β) (h : ∀ x, u.val (e x) = w.val x) (x) :
    u.law (e x) = w.law x := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  rw [mass, mass, h, u.total_eq, w.total_eq, ← e.sum_comp]
  simp only [h]

lemma prod (u : Weight β) (v : Weight γ) (e : α ≃ β × γ)
    (h : ∀ x, w.val x = u.val (e x).1 * v.val (e x).2) (x) :
    w.law x = u.law (e x).1 * v.law (e x).2 := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  cases nonempty_fintype γ
  rw [mass, mass, mass, h, div_mul_div_comm]
  congr 1
  rw [total_eq, ← e.symm.sum_comp]
  simp [h, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, total_eq]

lemma tail {t : ℝ} (ht : 0 ≤ t) {s : Set α} (h : ∀ x ∈ s, w.val x ≤ t) :
    w.law.prob s ≤ Nat.card α * t := by
  classical
  cases nonempty_fintype α
  rw [prob_eq_expect, expect_univ]
  calc
    _ ≤ ∑ _x : α, t := by
      apply Finset.sum_le_sum
      intro x _
      split
      · rename_i hx
        rw [mul_one]
        exact (w.law_le _).trans (h x hx)
      · rwa [mul_zero]
    _ = _ := by simp [Nat.card_eq_fintype_card]

lemma lower {r : ℝ} {f : β → α} (hf : Function.Injective f) (h : ∀ x, r ≤ w.val (f x)) :
    Nat.card β * r ≤ w.total := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  rw [total_eq]
  calc
    _ ≤ ∑ x ∈ Finset.univ.map ⟨f, hf⟩, w.val x := by
      simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum (s := Finset.univ)
        (fun x _ ↦ h x)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ ↦ w.nonneg _)

end

variable [AddCommGroup α] [Finite α] (u : Weight α)

omit [AddCommGroup α] in
private lemma kernel {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    {p q : FinLaw α} (h : ∀ y, t < p y → (1-δ) * p y ≤ q y) :
    p.tv q ≤ δ + Nat.card α * t := by
  cases nonempty_fintype α
  rw [tv_of_subset p q (Finset.subset_univ _)]
  calc
    _ ≤ ∑ y, (δ * p y + t) := by
      refine Finset.sum_le_sum fun y _ ↦ max_le ?_
        (add_nonneg (mul_nonneg hδ (p.nonneg _)) ht)
      rcases le_or_gt (p y) t with h' | h'
      · exact (sub_le_self _ (q.nonneg _)).trans (h'.trans
          (le_add_of_nonneg_left (mul_nonneg hδ (p.nonneg _))))
      · linarith [h y h']
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_one_univ]
      simp [Nat.card_eq_fintype_card]

lemma compare (e : α ≃ α) (bad : Set α) (hn : u.total ≤ w.total)
    {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (h : ∀ x, x ∉ bad → ∀ z, t < w.val z → (1-δ) * w.val z ≤ u.val (e (x+z) - e x)) :
    ((Channel.additive w.law).relabel e e).tv (Channel.additive u.law) ≤
      (δ + Nat.card α * t) + (unif α).prob bad := by
  classical
  unfold Channel.tv
  nth_rw 1 [← map_unif_equiv e]
  rw [expect_map, prob_eq_expect]
  rw [← expect_const (unif α) (δ + Nat.card α * t), ← expect_add]
  apply expect_mono
  intro x _
  split
  · exact (tv_le_one ..).trans (le_add_of_nonneg_left (by positivity))
  rename_i hx
  rw [add_zero]
  apply kernel hδ ht
  intro y
  rw [Channel.relabel_apply, Equiv.symm_apply_apply, map_equiv_apply, Channel.additive_mass,
    Channel.additive_mass]
  intro hy
  have g := h x hx _ (hy.trans_le (w.law_le _))
  rw [show x + (e.symm y - x) = e.symm y by abel, Equiv.apply_symm_apply] at g
  rw [mass, mass, ← mul_div_assoc]
  exact (div_le_div_of_nonneg_right g w.pos.le).trans
    (div_le_div_of_nonneg_left (u.nonneg _) u.pos hn)

end Weight

lemma tv_flip {α : Type} [Finite α] [Nonempty α] (C D : Channel α α) (e : α ≃ α) :
    (C.relabel e e).tv D = (D.relabel e.symm e.symm).tv C := by
  cases nonempty_fintype α
  unfold Channel.tv
  nth_rw 1 [← map_unif_equiv e]
  rw [expect_map]
  apply expect_congr
  intro x _
  rw [tv_comm, tv_univ, tv_univ, ← e.sum_comp]
  simp [map_equiv_apply]

end OAI.NumberTheory.Langlands.Noise.Lattice
