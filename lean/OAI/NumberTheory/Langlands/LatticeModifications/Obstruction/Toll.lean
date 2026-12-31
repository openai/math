module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Ticket

/-!
# Lipschitz tolls

A key device to handle lifted degrees: an envelope with rank-distance penalty.
Test arbitrary scores against ordinary (real-valued) Lipschitz degrees.
A toll of this form with zero lifted degree will play a different role as a
barrier term to constrain cuts to a sublattice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

variable {Y L : Type*} [CompleteLattice L] [Ranked L]

def offer (cut : Y → L) (d : Y → ℝ) (C : ℝ) (x : L) (y : Y) : ℝ :=
  d y - C * rdist x (cut y)

def toll (cut : Y → L) (d : Y → ℝ) (C : ℝ) (x : L) : ℝ :=
  ⨆ y, offer cut d C x y

variable [Lattice Y] [BoundedOrder Y]

structure Sound (cut : Y → L) (d : Y → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bot : d ⊥ = 0
  supermod : Supermodular d
  upper y : d y ≤ C * rk (cut y)
  lower y : d y - d ⊤ ≤ C * (rk (⊤ : L) - rk (cut y))
  cut_top : cut ⊤ = ⊤
  cut_bot : cut ⊥ = ⊥
  cut_sup y z : cut (y ⊔ z) = cut y ⊔ cut z
  cut_inf y z : cut (y ⊓ z) = cut y ⊓ cut z

namespace Sound

variable {cut : Y → L} {d : Y → ℝ} {C : ℝ}

lemma offer_le (h : Sound cut d C) (x : L) (y : Y) :
    offer cut d C x y ≤ toll cut d C x := by
  refine le_ciSup (f := offer cut d C x) ⟨C * rk (⊤ : L), ?_⟩ y
  rintro _ ⟨z,rfl⟩
  exact (sub_le_self _ (mul_nonneg h.nonneg (rdist_nonneg ..))).trans
    ((h.upper z).trans (mul_le_mul_of_nonneg_left (rk_mono le_top) h.nonneg))

lemma hit (h : Sound cut d C) (y : Y) : d y ≤ toll cut d C (cut y) := by
  simpa [offer] using h.offer_le (cut y) y

lemma toll_top (h : Sound cut d C) : toll cut d C ⊤ = d ⊤ := by
  refine le_antisymm (ciSup_le fun y => ?_) (by rw [← h.cut_top]; exact h.hit _)
  rw [offer, rdist_comm, rdist_of_le le_top]
  linarith only [h.lower y]

lemma offer_super (h : Sound cut d C) (x z : L) (y w : Y) :
    offer cut d C x y + offer cut d C z w ≤
      offer cut d C (x ⊔ z) (y ⊔ w) + offer cut d C (x ⊓ z) (y ⊓ w) := by
  simp only [offer, h.cut_sup, h.cut_inf]
  have := h.nonneg
  linear_combination h.supermod y w + C * rdist_sup_add_rdist_inf x z (cut y) (cut w)

lemma regular [CutOK L] (h : Sound cut d C) : Regular (toll cut d C) C where
  nonneg := h.nonneg
  bot := by
    refine le_antisymm (ciSup_le fun y => ?_) (by rw [← h.cut_bot, ← h.bot]; exact h.hit _)
    rw [offer, rdist_of_le bot_le, rk_bot, sub_zero]
    exact sub_nonpos_of_le (h.upper y)

  supermod x z := by
    rw [← le_sub_iff_add_le]
    refine ciSup_le fun y => ?_
    rw [le_sub_comm]
    refine ciSup_le fun w => ?_
    rw [le_sub_comm, le_sub_iff_add_le]
    exact (h.offer_super x z y w).trans (add_le_add (h.offer_le ..) (h.offer_le ..))
  lip x z := by
    rw [sub_le_iff_le_add]
    refine ciSup_le fun y => ?_
    apply le_trans _ (add_le_add (le_refl _) (h.offer_le z y))
    unfold offer
    rw [rdist_comm x z]
    have := h.nonneg
    linear_combination C * rdist_triangle z x (cut y)

section Barrier

variable (h : Sound cut (fun _ => 0) C)

include h in
lemma nonpos (x : L) : toll cut (fun _ => 0) C x ≤ 0 :=
  ciSup_le fun _ => sub_nonpos_of_le (mul_nonneg h.nonneg (rdist_nonneg ..))

include h in
lemma toll_zero (y : Y) : toll cut (fun _ => 0) C (cut y) = 0 :=
  le_antisymm (h.nonpos _) (h.hit y)

include h

variable [CutOK L] {f g : L → ℝ} {B : ℝ}

lemma slope_range (hf : Regular f B)
    (e : ∀ x, g x = toll cut (fun _ => 0) C x + f x) :
    (slope g).InRange (-B) B := by
  rw [funext e]
  apply (h.regular.add hf).inRange
  · intro x
    rw [h.toll_top, neg_neg, ← rdist_of_le le_top]
    linarith only [h.nonpos x, hf.lip x ⊤]
  · exact fun x => (add_le_of_nonpos_left (h.nonpos x)).trans
      ((le_abs_self _).trans (hf.abs_le x))

/-- The finite barrier acts as a hard constraint at the optimizer. -/
lemma supports (hf : Regular f B)
    (e : ∀ x, g x = toll cut (fun _ => 0) C x + f x)
    (hB : 4 * B ≤ C) (t : ℝ) :
    toll cut (fun _ => 0) C ((slope g).ge t) = 0 := by
  obtain ⟨lo, hi⟩ := h.slope_range hf e
  rcases le_total t (-B) with ht|ht
  · rw [(Score.ge_eq_top ..).mpr ((Score.constant_mono ht).trans lo), h.toll_top]
  rcases lt_or_ge B t with ht'|ht'
  · have := hi t
    rw [Score.ge_constant, ite_eq_right ht'.not_ge] at this
    rw [bot_unique this, h.regular.bot]
  let x := (slope g).ge t
  have hg : Regular g (C + B) := by rw [funext e]; exact h.regular.add hf
  suffices toll cut (fun _ => 0) C x ≤ 2 * toll cut (fun _ => 0) C x by
    exact le_antisymm (h.nonpos x) (by change 0 ≤ toll _ _ _ x; linarith only [this])
  refine ciSup_le fun y => ?_
  have opt := hg.optimal t (cut y)
  rw [e, e, h.toll_zero] at opt
  have cost : t * (rk (cut y) - rk x) ≤ B * rdist x (cut y) := by
    rw [rdist_comm]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨ht, ht'⟩) (abs_rk_sub_le_rdist ..) (abs_nonneg _) hf.nonneg)
  rw [offer]
  have := rdist_nonneg x (cut y)
  linear_combination 2 * opt + 2 * hf.lip x (cut y) + 2 * cost + rdist x (cut y) * hB

end Barrier
end Sound

lemma sum_ciSup_le {I : Type*} {Y : I → Type*} [∀ i, Nonempty (Y i)]
    {f : ∀ i, Y i → ℝ} {s : Finset I} {a : ℝ}
    (h : ∀ y : ∀ i, Y i, ∑ i ∈ s, f i (y i) ≤ a) :
    ∑ i ∈ s, (⨆ y, f i y) ≤ a := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simpa using h (Classical.choice inferInstance)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi] at *
    rw [← le_sub_iff_add_le]
    refine ciSup_le fun x => ?_
    rw [le_sub_comm]
    refine ih fun y => ?_
    rw [le_sub_iff_add_le']
    specialize h (Function.update y i x)
    rw [Function.update_self] at h
    refine le_trans (le_of_eq (congrArg _ (Finset.sum_congr rfl ?_))) h
    exact fun j hj => by rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
