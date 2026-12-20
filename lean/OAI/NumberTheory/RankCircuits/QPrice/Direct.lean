module

public import OAI.NumberTheory.RankCircuits.QPrice.Block
public import OAI.NumberTheory.RankCircuits.QPrice.Crude
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.Transcendence.Tensor.Flat.Profile

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

variable {s : Finset S} {w : ℝ} {X I : Type} [Finite X] [Fintype I]
  {n : ℕ}

private lemma expBot_nsmul (x) (n : ℕ) : expBot (n • x) = expBot x ^ n := by
  simpa using expBot_sum (Finset.range n) (fun _ => x)

open scoped Classical in
private lemma le_of_log_types (I : Type) [Fintype I] {x y : WithBot ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, n • x ≤ n • y + ↑(c * Real.log (Fintype.card (I → Fin (n + 1))))) :
    x ≤ y := by
  rw [← expBot_le_expBot]
  apply Flat.Profile.le_of_slow I (expBot_nonneg y) hc
  intro n
  rw [mul_comm c, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_bits,
    Real.rpow_def_of_pos (by positivity)]
  rw [mul_comm (Real.log _) c, ← expBot_coe, ← expBot_nsmul, ← expBot_nsmul,
    ← expBot_add, expBot_le_expBot]
  exact h n

private abbrev word (T : I → X → K) (f : Fin n → I) := tpi (fun j => T (f j))

omit [Finite X] in
private lemma pow_expand (T : I → X → K) (n : ℕ) :
    tpow (∑ i, T i) n = ∑ f, word T f := by
  funext x
  simp [word, Fintype.prod_sum]

omit [Finite X] [Fintype I] in
private lemma word_copy (L : Layout S X) (T : I → X → K)
    {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ b : (Fin n → X) ≃ (Fin n → X), (L.pow n).Local (L.pow n) b ∧
      ∀ x, word T g (b x) = word T f x := by
  obtain ⟨e, he⟩ := perm_of_wordType_eq h.symm
  refine ⟨Equiv.arrowCongr e.symm (Equiv.refl X),
    fun _ _ _ h j => h _, fun x => ?_⟩
  change (∏ j, T (g j) (x (e j))) = ∏ j, T (f j) (x j)
  exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])

private abbrev Fiber (a : I → Fin (n + 1)) := {f // wordType f = a}

-- Total soft budget for words of type a.
private def pot (w : ℝ) (L : Layout S X) (T : I → X → K) (a : I → Fin (n + 1)) :=
  soft w fun f : Fiber a => p.val (L.pow n) (word T f.val)

open scoped Classical in
private lemma soft_expand (w : ℝ) (L : Layout S X) (T : I → X → K) (n : ℕ) :
    n • soft w (fun i => p.val L (T i)) =
      soft w (fun a : I → Fin (n + 1) => pot p w L T a) := by
  rw [nsmul_soft]
  simp only [pot, word, Layout.pow, p.val_tpi]
  exact soft_fiberwise w wordType _

private lemma pot_eq (w : ℝ) (L : Layout S X) (T : I → X → K)
    {a : I → Fin (n + 1)} (f : Fiber a) :
    pot p w L T a = p.val (L.pow n) (word T f.val) +
      ↑(w * Real.log (Fintype.card (Fiber a))) := by
  have : Nonempty (Fiber a) := ⟨f⟩
  rw [pot, ← soft_const]
  refine congrArg _ (funext fun g => ?_)
  have h := f.property.trans g.property.symm
  obtain ⟨e,he,eq⟩ := word_copy L T h
  exact (p.val_equiv e he (fun x => (eq x).symm)).symm

omit [Finite X] [Fintype I] in
private lemma word_block {L : Layout S X} {T : I → X → K}
    (hb : IsBlock s L T) (n : ℕ) : IsBlock s (L.pow n) (word T) := by
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => hb a ha _ _ _ _ (r k) (hx k) (hy k))

lemma fold {L : Layout S X} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → K) :
    p.val L (∑ i, T i) ≤ soft (p.width s) (fun i => p.val L (T i)) := by
  classical
  obtain ⟨c, hc, h⟩ := p.crude s hs
  have hw := p.width_nonneg s
  refine le_of_log_types I hc fun n => ?_
  rw [← p.val_tpow, pow_expand, ← Fintype.sum_fiberwise wordType, soft_expand]
  have hLn := (L.supp_pow n).trans hL
  -- By crude inequality it suffices to bound each type. A single
  -- representative plus corresponding shared label can produce its sum.
  refine h hLn _ fun a => le_trans ?_ (le_soft hw _ a)
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · rw [Fintype.sum_empty, p.val_zero]
    exact bot_le
  let f := Classical.choice hn
  rw [pot_eq _ _ _ _ f]
  exact (p.val_copies hs hLn _ (fun g : Fiber a =>
    word_copy L T (f.property.trans g.property.symm))).1

lemma direct {L : Layout S X} {T : I → X → K} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hb : IsBlock s L T) :
    p.val L (∑ i, T i) = soft (p.width s) (fun i => p.val L (T i)) := by
  apply le_antisymm (p.fold hs hL T)
  classical
  have hw := p.width_nonneg s
  refine le_of_log_types I hw fun n => ?_
  rw [soft_expand, ← p.val_tpow, pow_expand]
  -- Conversely in the direct-sum case the power can produce any word
  -- plus corresponding shared label, so covers each type budget.
  refine soft_le_add_log_card hw fun a => ?_
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · rw [pot, soft_empty]
    exact bot_le
  let f := Classical.choice hn
  rw [pot_eq _ _ _ _ f]
  have hLn := (L.supp_pow n).trans hL
  have hbn := word_block hb n
  refine le_trans ?_ (p.val_block_subtype hs hbn (fun g => wordType g = a))
  exact (p.val_copies hs hLn _ (fun g : Fiber a =>
    word_copy L T (f.property.trans g.property.symm))).2
    (fun b h i j x y r hx hy => Subtype.ext (hbn b h i j x y r hx hy))

end OAI.NumberTheory.RankCircuits.QPrice
