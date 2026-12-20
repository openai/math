module

public import OAI.NumberTheory.RankCircuits.ScoreSector.Slice

/-! ## Product rule -/

@[expose] public section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

variable {U : Y → K} {u : Y → ℝ}

namespace OAI.NumberTheory.Transcendence.Tensor.Layout.IsScore

lemma prod (hw : L.IsScore w) (hu : M.IsScore u) :
    (L.prod M).IsScore (fun p => w p.1 + u p.2) :=
  (hw.pull (L.local_fst M)).add (hu.pull (L.local_snd M))

lemma pi [Fintype I] {X : I → Type} {L : ∀ i, Layout S (X i)} {w : ∀ i, X i → ℝ}
    (hw : ∀ i, (L i).IsScore (w i)) :
    (Layout.pi L).IsScore (fun x => ∑ i, w i (x i)) :=
  sum (w := fun i (x : ∀ j, X j) => w i (x i)) (fun i _ => (hw i).pull (local_eval L i))

end OAI.NumberTheory.Transcendence.Tensor.Layout.IsScore

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial

private abbrev grid (t : Trial L) (r : Trial M) : Trial (L.prod M) where
  I := t.I × r.I
  A := (r.I → t.A) × (t.I → r.A)
  M := (Layout.pi fun _ => t.M).prod (Layout.pi fun _ => r.M)
  word x i := (t.word (x.1 i.2) i.1, r.word (x.2 i.1) i.2)
  loc _ _ _ _ h := ⟨t.loc _ _ (h.1 _), r.loc _ _ (h.2 _)⟩

variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

lemma sector_add_le {b c : EReal}
    (h : ∀ t : Trial L, t.Flat w → ∀ a, t.read T a ≠ 0 → ↑(t.payoff P w T a) + b ≤ c) :
    P.sector L w T + b ≤ c := by
  rcases eq_or_ne b ⊥ with rfl | hb
  · simp
  rcases eq_or_ne c ⊤ with rfl | hc
  · exact le_top
  simp only [← EReal.le_sub_iff_add_le (.inl hb) (.inr hc)] at *
  exact P.sector_le h

lemma add_sector_le_sector_tmul (L : Layout S X) (M : Layout S Y)
    (w : X → ℝ) (u : Y → ℝ) (T : X → K) (U : Y → K) :
    P.sector L w T + P.sector M u U ≤
      P.sector (L.prod M) (fun p => w p.1 + u p.2) (tmul T U) := by
  refine P.sector_add_le fun t ht a ha => ?_
  rw [add_comm]
  refine P.sector_add_le fun r hr b hb => ?_
  have hs (x) : (grid t r).score (fun p => w p.1 + u p.2) x =
      r.len * t.score w a + t.len * r.score u b := by
    simp only [grid, score, Finset.sum_add_distrib]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
    change ∑ j, t.score w (x.1 j) + ∑ i, r.score u (x.2 i) = _
    simp_rw [ht (x.1 _) a, hr (x.2 _) b]
    simp [len, score]
  have hf : (grid t r).Flat (fun p => w p.1 + u p.2) :=
    fun _ _ => by rw [hs, hs]

  have he : (grid t r).read (tmul T U) =
      tmul (tpi fun _ : r.I => t.read T) (tpi fun _ : t.I => r.read U) := by
    funext x
    simp only [grid, Trial.read, tmul_apply, Finset.prod_mul_distrib]
    rw [Fintype.prod_prod_type_right, Fintype.prod_prod_type]
    rfl
  have hT : t.read T ≠ 0 := fun e => ha (congrFun e a)
  have hU : r.read U ≠ 0 := fun e => hb (congrFun e b)
  have hn : (grid t r).read (tmul T U) ≠ 0 := by
    rw [he]
    exact tmul_ne_zero (tpi_ne_zero (fun _ => hT)) (tpi_ne_zero (fun _ => hU))
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  refine le_trans ?_ (P.payoff_le_sector hf hx)
  unfold payoff
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, hs, he]
  have hp :
      P.real ((Layout.pi fun _ => t.M).prod (Layout.pi fun _ => r.M))
        (tmul (tpi fun _ : r.I => t.read T) (tpi fun _ : t.I => r.read U)) =
      r.len * P.real t.M (t.read T) + t.len * P.real r.M (r.read U) := by
    rw [P.real_tmul _ _ (tpi_ne_zero (fun _ => hT)) (tpi_ne_zero (fun _ => hU)),
      P.real_tpi _ (fun _ => hT), P.real_tpi _ (fun _ => hU)]
    simp [len]
  rw [hp]

  rw [show (grid t r).len = t.len * r.len from Fintype.card_prod _ _, Nat.cast_mul]
  apply le_of_eq
  field_simp [t.cast_len_pos.ne', r.cast_len_pos.ne']
  ring

lemma sector_tmul (hw : L.IsScore w) (hu : M.IsScore u) (T : X → K) (U : Y → K) :
    P.sector (L.prod M) (fun p => w p.1 + u p.2) (tmul T U) =
      P.sector L w T + P.sector M u U := by
  refine le_antisymm (P.sector_le_of_hist fun t ht a ha => ?_) (P.add_sector_le_sector_tmul ..)
  let t₁ := t.push (L.local_fst M)
  let t₂ := t.push (L.local_snd M)
  have he (b) : t.read (tmul T U) b = t₁.read T b * t₂.read U b := Finset.prod_mul_distrib
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp (he a ▸ ha)
  refine le_trans ?_ (add_le_add
    (P.payoff_le_sector (t := t₁) ((ht.push _).flat hw) h₁)
    (P.payoff_le_sector (t := t₂) ((ht.push _).flat hu) h₂))
  have hp := P.val_le_of_pull (M := t.M) (L := t₁.M.prod t₂.M)
    (T := tmul (t₁.read T) (t₂.read U)) (f := fun x => (x,x)) (fun _ _ _ h => ⟨h,h⟩) he
  rw [P.val_tmul, P.val_eq_real _ (fun e => ha (congrFun e a)),
    P.val_eq_real t₁.M (fun e => h₁ (congrFun e a)),
    P.val_eq_real t₂.M (fun e => h₂ (congrFun e a)),
    ← WithBot.coe_add, WithBot.coe_le_coe] at hp

  unfold payoff
  rw [← EReal.coe_add, EReal.coe_le_coe_iff,
    show t₁.len = t.len from rfl, show t₂.len = t.len from rfl,
    ← add_div, add_add_add_comm _ (t₁.score w a), score_add]
  exact div_le_div_of_nonneg_right (add_le_add hp le_rfl) t.cast_len_pos.le

-- Proof adapted from `val_tpi` (OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic), here for scored prices.
lemma sector_tpi {I : Type} [Fintype I] {X : I → Type} {L : ∀ i, Layout S (X i)} {w : ∀ i, X i → ℝ}
    (hw : ∀ i, (L i).IsScore (w i)) (T : ∀ i, X i → K) :
    P.sector (Layout.pi L) (fun x => ∑ i, w i (x i)) (tpi T) =
      ∑ i, P.sector (L i) (w i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [show tpi T = fun _ => 1 from funext fun _ => Fintype.prod_empty _]
    simp only [Fintype.sum_empty]
    have hne : (fun _ : (∀ i, X i) => (1:K)) ≠ 0 := fun e =>
      one_ne_zero (congrFun e (fun i => isEmptyElim i))
    have hp := P.val_one (Layout.pi L)
    rw [P.val_eq_real _ hne, ← WithBot.coe_zero, WithBot.coe_eq_coe] at hp
    rw [P.sector_zero_score _ hne, hp, EReal.coe_zero]

  rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => P.sector (L i) (w i) (T i)) i,
    ← sector_tpi (fun j : {j // j ≠ i} => hw j) (fun j => T j),
    ← P.sector_tmul (hw i) (.pi fun j : {j // j ≠ i} => hw j)]
  exact P.sector_equiv (Equiv.piSplitAt i X)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ _)
    (fun _ => Fintype.sum_eq_add_sum_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma sector_tpow (hw : L.IsScore w) (T : X → K) (n : ℕ) :
    P.sector (L.pow n) (fun x => ∑ i, w (x i)) (tpow T n) = n • P.sector L w T := by
  simpa using P.sector_tpi (fun _ : Fin n => hw) (fun _ => T)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
