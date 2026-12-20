module

public import OAI.NumberTheory.RankCircuits.ScoreSector.Product
public import OAI.NumberTheory.RankCircuits.ScoreSector.Refine

/-! ## Sector sum bound -/

@[expose] public section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

namespace OAI.NumberTheory.RankCircuits.ScoreSector

/-- Standard inclusion. -/
def embedBot : WithBot ℝ →+ EReal where
  toFun := WithBot.recBotCoe ⊥ Real.toEReal
  map_zero' := rfl
  map_add' := by
    intro x y
    cases x <;> cases y <;> rfl

@[simp] lemma embedBot_bot : embedBot ⊥ = ⊥ := rfl
@[simp] lemma embedBot_coe (x : ℝ) : embedBot x = x := rfl
@[simp] lemma embedBot_le {x y : WithBot ℝ} : embedBot x ≤ embedBot y ↔ x ≤ y := by
  cases x <;> cases y <;> simp

lemma embedBot_ne_top (x : WithBot ℝ) : embedBot x ≠ ⊤ := by cases x <;> simp

end OAI.NumberTheory.RankCircuits.ScoreSector

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

lemma sector_const_eq [Finite X] (L : Layout S X) (c : ℝ) (T : X → K) :
    P.sector L (fun _ => c) T = embedBot (P.val L T + ↑c) := by
  rcases eq_or_ne T 0 with rfl | h
  · simp [sector_zero_tensor]
  · rw [P.val_eq_real _ h, ← WithBot.coe_add, P.sector_const_score L _ h, embedBot_coe]

private lemma val_word_le {t : Trial L} (ht : t.Flat w) (hw : L.IsScore w)
    (D : t.I → X → K) (a : t.A) :
    embedBot (P.val t.M (tpi D ∘ t.word) + ↑(t.score w a)) ≤ ∑ i, P.sector L w (D i) := by
  rw [← P.sector_tpi (fun _ : t.I => hw) D, ← P.sector_const_eq]
  exact P.sector_le_of_pull t.local_word (fun _ => rfl) (fun b => ht a b)

private lemma div_le_of_mul {x : ℝ} {n : ℕ} (hn : 0 < n) {y : WithBot ℝ}
    (h : (x : WithBot ℝ) ≤ n • y) : ↑(x / n) ≤ embedBot y := by
  cases y with
  | bot =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [succ_nsmul] at h
  | coe y =>
    rw [← WithBot.coe_nsmul, WithBot.coe_le_coe, nsmul_eq_mul, mul_comm] at h
    rwa [embedBot_coe, EReal.coe_le_coe_iff, div_le_iff₀ (by positivity : 0 < (n : ℝ))]

variable {s : Finset S}

lemma sector_sum_le_soft [Fintype I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : L.IsScore w) {D : I → X → K} {c : I → WithBot ℝ}
    (h : ∀ i, P.sector L w (D i) ≤ embedBot (c i)) :
    P.sector L w (∑ i, D i) ≤ embedBot (soft (W s) c) := by
  refine P.sector_le_of_hist_inj (s.finite_toSet.subset hL) fun t ht hi a ha => ?_

  let U (f : t.I → I) := tpi (fun j => D (f j)) ∘ t.word
  have he : t.read (∑ i, D i) = ∑ f, U f := by
    funext x
    simp [Trial.read, U, Fintype.prod_sum]
  have he' :
      t.len • soft (W s) c = soft (W s) (fun f : t.I → I => ∑ j, c (f j)) := by
    simpa [len] using sum_soft (W s) (fun _ : t.I => c)
  rw [payoff]
  apply div_le_of_mul t.len_pos
  rw [WithBot.coe_add, ← P.val_eq_real _ (fun e => ha (congrFun e a)), he, he']
  refine le_trans (add_le_add (P.val_sum_le_soft hs ((supp_subset hi).trans hL) U) le_rfl) ?_
  rw [← soft_add_const]
  refine soft_mono (P.width_nonneg _ hs) fun f => ?_
  rw [← embedBot_le, map_sum]
  exact (P.val_word_le (ht.flat hw) hw _ _).trans (Finset.sum_le_sum fun _ _ => h _)

lemma sector_sum_le [Fintype I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : L.IsScore w) {D : I → X → K} {c : ℝ}
    (h : ∀ i, P.sector L w (D i) ≤ c) :
    P.sector L w (∑ i, D i) ≤ ↑(c + W s * Real.log (Fintype.card I)) := by
  refine (P.sector_sum_le_soft hs hL hw (c := fun _ => ↑c) h).trans ?_
  rw [← embedBot_coe, embedBot_le, WithBot.coe_add]
  exact soft_le_add_log_card (P.width_nonneg _ hs) (fun _ => le_rfl)

lemma sector_delta [Finite X] [DecidableEq X] (hw : L.IsScore w) (x : X) :
    P.sector L w (fun y => if y = x then 1 else 0) = w x := by
  rw [P.sector_score_congr hw (.const L (w x)), P.sector_const_eq, P.val_delta,
    zero_add, embedBot_coe]
  intro y hy
  simp at hy
  rw [hy]

lemma sector_single [Finite X] [DecidableEq X] (hw : L.IsScore w) (x : X) (c : K) :
    P.sector L w (fun y => if y = x then c else 0) = embedBot (logBot (v c) + ↑(w x)) := by
  rw [P.sector_score_congr hw (.const L (w x)), P.sector_const_eq]
  · rw [show (fun y => if y = x then c else 0) =
      c • (fun y => if y = x then (1 : K) else 0) by ext; simp,
      P.val_smul, P.val_delta, add_zero]
  · intro y hy
    simp at hy
    rw [hy.1]

lemma sector_le_soft_entry [Fintype X] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : L.IsScore w) (T : X → K) :
    P.sector L w T ≤ embedBot (soft (W s) (fun x => logBot (v (T x)) + ↑(w x))) := by
  have he : T = ∑ x, fun y => if y = x then T x else 0 := funext fun y => by simp
  conv_lhs => rw [he]
  exact P.sector_sum_le_soft hs hL hw fun x => (P.sector_single hw x _).le

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
