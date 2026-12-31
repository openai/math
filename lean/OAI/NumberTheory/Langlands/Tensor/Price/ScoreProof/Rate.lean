module

public import OAI.NumberTheory.Langlands.Tensor.Sparse
public import OAI.NumberTheory.Langlands.Tensor.Price.ScoresDef
public import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product

/-! # Local box masks; powered box rates -/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {X K : Type} [Field K] {τ : Tariff K} {p : Price X K}

namespace ScoreProof

/-! We freely introduce a Fintype on the replication index. Use
`Fintype.card`, nsmul, sums rather than finsums internally. -/

variable {α ι : Type} [Fintype ι]

def fmt (A : Format X α) (ι : Type) [Finite ι] : Format X (ι → α) :=
  Format.pi fun _ => A

def tp (t : α → K) (j : ι → α) : K := ∏ i, t (j i)
def sp (σ : α → ℝ) (j : ι → α) : ℝ := ∑ i, σ (j i)

/-- Box with lower score threshold. -/
structure Window (A : Format X α) (σ : α → ℝ) where
  set : Set α
  value : ℝ
  box : A.IsBox set
  le : ∀ i ∈ set, value ≤ σ i

abbrev Win (A : Format X α) (σ : α → ℝ) (ι : Type) [Fintype ι] :=
  Window (fmt A ι) (sp σ)

lemma tp_ne_zero {t : α → K} {j : ι → α} : tp t j ≠ 0 ↔ ∀ i, t (j i) ≠ 0 := by
  simp [tp, Finset.prod_ne_zero_iff]

lemma indicator_ne_zero {P : Set α} {t : α → K} (h : P.indicator t ≠ 0) :
    ∃ i ∈ P, t i ≠ 0 := by
  contrapose! h
  exact funext fun i => by by_cases hi : i ∈ P <;> simp [hi, h]

lemma nsmul_le {n : ℕ} (hn : 0 < n) {a b : WithBot ℝ} : n • a ≤ n • b ↔ a ≤ b := by
  rw [← nat_mul_price, ← nat_mul_price]
  exact mul_le_mul_iff_right₀ (by exact_mod_cast hn)

variable [Finite α] {A : Format X α} {t : α → K} {σ : α → ℝ}

def cost (p : Price X K) (t : α → K) (W : Window A σ) : WithBot ℝ :=
  p.eval A (W.set.indicator t) + W.value

lemma rate_rep {b : WithBot ℝ} :
    b ∈ p.boxRates A t σ ↔
      ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (W : Win A σ ι),
        Fintype.card ι • b ≤ cost p (tp t) W := by
  constructor
  · rintro ⟨ι, _, _, P, s, hP, hs, e⟩
    let := Fintype.ofFinite ι
    simp only [Nat.card_eq_fintype_card, nat_mul_price, finprod_eq_prod_of_fintype] at e
    simp only [finsum_eq_sum_of_fintype] at hs
    exact ⟨ι, _, ‹_›, ⟨P, s, hP, hs⟩, e⟩
  · rintro ⟨ι, _, _, W, h⟩
    refine ⟨ι, inferInstance, ‹_›, _, W.value, W.box, ?_, ?_⟩
    · simp only [finsum_eq_sum_of_fintype]
      exact W.le
    · simp only [Nat.card_eq_fintype_card, nat_mul_price, finprod_eq_prod_of_fintype]
      exact h

lemma rate_upper {c : WithBot ℝ} (h : ∀ {ι} [Fintype ι] [Nonempty ι] (W : Win A σ ι),
    cost p (tp t) W ≤ Fintype.card ι • c) : c ∈ upperBounds (p.boxRates A t σ) := by
  intro b hb
  obtain ⟨_, _, _, W, hw⟩ := rate_rep.mp hb
  exact (nsmul_le Fintype.card_pos).mp (hw.trans (h W))

lemma score_upper {c : WithBot ℝ} (h : ∀ {ι} [Fintype ι] [Nonempty ι] (W : Win A σ ι),
    cost p (tp t) W ≤ Fintype.card ι • c) : p.score A t σ ≤ c := csSup_le' (rate_upper h)

variable (hp : p.Law τ)
include hp

lemma eval_tp (A : Format X α) (t : α → K) :
    p.eval (fmt A ι) (tp t) = Fintype.card ι • p.eval A t := by
  rw [show tp t = tpi (fun _ : ι => t) by
      ext; simp [tp, tpi, finprod_eq_prod_of_fintype]]
  simp [fmt, hp.pi]

lemma rate_upper_const {c : ℝ} (h : ∀ i, t i ≠ 0 → σ i ≤ c) :
    p.eval A t + c ∈ upperBounds (p.boxRates A t σ) := by
  apply rate_upper
  intro ι _ _ W
  rw [smul_add, ← WithBot.coe_nsmul, cost]
  by_cases hz : W.set.indicator (tp t) = 0
  · rw [hp.bot_iff.mpr hz, WithBot.bot_add]
    exact bot_le
  obtain ⟨j, hj, ht⟩ := indicator_ne_zero hz
  refine add_le_add ((hp.mask W.box _).trans_eq (eval_tp hp A t))
    (WithBot.coe_le_coe.mpr ((W.le j hj).trans ?_))
  simpa [sp] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h _ (tp_ne_zero.mp ht i))

lemma score_upper_const {c : ℝ} (h : ∀ i, t i ≠ 0 → σ i ≤ c) :
    p.score A t σ ≤ p.eval A t + c := csSup_le' (rate_upper_const hp h)

lemma bdd : BddAbove (p.boxRates A t σ) := by
  obtain ⟨_, h⟩ := (Set.finite_range σ).bddAbove
  exact ⟨_, rate_upper_const hp fun i _ => h (Set.mem_range_self i)⟩

lemma lower [Nonempty ι] (t : α → K) (W : Win A σ ι) :
    cost p (tp t) W ≤ Fintype.card ι • p.score A t σ := by
  let c := cost p (tp t) W
  let b := (↑((Fintype.card ι : ℝ)⁻¹) : WithBot ℝ) * c
  have e : Fintype.card ι • b = c := by
    rw [← nat_mul_price, ← WithBot.coe_natCast]
    exact mul_inv_price (by exact_mod_cast (Fintype.card_pos (α := ι)).ne') _
  refine e.ge.trans ((nsmul_le Fintype.card_pos).mpr ?_)
  exact le_csSup (bdd hp) (rate_rep.mpr ⟨ι, ‹_›, ‹_›, W, e.le⟩)

lemma lower_base (t : α → K) (W : Window A σ) :
    cost p t W ≤ p.score A t σ := by
  let V : Win A σ Unit :=
    ⟨{j | j () ∈ W.set}, W.value, by
      intro j h
      apply W.box
      intro x
      obtain ⟨_, hj, e⟩ := h x
      exact ⟨_, hj, e ()⟩, fun j h => by simpa [sp] using W.le (j ()) h⟩
  have e := lower hp t V
  simp only [Fintype.card_unit, one_smul] at e
  refine le_of_eq_of_le ?_ e
  refine congrArg (· + (W.value : WithBot ℝ)) (Eq.symm ?_)
  refine p.eval_equiv (Equiv.funUnique ..) ?_ ?_
  · exact fun _ _ _ => ⟨fun h _ => h, fun h => h ()⟩
  · intro j
    change W.set.indicator t (j ()) = _
    simp [Set.indicator, V, tp]

lemma const (A : Format X α) (t : α → K) (c : ℝ) :
    p.score A t (fun _ => c) = p.eval A t + c := by
  refine le_antisymm (score_upper_const hp fun _ _ => le_rfl) ?_
  simpa [cost] using lower_base hp t (σ := fun _ => c) ⟨_, c, .univ A, fun _ _ => le_rfl⟩

lemma entry_le (A : Format X α) (t : α → K) (σ : α → ℝ) (i : α) :
    τ.charge (t i) + σ i ≤ p.score A t σ := by
  rw [← hp.scalar]
  let W : Window A σ :=
    ⟨{i}, _, .singleton i, fun _ h => (congrArg σ (Set.mem_singleton_iff.mp h)).ge⟩
  refine le_of_eq_of_le ?_ (lower_base hp t W)
  refine congrArg (· + (σ i : WithBot ℝ)) ?_
  refine p.eval_pad (fun _ => i) (by simp) (fun _ => Set.indicator_of_mem rfl _) ?_
  exact fun _ h => Set.indicator_of_notMem (fun he => h ⟨(), (Set.mem_singleton_iff.mp he).symm⟩) _

lemma bot_iff : p.score A t σ = ⊥ ↔ t = 0 := by
  constructor
  · intro h
    funext i
    have e := (entry_le hp A t σ i).trans_eq h
    simpa using e
  · rintro rfl
    refine le_bot_iff.mp ((score_upper_const hp (c := 0) ?_).trans ?_)
    · exact fun _ h => (h rfl).elim
    simp [hp.bot_iff]

omit [Finite α] hp in
lemma tp_indicator (t : α → K) (P : Set α) (j : ι → α) :
    tp (P.indicator t) j = {j | ∀ i, j i ∈ P}.indicator (tp t) j := by
  classical
  by_cases h : ∀ i, j i ∈ P
  · simp [Set.indicator, tp, h]
  simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte]
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)

omit [Finite α] hp in
lemma box_pow {P} (h : A.IsBox P) : (fmt A ι).IsBox {j | ∀ i, j i ∈ P} := by
  intro j hj i
  apply h
  intro x
  obtain ⟨_, hk, e⟩ := hj x
  exact ⟨_, hk i, e i⟩

lemma mask_le {P} (h : A.IsBox P) (t : α → K) (σ : α → ℝ) :
    p.score A (P.indicator t) σ ≤ p.score A t σ := by
  apply score_upper
  intro ι _ _ W
  refine le_trans ?_ (lower hp t W)
  rw [cost, funext (tp_indicator t P), Set.indicator_indicator, Set.inter_comm,
    ← Set.indicator_indicator]
  exact add_le_add_left (hp.mask (box_pow h) _) _

omit hp in
lemma upper_add (x : WithBot ℝ) {c : WithBot ℝ}
    (h : ∀ b ∈ p.boxRates A t σ, x + b ≤ c) :
    x + p.score A t σ ≤ c := by
  cases x with
  | bot => simp
  | coe x =>
    have g (y : WithBot ℝ) : ↑x + y ≤ c ↔ y ≤ ↑(-x) + c := by
      constructor
      · intro hy
        simpa only [← add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero,
          zero_add] using add_le_add_right hy (↑(-x))
      · intro hy
        simpa only [← add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero,
          zero_add] using add_le_add_right hy (↑x)
    exact (g _).mpr (csSup_le' fun _ hb => (g _).mp (h _ hb))

lemma scalar_mul (A : Format X α) (t : α → K) (σ : α → ℝ) (c : K) :
    p.score A (fun i => c * t i) σ = τ.charge c + p.score A t σ := by
  have eq {ι} [Fintype ι] (W : Win A σ ι) :
      cost p (tp (fun i => c * t i)) W = Fintype.card ι • τ.charge c + cost p (tp t) W := by
    have : W.set.indicator (tp fun i => c * t i) =
        fun j => (∏ _ : ι, c) * W.set.indicator (tp t) j := by
      funext j
      by_cases hj : j ∈ W.set <;> simp [hj, tp, Finset.prod_mul_distrib]
    rw [cost, this, hp.smul, add_assoc, τ.charge_prod, Finset.sum_const, Finset.card_univ]
    rfl
  refine le_antisymm (score_upper ?_) (upper_add _ ?_)
  · intro ι _ _ W
    rw [eq, smul_add]
    exact add_le_add_right (lower hp t W) _
  · intro b hb
    obtain ⟨_, _, _, W, hw⟩ := rate_rep.mp hb
    refine (nsmul_le Fintype.card_pos).mp (le_trans ?_ (lower hp _ W))
    rw [eq, smul_add]
    exact add_le_add_right hw _

/-- Repeat one window independently, using any given equivalence of index types. -/
lemma repeat_win (W : Win A σ ι) (t : α → K) {κ γ : Type} [Fintype κ] [Fintype γ]
    (e : κ × ι ≃ γ) :
    ∃ V : Win A σ γ, cost p (tp t) V = Fintype.card κ • cost p (tp t) W := by
  let f : (γ → α) ≃ (κ → ι → α) :=
    (Equiv.arrowCongr e.symm (Equiv.refl _)).trans (Equiv.curry ..)
  have ef (j k i) : f j k i = j (e (k,i)) := rfl
  have fmtH (x j l) :
      (fmt (fmt A ι) κ).eqAt x (f j) (f l) ↔ (fmt A γ).eqAt x j l := by
    refine ⟨fun h a => ?_, fun h _ _ => h _⟩
    obtain ⟨⟨k,i⟩, rfl⟩ := e.surjective a
    exact h k i
  let V : Win A σ γ :=
    { set := {j | ∀ k, f j k ∈ W.set}
      value := Fintype.card κ • W.value
      box := by
        intro j hj k
        apply W.box
        intro x
        obtain ⟨_, hl, h⟩ := hj x
        exact ⟨_, hl k, (fmtH ..).mpr h k⟩
      le := by
        intro j hj
        rw [sp, ← e.sum_comp, Fintype.sum_prod_type]
        simpa [sp, ef] using Finset.sum_le_sum (s := Finset.univ) (fun k _ => W.le _ (hj k)) }
  refine ⟨V, ?_⟩
  rw [cost, cost, smul_add, ← eval_tp hp]
  refine congrArg₂ (· + ·) (p.eval_equiv f fmtH ?_) (WithBot.coe_nsmul ..)
  intro j
  rw [tp_indicator]
  have : tp (tp t) (f j) = tp t j := by
    unfold tp
    rw [← e.prod_comp (fun i => t (j i)), Fintype.prod_prod_type]
    rfl
  simp [Set.indicator, this, V]

end ScoreProof
end OAI.NumberTheory.Langlands.Tensor.Price
