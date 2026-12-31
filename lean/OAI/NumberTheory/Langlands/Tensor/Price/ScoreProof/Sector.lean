module

public import OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof.Rate
public import OAI.NumberTheory.Langlands.Tensor.Count

/-!
# The sector criterion

A polynomial number of histogram sectors suffice as witnesses when scores are valid.
-/

noncomputable section
@[expose] public section

open Filter Topology
namespace OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof

lemma eliminate (a b : WithBot ℝ) (c D : ℝ) (hD : 0 < D)
    (h : ∀ n : ℕ, 0 < n → n • a ≤ n • b + ↑(c * Real.log (D * n))) : a ≤ b := by
  let f (n : ℕ) := (Real.log (D * n) / (D * n)) * (c * D)
  have hf : Tendsto f atTop (𝓝 0) := by
    have g := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hD)
    simpa using g.mul_const (c * D)
  have hg : Tendsto (fun n => b + f n) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds (x := b) |>.add (WithBot.continuous_coe.continuousAt.tendsto.comp hf)
  apply ge_of_tendsto hg
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine (nsmul_le hn).mp ((h n hn).trans_eq ?_)
  rw [smul_add, ← WithBot.coe_nsmul]
  congr 2
  rw [nsmul_eq_mul]
  dsimp [f]
  field_simp

variable {X Y K α β : Type} [Field K] {τ : Tariff K} {p : Price X K}
variable [Finite α] {A : Format X α} {t : α → K} {σ : α → ℝ}
lemma upper_err (hp : p.Law τ) {c} (w : ℝ)
    (h : ∀ {ι} [Fintype ι] [Nonempty ι] (W : Win A σ ι),
      cost p (tp t) W ≤ Fintype.card ι • c + ↑(w * Real.log (2 * Fintype.card ι))) :
    p.score A t σ ≤ c := by
  apply score_upper
  intro ι _ _ W
  refine eliminate _ _ w (2 * Fintype.card ι)
    (mul_pos (by norm_num) (by exact_mod_cast Fintype.card_pos)) ?_
  intro n hn
  obtain ⟨V, e⟩ := repeat_win hp W t (Equiv.refl (Fin n × ι))
  rw [Fintype.card_fin] at e
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa only [e, Fintype.card_prod, Fintype.card_fin, mul_smul, Nat.cast_mul, mul_assoc,
    mul_comm (Fintype.card ι : ℝ) (n : ℝ)] using h V

/-- Uniform soft estimate through powers, including the no-sites case. -/
lemma soft_uniform (hp : p.Law τ) (A : Format X α) :
    ∃ w : ℝ, 0 ≤ w ∧ ∀ {ι} [Fintype ι] {γ : Type} [Finite γ] (t : γ → (ι → α) → K),
      p.eval (fmt A ι) (fun j => ∑ᶠ k, t k j) ≤
        soft w (fun k => p.eval (fmt A ι) (t k)) := by
  classical
  rcases isEmpty_or_nonempty X with hx|⟨⟨x⟩⟩
  · refine ⟨τ.side + τ.side, add_nonneg τ.side_nonneg τ.side_nonneg, ?_⟩
    intro ι _ γ _ t
    rcases isEmpty_or_nonempty (ι → α) with he|⟨⟨j⟩⟩
    · exact le_trans (hp.bot_iff.mpr (funext he.elim)).le bot_le
    have e (u : (ι → α) → K) : p.eval (fmt A ι) u = τ.charge (u j) := by
      rw [← hp.scalar]
      refine Eq.symm (p.eval_pad (fun _ => j) hx.elim (fun _ => rfl) ?_)
      exact fun _ hn => (hn ⟨(), (fmt A ι).sep hx.elim⟩).elim
    let := Fintype.ofFinite γ
    simp only [e, finsum_eq_sum_of_fintype]
    exact τ.charge_sum _
  · let s := insert x A.support
    have hs : A.On s := A.on_support.mono (Finset.subset_insert ..)
    refine ⟨p.width τ s + (s.card + 1) * τ.side,
      add_nonneg (hp.width_nonneg s) (mul_nonneg (by positivity) τ.side_nonneg), ?_⟩
    intro ι _ _ _ t
    apply hp.sum_le s (Finset.insert_nonempty ..)
    exact fun _ hy _ _ _ => hs hy _ _

variable {ι : Type} [Fintype ι]

def Hist (B : Format Y β) (ι : Type) : Type := Set.range (B.sector (ι := ι))

instance [Finite β] (B : Format Y β) : Finite (Hist B ι) := by unfold Hist; infer_instance

def piece (B : Format Y β) (u : β → K) (j : ι → β) :=
  (B.sector j).indicator (tp u)

def rep {B : Format Y β} (h : Hist B ι) : ι → β := Set.rangeSplitting _ h

lemma split (B : Format Y β) (u : β → K) (j : ι → β) :
    ∑ᶠ h : Hist B ι, piece B u (rep h) j = tp u j := by
  let h : Hist B ι := ⟨B.sector j, j, rfl⟩
  have e (k : Hist B ι) : B.sector (rep k) = k.1 := Set.apply_rangeSplitting _ _
  rw [finsum_eq_single _ h]
  · exact Set.indicator_of_mem (by rw [e]; exact B.mem_sector_self j) _
  · intro k hk
    refine Set.indicator_of_notMem (fun hj => hk (Subtype.ext ?_)) _
    exact (e k).symm.trans (Format.sector_eq hj).symm

variable [Finite β]

lemma hist_soft_le [Nonempty ι] {B : Format Y β} {w : ℝ} (hw : 0 ≤ w)
    {f : Hist B ι → WithBot ℝ} {a : WithBot ℝ} (h : ∀ i, f i ≤ a) :
    soft w f ≤ a + ↑(w * Nat.card β * Real.log (2 * Fintype.card ι)) := by
  rcases isEmpty_or_nonempty (Hist B ι) with _|hne
  · rw [soft_empty]; exact bot_le
  refine (soft_le hw h).trans (add_le_add_right (WithBot.coe_le_coe.mpr ?_) _)
  rw [mul_assoc, ← Real.log_pow]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast Nat.card_pos) ?_) hw
  norm_cast
  exact (B.card_sector_le ι).trans (Nat.pow_le_pow_left (by
    rw [Nat.card_eq_fintype_card, two_mul]
    exact Nat.add_le_add_left Fintype.card_pos _) _)

variable (hp : p.Law τ)
include hp
/-- Upper bound from decomposition with polynomially many terms. -/
lemma upper_hist {c} (B : Format Y β)
    (h : ∀ {ι} [Fintype ι] [Nonempty ι] (W : Win A σ ι),
      ∃ v : Hist B ι → (ι → α) → K,
        (∀ k, ∑ᶠ i, v i k = tp t k) ∧ (∀ i, cost p (v i) W ≤ Fintype.card ι • c)) :
    p.score A t σ ≤ c := by
  obtain ⟨w, hw, hw'⟩ := soft_uniform hp A
  apply upper_err hp (w * Nat.card β)
  intro ι _ _ W
  obtain ⟨v, e, h'⟩ := h W
  have : W.set.indicator (tp t) = fun k => ∑ᶠ i, W.set.indicator (v i) k := by
    funext k
    by_cases hk : k ∈ W.set <;> simp [hk, e]
  rw [cost, this]
  refine (add_le_add_left (hw' _) _).trans ?_
  rw [← soft_add]
  exact hist_soft_le hw h'

lemma upper_split {c} (B : Format Y α)
    (h : ∀ {ι} [Fintype ι] [Nonempty ι] (j : ι → α), (∀ i, t (j i) ≠ 0) →
      p.eval (fmt A ι) (piece B t j) + sp σ j ≤ Fintype.card ι • c) :
    p.score A t σ ≤ c := by
  apply upper_hist hp B
  intro ι _ _ W
  refine ⟨_, split B t, ?_⟩
  intro k
  by_cases hz : W.set.indicator (piece B t (rep k)) = 0
  · rw [cost, hp.bot_iff.mpr hz, WithBot.bot_add]; exact bot_le
  obtain ⟨j, hj, hj'⟩ := indicator_ne_zero hz
  have hm : j ∈ B.sector (rep k) := by
    by_contra hn
    exact hj' (Set.indicator_of_notMem hn _)
  rw [piece, Set.indicator_of_mem hm, tp_ne_zero] at hj'
  refine le_trans ?_ (h j hj')
  unfold piece
  rw [ Format.sector_eq hm]
  exact add_le_add (hp.mask W.box _) (WithBot.coe_le_coe.mpr (W.le j hj))

lemma lower_sector [Nonempty ι] {B : Format Y α} (j : ι → α)
    (h : (fmt A ι).IsBox (B.sector j)) (hσ : B.LocalSum σ) :
    p.eval (fmt A ι) (piece B t j) + sp σ j ≤ Fintype.card ι • p.score A t σ := by
  refine lower hp t (ι := ι) ⟨_, sp σ j, h, fun _ hk => le_of_eq ?_⟩
  simpa [sp, finsum_eq_sum_of_fintype] using (hσ.sum_eq hk).symm

lemma lower_split [Nonempty ι] (t : α → K) (j : ι → α) (hσ : A.LocalSum σ) :
    p.eval (fmt A ι) (piece A t j) + sp σ j ≤ Fintype.card ι • p.score A t σ :=
  lower_sector hp j (A.sector_isBox _) hσ

lemma sector (f : Y → X) {B : Format Y α} (t : α → K) (hσ : B.LocalSum σ) (c) :
    p.score (B.map f) t σ ≤ c ↔
      ∀ {ι} [Finite ι] [Nonempty ι] (j : ι → α),
        p.eval (Format.pi fun _ : ι => B.map f)
            ((B.sector j).indicator fun k => ∏ᶠ i, t (k i)) +
          ↑(∑ᶠ i, σ (j i)) ≤ (Nat.card ι : WithBot ℝ) * c := by
  constructor
  · intro h ι _ _ j
    let := Fintype.ofFinite ι
    simp only [finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype,
      Nat.card_eq_fintype_card, nat_mul_price]
    refine le_trans (lower_sector hp j ?_ hσ) ((nsmul_le Fintype.card_pos).mpr h)
    intro k hk
    apply B.sector_isBox
    intro y
    obtain ⟨l, hl, he⟩ := hk (f y)
    exact ⟨l, hl, fun i => he i y rfl⟩
  · intro h
    apply upper_split hp B
    intro ι _ _ j _
    specialize h j
    simp only [finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype,
      Nat.card_eq_fintype_card, nat_mul_price] at h
    exact h

variable {ψ : α → ℝ}

lemma mono (hψ : A.LocalSum ψ) (c : ℝ) (h : ∀ i, t i ≠ 0 → σ i ≤ ψ i + c) :
    p.score A t σ ≤ p.score A t ψ + c := by
  apply upper_split hp A
  intro ι _ _ j hj
  rw [smul_add]
  refine le_trans ?_ (add_le_add_left (lower_split hp t j hψ) _)
  rw [add_assoc, ← WithBot.coe_nsmul, ← WithBot.coe_add]
  refine add_le_add_right (WithBot.coe_le_coe.mpr ?_) _
  simpa [sp, Finset.sum_add_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h _ (hj i))

lemma convex (t : α → K) (hσ : A.LocalSum σ) (hψ : A.LocalSum ψ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    p.score A t (fun i => a * σ i + b * ψ i) ≤
      ↑a * p.score A t σ + ↑b * p.score A t ψ := by
  apply upper_split hp A
  intro ι _ _ j _
  have commute (u v : WithBot ℝ) : Fintype.card ι • (u * v) = u * (Fintype.card ι • v) := by
    rw [← nat_mul_price, ← nat_mul_price, mul_left_comm]
  rw [smul_add, commute, commute]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (lower_split hp t j hσ) (WithBot.coe_nonneg.mpr ha))
    (mul_le_mul_of_nonneg_left (lower_split hp t j hψ) (WithBot.coe_nonneg.mpr hb)))
  rw [coe_mul_add, coe_mul_add, add_add_add_comm, ← coe_add_mul ha hb, hab]
  simp [sp, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma face_le (t : α → K) (hσ : A.LocalSum σ) (hψ : A.LocalSum ψ)
    (r : ℝ) (h : ∀ i, t i ≠ 0 → r ≤ ψ i) :
    p.score A ({i | ψ i = r}.indicator t) σ ≤ p.score A t σ := by
  apply upper_split hp A
  intro ι _ _ j hj
  have ej i : ψ (j i) = r := by
    by_contra hn
    exact hj i (Set.indicator_of_notMem (show j i ∉ {i | ψ i = r} from hn) _)
  have : piece A ({i | ψ i = r}.indicator t) j = piece A t j := by
    classical
    funext k
    by_cases hk : k ∈ A.sector j
    swap; · simp [piece, hk]
    simp only [piece, Set.indicator_of_mem hk, tp_indicator]
    by_cases hn : tp t k = 0
    · simp [Set.indicator, hn]
    apply Set.indicator_of_mem
    intro i
    have hb i := h _ (tp_ne_zero.mp hn i)
    have eq := hψ.sum_eq hk
    simp only [finsum_eq_sum_of_fintype, ej] at eq
    exact ((Finset.sum_eq_sum_iff_of_le (fun i _ => hb i)).mp eq.symm i
      (Finset.mem_univ _)).symm
  rw [this]
  exact lower_split hp t j hσ

lemma site_scale (x : X) (t d : α → K)
    (hd : ∀ i j, A.eqAt x i j → d i = d j) (hσ : A.LocalSum σ) (hψ : A.LocalSum ψ)
    (h : ∀ i, t i ≠ 0 → τ.charge (d i) + σ i = ↑(ψ i)) :
    p.score A (fun i => d i * t i) σ = p.score A t ψ := by
  have eq {ι} [Fintype ι] (j : ι → α) (hj : ∀ i, t (j i) ≠ 0) :
      p.eval (fmt A ι) (piece A (fun i => d i * t i) j) + sp σ j =
      p.eval (fmt A ι) (piece A t j) + sp ψ j := by
    have : piece A (fun i => d i * t i) j = fun k => tp d j * piece A t j k := by
      funext k
      by_cases hk : k ∈ A.sector j
      swap; · simp [piece, hk]
      obtain ⟨e, he⟩ := hk x
      have : ∏ i, d (k i) = ∏ i, d (j i) :=
        Fintype.prod_equiv e _ _ fun i => hd _ _ (he i)
      simp [piece, hk, tp, Finset.prod_mul_distrib, this]
    rw [this, hp.smul, add_comm (τ.charge _), add_assoc]
    congr 1
    rw [tp, τ.charge_prod, sp, sp, WithBot.coe_sum, WithBot.coe_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => h _ (hj i)
  refine le_antisymm (upper_split hp A ?_) (upper_split hp A ?_)
  · intro _ _ _ j hj
    rw [eq j (fun i => right_ne_zero_of_mul (hj i))]
    exact lower_split hp _ _ hψ
  · intro _ _ _ j hj
    rw [← eq j hj]
    exact lower_split hp _ _ hσ

lemma pad {B : Format X β} {u : β → K} {ρ : β → ℝ} (f : α → β)
    (hf : Pads A t B u f) (hσ : A.LocalSum σ) (hρ : B.LocalSum ρ)
    (h : ∀ i, t i ≠ 0 → σ i = ρ (f i)) : p.score A t σ = p.score B u ρ := by
  have hit {ι : Type} (l : ι → β) (hl : ∀ i, u (l i) ≠ 0) : ∃ j, f ∘ j = l := by
    choose j hj using show ∀ i, ∃ a, f a = l i from fun i =>
      of_not_not fun hn => hl i (hf.zero _ hn)
    exact ⟨j, funext hj⟩
  have eq {ι} [Fintype ι] (j : ι → α) (hj : ∀ i, t (j i) ≠ 0) :
      p.eval (fmt A ι) (piece A t j) + sp σ j =
      p.eval (fmt B ι) (piece B u (f ∘ j)) + sp ρ (f ∘ j) := by
    congr 1
    · classical
      apply p.eval_pad fun k => f ∘ k
      · exact fun _ _ _ => forall_congr' fun _ => hf.fmt _ _ _
      · intro k
        have : f ∘ k ∈ B.sector (f ∘ j) ↔ k ∈ A.sector j :=
          forall_congr' fun _ => exists_congr fun _ => forall_congr' fun _ => hf.fmt _ _ _
        simp [piece, Set.indicator, this, tp, hf.coeff]
      · intro l hl
        have : tp u l = 0 := by
          by_contra hn
          exact hl (hit l (tp_ne_zero.mp hn))
        simp [piece, Set.indicator, this]
    · exact congrArg _ (Finset.sum_congr rfl fun i _ => h _ (hj i))
  refine le_antisymm (upper_split hp A ?_) (upper_split hp B ?_)
  · intro _ _ _ j hj
    rw [eq j hj]
    exact lower_split hp _ _ hρ
  · intro _ _ _ l hl
    obtain ⟨j, rfl⟩ := hit l hl
    simp only [Function.comp_apply, hf.coeff] at hl
    rw [← eq j hl]
    exact lower_split hp _ _ hσ

lemma equiv {B : Format X β} {u : β → K} {ρ : β → ℝ}
    (hσ : A.LocalSum σ) (hρ : B.LocalSum ρ) (e : α ≃ β)
    (fmt : ∀ x i j, B.eqAt x (e i) (e j) ↔ A.eqAt x i j)
    (coeff : ∀ i, u (e i) = t i) (h : ∀ i, σ i = ρ (e i)) :
    p.score A t σ = p.score B u ρ :=
  pad hp e ⟨fmt, coeff, fun b hn => (hn (e.surjective b)).elim⟩ hσ hρ fun i _ => h i

end OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof
