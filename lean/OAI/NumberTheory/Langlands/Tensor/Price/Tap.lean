module

public import OAI.NumberTheory.Langlands.Tensor.Price.Compare

/-!
# Tapping an index at more sites

Passes an unscored increase bound through valid scores.
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {X K α : Type} [Field K]

private theorem smul_aux (n : ℕ) (x : WithBot ℝ) (r : ℝ) :
    n * x + ↑((n : ℝ) * r) = n * (x + ↑r) := by
  rw [← WithBot.coe_natCast]
  generalize (n : ℝ) = a
  cases x
  · rcases eq_or_ne a 0 with rfl | h
    · simp
    · simp [h]
  · rw [← WithBot.coe_mul, ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_mul,
      mul_add]

/-- General comparison: `B` has more information at each site; we have
a bound on the unscored price increment (for powers of the formats). -/
theorem Law.score_le_add [ScoreAPI] {p : Price X K} {τ} (hp : p.Law τ)
    [Finite α] {A B : Format X α} {σ} (hσ : A.LocalSum σ)
    (hAB : ∀ x i j, B.eqAt x i j → A.eqAt x i j)
    (r : ℝ) (h : ∀ {ι : Type} [Finite ι] [Nonempty ι] (u : (ι → α) → K),
      p.eval (Format.pi fun _ => B) u ≤
        p.eval (Format.pi fun _ => A) u + ↑((Nat.card ι : ℝ) * r))
    (t : α → K) :
    p.score B t σ ≤ p.score A t σ + ↑r := by
  have hB : B.LocalSum σ := hσ.comp id fun x => ⟨x, hAB x⟩
  apply (hp.score.sector_id _ hB _).mpr
  intro ι _ _ j
  have h₁ := (hp.score.sector_id t hσ _).mp le_rfl j
  have hs : B.sector j ⊆ A.sector j := by
    intro k hk x
    obtain ⟨e,he⟩ := hk x
    exact ⟨e, fun i => hAB x _ _ (he i)⟩
  have h₂ := hp.score.mask_le (B.sector_isBox j)
    ((A.sector j).indicator fun k => ∏ᶠ i, t (k i)) (fun _ => 0)
  rw [hp.score.const, hp.score.const, WithBot.coe_zero, add_zero, add_zero,
    Set.indicator_indicator, Set.inter_eq_left.mpr hs] at h₂
  apply (add_le_add (h₂.trans (h _)) le_rfl).trans
  rw [add_right_comm, ← smul_aux]
  exact add_le_add h₁ le_rfl

/-- Tapping prices with valid scores, given the corresponding
unscored tapping bound on all tensors for these site sets. -/
theorem Law.score_tap [ScoreAPI] {p : Price X K} {τ} (hp : p.Law τ)
    {s t : Finset X} (hs : s.Nonempty) (hst : s ⊆ t)
    (h : ∀ {α β} [Finite α] [Finite β] (A : Format X α) (a : β × α → K),
      p.eval ((Format.diag t (hs.mono hst)).prod A) a ≤
        p.eval ((Format.diag s hs).prod A) a +
        ↑((p.width τ t - p.width τ s) * Real.log (Nat.card β)))
    {β} [Finite α] [Finite β] {A : Format X α} (a : β × α → K)
    {σ} (hσ : ((Format.diag s hs).prod A).LocalSum σ) :
    p.score ((Format.diag t (hs.mono hst)).prod A) a σ ≤
      p.score ((Format.diag s hs).prod A) a σ +
      ↑((p.width τ t - p.width τ s) * Real.log (Nat.card β)) := by
  apply hp.score_le_add hσ
  · exact fun _ _ _ hxy => ⟨fun hx => hxy.1 (hst hx), hxy.2⟩
  intro ι _ _ u
  let e := Equiv.arrowProdEquivProdArrow ι (fun _ => β) (fun _ => α)
  let A' := Format.pi (fun _ : ι => A)
  have he (v : Finset X) (hv : v.Nonempty) :
      p.eval (Format.pi fun _ => (Format.diag v hv).prod A) u =
        p.eval ((Format.diag v hv).prod A') (u ∘ e.symm) :=
    p.eval_equiv e (fun x i j =>
      ⟨fun h₁ k => ⟨fun hx => congrFun (h₁.1 hx) k, h₁.2 k⟩,
       fun h₂ => ⟨fun hx => funext fun k => (h₂ k).1 hx, fun k => (h₂ k).2⟩⟩)
      (fun i => congrArg u (e.symm_apply_apply i))
  rw [he, he, mul_left_comm]
  have hh := h A' (u ∘ e.symm)
  rw [Nat.card_fun, Nat.cast_pow, Real.log_pow] at hh
  exact hh

end OAI.NumberTheory.Langlands.Tensor.Price
