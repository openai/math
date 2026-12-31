module

public import OAI.NumberTheory.Langlands.Tensor.Move
import OAI.NumberTheory.Langlands.Tensor.Copy.Step

/-!
# Copy cost

A tag at the points of S can be made available on a superset T at
the *incremental* width cost. Consequently width has decreasing
increments (starting from a nonempty set). Nonarchimedean case.

See `Tensor.Copy.Step` for the construction and
`Mask` for integral interpolation.
-/

noncomputable section

public section

namespace OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw

variable {X K : Type} [Field K] {p : Price X K} {τ : Tariff K}

section

variable {α β : Type} [Finite α] [Finite β]

/-- Power with shared tag. -/
theorem pow_tag (hp : p.WeakLaw τ) {s : Finset X} (hs : s.Nonempty)
    (A : Format X α) (t : β × α → K) (n : ℕ) :
    p.eval ((Format.diag (α := Fin n → β) s hs).prod (A.pow n))
        (fun r => tpow t n (fun i => (r.1 i,r.2 i))) =
      ↑n * p.eval ((Format.diag s hs).prod A) t := by
  rw [← hp.eval_pow]
  let e : (Fin n → β) × (Fin n → α) ≃ (Fin n → β × α) :=
    ⟨fun r i => (r.1 i,r.2 i),fun z => (fun i => (z i).1,fun i => (z i).2),
      fun _ => rfl,fun _ => rfl⟩
  refine p.eval_equiv e ?_ (fun _ => rfl)
  intro x a b
  simp only [Format.pow, Format.pi_eqAt, Format.prod_eqAt, Format.diag_eqAt]
  exact ⟨fun h => ⟨fun hx => funext fun i => (h i).1 hx, fun i => (h i).2⟩,
    fun h i => ⟨fun hx => congrFun (h.1 hx) i,h.2 i⟩⟩

theorem copy_insert [DecidableEq X] (hp : p.WeakLaw τ) (hna : τ.side = 0)
    {s : Finset X} (hs : s.Nonempty) (y : X)
    (A : Format X α) (t : β × α → K) :
    p.eval ((Format.diag (insert y s) (Finset.insert_nonempty ..)).prod A) t ≤
      p.eval ((Format.diag s hs).prod A) t +
        ↑((p.width τ (insert y s) - p.width τ s) * Real.log (Nat.card β)) := by
  cases isEmpty_or_nonempty β
  · rw [hp.bot_iff.mpr (Subsingleton.elim ..)]
    exact bot_le
  apply price_amortize_const (p.width τ (insert y s) * Real.log (Copy.overhead s))
  intro n _
  have h := Copy.copy_step hp hna (A.pow n) hs y
    (fun r => tpow t n (fun i => (r.1 i,r.2 i))) (β := Fin n → β)
  rw [hp.pow_tag, hp.pow_tag, Nat.card_fun, Nat.card_fin, Nat.cast_pow,
    Real.log_pow, mul_left_comm _ (n:ℝ), WithBot.coe_mul (n:ℝ),
    WithBot.coe_natCast] at h
  rwa [← WithBot.coe_natCast, coe_mul_add, WithBot.coe_natCast]

/-- Copy a tag to additional sites. -/
theorem copy (hp : p.WeakLaw τ) (hna : τ.side = 0)
    {s t : Finset X} (hs : s.Nonempty) (hst : s ⊆ t)
    (A : Format X α) (a : β × α → K) :
    p.eval ((Format.diag t (hs.mono hst)).prod A) a ≤
      p.eval ((Format.diag s hs).prod A) a +
        ↑((p.width τ t - p.width τ s) * Real.log (Nat.card β)) := by
  classical
  let P (u : Finset X) := ∀ (hu : u.Nonempty),
    p.eval ((Format.diag u hu).prod A) a ≤
      p.eval ((Format.diag s hs).prod A) a +
        ↑((p.width τ u - p.width τ s) * Real.log (Nat.card β))
  have step (r : Finset X) : P (r ∪ s) := by
    induction r using Finset.induction_on with
    | empty => rw [Finset.empty_union]; simp [P]
    | @insert y r _ ih =>
      rw [Finset.insert_union]
      intro _
      have hr := hs.mono (Finset.subset_union_right (s₁ := r))
      refine (hp.copy_insert hna hr y A a).trans ((add_le_add_left (ih hr) _).trans_eq ?_)
      rw [add_assoc, ← WithBot.coe_add, ← add_mul]
      have (u v w : ℝ) : v-u+(w-v) = w-u := by ring
      rw [this]
  have : P t := by simpa [Finset.union_eq_left.mpr hst] using step t
  exact this _

end

/-- Width is submodular on intersecting sets. -/
theorem width_submodular [DecidableEq X] (hp : p.WeakLaw τ) (hna : τ.side = 0)
    (s t : Finset X) (h : (s ∩ t).Nonempty) :
    p.width τ (s ∪ t) + p.width τ (s ∩ t) ≤ p.width τ s + p.width τ t := by
  have hs := h.mono Finset.inter_subset_left
  have ht := h.mono Finset.inter_subset_right
  let A := Format.diag (α := Bool) t ht
  let a : Bool × Bool → K := fun r => if r.1 = r.2 then 1 else 0
  have e (r : Finset X) (hr : r.Nonempty) :
      p.eval ((Format.diag r hr).prod A) a =
        ↑((p.width τ (r ∪ t) + τ.side) * Real.log 2) := by
    rw [← hp.diag_bit _ (hr.mono Finset.subset_union_left)]
    symm
    refine p.eval_pad (fun i => (i,i)) ?_ (fun _ => ite_eq_left rfl) ?_
    · simp [A,or_imp]
    · rintro ⟨i,j⟩ hn
      exact ite_eq_right (fun (e : i = j) => hn ⟨i,Prod.ext rfl e⟩)
  have k := hp.copy hna h Finset.inter_subset_left A a
  have two : (Nat.card Bool : ℝ) = 2 := by simp [Nat.card_eq_fintype_card]
  rw [e, e, two, Finset.union_eq_right.mpr Finset.inter_subset_right,
    ← WithBot.coe_add, WithBot.coe_le_coe, ← add_mul,
    mul_le_mul_iff_of_pos_right (Real.log_pos (by norm_num))] at k
  linarith

end OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw
