module

public import OAI.NumberTheory.Langlands.Tensor.Matrix

/-! # Charges for submatrices and blocks -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {α β γ δ ι K : Type} [Field K]
variable [Finite α] [Finite β] [Finite γ] [Finite δ] [Finite ι]

theorem finsum_inj {L : Type*} [AddCommMonoid L] {f : α → L} {g : β → L}
    (e : α → β) (he : Function.Injective e)
    (h : ∀ a, f a = g (e a)) (hz : ∀ b ∉ Set.range e, g b = 0) :
    ∑ᶠ a, f a = ∑ᶠ b, g b := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Fintype.sum_of_injective e he f g hz h

namespace Tariff

variable (τ : Tariff K)

theorem vec_sub (f : α → β) (hf : Function.Injective f) (t : β → K) :
    τ.vec (t ∘ f) ≤ τ.vec t := by
  rw [vec_eq, vec_eq]
  exact soft_mono_of_injective _ f hf (fun _ => le_rfl)

theorem vec_group (f : α → ι) (t : α → K) :
    τ.vec t = soft τ.side (fun i => τ.vec (fun a : {a // f a = i} => t a)) := by
  simp only [vec_eq]
  exact soft_group _ _ f

theorem op_submatrix (M : Matrix β α K) {e : δ → β} {f : γ → α}
    (he : Function.Injective e) (hf : Function.Injective f) :
    τ.op (M.submatrix e f) ≤ τ.op M := by
  apply τ.op_le_iff.mpr
  intro t
  have v : τ.vec t = τ.vec (pad f t) :=
    τ.vec_pad f hf (pad_apply hf t) (fun _ => pad_zero _)
  have w : onVec (M.submatrix e f) t = (onVec M (pad f t)) ∘ e := by
    funext i
    refine finsum_inj f hf (fun a => by rw [pad_apply hf]; rfl) ?_
    intro b hb
    rw [pad_zero _ hb, mul_zero]
  change τ.vec (onVec _ t) ≤ _
  rw [w, v]
  exact (τ.vec_sub e he _).trans (τ.vec_onVec ..)

theorem op_blocks {M : Matrix β α K} {c : WithBot ℝ}
    (f : α → ι) (g : β → ι)
    (z : ∀ b a, g b ≠ f a → M b a = 0)
    (h : ∀ i, τ.op (M.submatrix (fun b : {b // g b = i} => b.val)
        (fun a : {a // f a = i} => a.val)) ≤ c) :
    τ.op M ≤ c := by
  apply τ.op_le_iff.mpr
  intro t
  rw [τ.vec_group f t, τ.vec_group g, ← soft_const_add]
  apply soft_mono
  intro i
  convert τ.op_le_iff.mp (h i) _ using 1
  congr 1
  funext b
  symm
  refine finsum_inj Subtype.val Subtype.val_injective (fun _ => rfl) ?_
  intro a ha
  have : g b.val ≠ f a := fun e => ha ⟨⟨a,e.symm.trans b.property⟩,rfl⟩
  rw [z _ _ this, zero_mul]

theorem op_disjoint {M : Matrix β α K} {c : WithBot ℝ}
    (d : ∀ ⦃b b' a⦄, M b a ≠ 0 → M b' a ≠ 0 → b = b')
    (h : ∀ b, τ.vec (M b) ≤ c) :
    τ.op M ≤ c := by
  classical
  cases isEmpty_or_nonempty β
  · exact ((τ.op_eq_bot.mpr (Matrix.ext fun b => isEmptyElim b)).le.trans bot_le)
  have : ∀ a, ∃ b, ∀ b', M b' a ≠ 0 → b' = b := by
    intro a
    by_cases e : ∃ b, M b a ≠ 0
    · obtain ⟨b,hb⟩ := e
      exact ⟨b,fun _ h' => d h' hb⟩
    exact ⟨Classical.arbitrary _,fun b h' => (e ⟨b,h'⟩).elim⟩
  choose f hf using this
  apply τ.op_blocks f id
  · intro b a ne
    exact not_ne_iff.mp fun nz => ne (hf a b nz)
  intro b
  refine (τ.op_le_vec _).trans ?_
  let p := {x // id x = b}
  have : Subsingleton p :=
    ⟨fun i j => Subtype.ext (i.property.trans j.property.symm)⟩
  rw [τ.vec_slices, soft_singleton _ _ (⟨b,rfl⟩ : p)]
  exact (τ.vec_sub _ Subtype.val_injective (M b)).trans (h b)

theorem op_monomial {M : Matrix β α K} {c : WithBot ℝ}
    (d : ∀ ⦃b b' a⦄, M b a ≠ 0 → M b' a ≠ 0 → b = b')
    (d' : ∀ ⦃b a a'⦄, M b a ≠ 0 → M b a' ≠ 0 → a = a')
    (h : ∀ b a, τ.charge (M b a) ≤ c) :
    τ.op M ≤ c := by
  apply τ.op_disjoint d
  intro b
  by_cases e : M b = 0
  · rw [e, vec_zero]
    exact bot_le
  obtain ⟨a,ha⟩ := Function.ne_iff.mp e
  rw [τ.vec_single a _ (fun j hj => not_ne_iff.mp fun nz => hj (d' nz ha))]
  exact h b a

theorem op_nonarch_le (hna : τ.side = 0) {M : Matrix β α K} {c : WithBot ℝ} :
    τ.op M ≤ c ↔ ∀ b a, τ.charge (M b a) ≤ c := by
  rw [op_nonarch τ hna, vec_le_nonarch τ hna]
  exact Prod.forall

end Tariff
end OAI.NumberTheory.Langlands.Tensor
