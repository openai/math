module

public import OAI.NumberTheory.Langlands.Tensor.Push

/-! # Bounds via entries -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K α β : Type} [Field K] [Finite α] [Finite β]
variable {τ : Tariff K} {A : Format X α} {B : Format X β}

theorem Test.Restricts.pushArray_support (hna : τ.side = 0)
    (t : α → K) (f : α → β)
    (h : ∀ x a a', t a ≠ 0 → t a' ≠ 0 → A.eqAt x a a' → B.eqAt x (f a) (f a')) :
    Test.Restricts τ (Test.mk A t) (Test.mk B (Tensor.pushArray f t)) := by
  let g : {a // t a ≠ 0} ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  have r : (A.pull g).Reads B (f ∘ g) :=
    fun x a a' => h x _ _ a.property a'.property
  have e : Test.mk (A.pull g) (t ∘ g) = Test.mk A t :=
    Test.pad g ⟨fun _ _ _ => Iff.rfl, fun _ => rfl,
      fun a ha => not_ne_iff.mp fun nz => ha ⟨⟨a,nz⟩,rfl⟩⟩
  have u : Tensor.pushArray (f ∘ g) (t ∘ g) = Tensor.pushArray f t := by
    funext b
    unfold Tensor.pushArray
    refine finsum_inj (fun i => ⟨g i.val,i.property⟩) ?_ (fun _ => rfl) ?_
    · exact fun _ _ e => Subtype.ext (g.injective (Subtype.mk.inj e))
    · rintro ⟨a,ha⟩ hn
      exact not_ne_iff.mp fun nz => hn ⟨⟨⟨a,nz⟩,ha⟩,rfl⟩
  rw [← e, ← u]
  exact .pushArray hna r _

namespace Price

variable {p : Price X K}

theorem MatrixLaw.pushArray_support (hp : p.MatrixLaw τ) (hna : τ.side = 0)
    (t : α → K) (f : α → β)
    (h : ∀ x a a', t a ≠ 0 → t a' ≠ 0 → A.eqAt x a a' → B.eqAt x (f a) (f a')) :
    p.eval B (Tensor.pushArray f t) ≤ p.eval A t :=
  hp.of_restricts (.pushArray_support hna t f h)

theorem MatrixLaw.mask (hp : p.MatrixLaw τ) {P} (h : A.IsBox P)
    (t : α → K) :
    p.eval A (P.indicator t) ≤ p.eval A t := by
  classical
  exact hp.box h t

theorem eval_spike_base (p : Price X K) (A : Format X α)
    (t : α → K) (i) (h : ∀ j ≠ i, t j = 0) :
    p.eval A t = p.eval .triv (fun _ : Unit => t i) :=
  Eq.symm (p.eval_pad (fun _ => i) (by simp) (fun _ => rfl)
    (fun j hj => h j (fun e => hj ⟨(),e.symm⟩)))

namespace WeakLaw

theorem spike (hp : p.WeakLaw τ) (A : Format X α)
    (t : α → K) (i) (h : ∀ j ≠ i, t j = 0) :
    p.eval A t = τ.charge (t i) :=
  (p.eval_spike_base A t i h).trans (hp.scalar _)

theorem entry_le (hp : p.WeakLaw τ) (A : Format X α)
    (t : α → K) (i) :
    τ.charge (t i) ≤ p.eval A t := by
  have h := hp.mask (A := A) (.singleton i) t
  rw [hp.spike _ _ i (fun j h => by simp [h])] at h
  simpa using h

theorem entries_upper (hp : p.WeakLaw τ) {s : Finset X} (hs : s.Nonempty) (hA : A.On s)
    (t : α → K) :
    p.eval A t ≤ soft (p.width τ s + (s.card + 1) * τ.side)
      (fun i => τ.charge (t i)) := by
  classical
  let u (i j : α) := if j = i then t j else 0
  have e (i) : p.eval A (u i) = τ.charge (t i) := by
    rw [hp.spike _ _ i (fun _ h => ite_eq_right h)]
    simp
  have h := hp.sum_le s hs hA u
  have eq : (fun j => ∑ᶠ i, u i j) = t := by
    funext j
    rw [finsum_eq_single _ j]
    · exact ite_eq_left rfl
    · exact fun _ h => ite_eq_right (Ne.symm h)
  simpa only [e,eq] using h

end WeakLaw
end Price
end OAI.NumberTheory.Langlands.Tensor
