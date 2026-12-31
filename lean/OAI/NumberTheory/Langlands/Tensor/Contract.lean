module

public import OAI.NumberTheory.Langlands.Tensor.Push

/-! # Contracting two copies of the same legs -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K α γ : Type} [Field K]

/-- Contract two copies of the same format. -/
def contract (t : α × α × γ → K) (c : γ) : K :=
  ∑ᶠ a, t (a,a,c)

/-- A simple size bound for formats: sum of log dimensions at all active sites. -/
def Format.logKey (A : Format X α) : ℝ :=
  ∑ x ∈ A.support, Real.log (Nat.card (A.Key x))

theorem Format.logKey_on {A : Format X α} {s} (h : A.On s) :
    A.logKey = ∑ x ∈ s, Real.log (Nat.card (A.Key x)) := by
  apply Finset.sum_subset (on_iff.mp h)
  intro x _ hx
  have := (A.subsingleton_key_iff x).mpr hx
  cases isEmpty_or_nonempty (A.Key x) <;> simp [Nat.card_unique]

theorem pushArray_snd (t : α × γ → K) (c) :
    pushArray Prod.snd t c = ∑ᶠ a, t (a,c) := by
  symm
  unfold pushArray
  refine finsum_eq_of_bijective (fun a => ⟨(a,c),rfl⟩) ?_ (fun _ => rfl)
  constructor
  · intro a b e; cases e; rfl
  · rintro ⟨⟨a,c⟩,rfl⟩; exact ⟨a,rfl⟩

variable [Finite α] [Finite γ] {τ : Tariff K} {p : Price X K}

namespace Test.Restricts

theorem discard (hna : τ.side = 0) (A : Format X α) (C : Format X γ)
    (t : α × γ → K) :
    Restricts τ (Test.mk (A.prod C) t) (Test.mk C (fun c => ∑ᶠ a, t (a,c))) := by
  have h : (A.prod C).Reads C Prod.snd := fun _ _ _ => And.right
  simp_rw [← pushArray_snd]
  exact .pushArray hna h t

theorem same (A : Format X α) (C : Format X γ) (t : α × α × γ → K) :
    Restricts τ (Test.mk (A.prod (A.prod C)) t)
      (Test.mk (A.prod C) (fun p => t (p.1,p.1,p.2))) := by
  let f : α × γ ↪ α × α × γ :=
    ⟨fun p => (p.1,p.1,p.2), fun _ _ e => congrArg (@Prod.snd α (α × γ)) e⟩
  have eq : A.prod C = (A.prod (A.prod C)).pull f := by
    ext x a b
    simp [f]
  conv => arg 3; rw [eq]
  apply Test.Restricts.box_pull f _ t
  rintro ⟨a,b,c⟩ h
  have e : a = b := by
    apply A.sep
    intro x
    obtain ⟨_,⟨⟨d,g⟩,rfl⟩,r,s,_⟩ := h x
    exact (A.equiv x).trans r ((A.equiv x).symm s)
  cases e
  exact ⟨(a,c),rfl⟩

theorem contract (hna : τ.side = 0) (A : Format X α) (C : Format X γ)
    (t : α × α × γ → K) :
    Restricts τ (Test.mk (A.prod (A.prod C)) t) (Test.mk C (contract t)) :=
  (same A C t).trans (.discard hna A C _)

end Test.Restricts

namespace Price.MatrixLaw

theorem discard (hp : p.MatrixLaw τ) (A : Format X α) (C : Format X γ)
    (t : α × γ → K) :
    p.eval C (fun c => ∑ᶠ a, t (a,c)) ≤ p.eval (A.prod C) t + ↑(τ.side * A.logKey) := by
  classical
  let s := A.support ∪ C.support
  have hA : A.On s := A.on_support.mono Finset.subset_union_left
  have hC : C.On s := C.on_support.mono Finset.subset_union_right
  have h : (A.prod C).Reads C Prod.snd := fun _ _ _ => And.right
  simp_rw [← pushArray_snd, Format.logKey_on hA, Finset.mul_sum]
  have hp' : (A.prod C).On s := fun _ hx _ _ => ⟨hA hx _ _, hC hx _ _⟩
  apply hp.push_le h hp' hC (fun x => Nat.card (A.Key x)) _ t
  intro x _
  exact h.fiber_card_le (fun i => A.key x i.1)
    (fun _ _ e k => ⟨(A.key_eq ..).mp k,e⟩)

theorem same (hp : p.MatrixLaw τ) (A : Format X α) (C : Format X γ)
    (t : α × α × γ → K) :
    p.eval (A.prod C) (fun i => t (i.1,i.1,i.2)) ≤ p.eval (A.prod (A.prod C)) t :=
  hp.of_restricts (.same A C t)

theorem contract_le (hp : p.MatrixLaw τ) (A : Format X α) (C : Format X γ)
    (t : α × α × γ → K) :
    p.eval C (contract t) ≤ p.eval (A.prod (A.prod C)) t + ↑(τ.side * A.logKey) :=
  (hp.discard A C (fun i => t (i.1,i.1,i.2))).trans
    (add_le_add_left (hp.same A C t) _)

theorem contract (hp : p.MatrixLaw τ) (hna : τ.side = 0)
    (A : Format X α) (C : Format X γ) (t : α × α × γ → K) :
    p.eval C (contract t) ≤ p.eval (A.prod (A.prod C)) t :=
  hp.of_restricts (.contract hna A C t)

end Price.MatrixLaw

variable {β : Type} [Finite β]

namespace Price.WeakLaw

theorem coeff_cost_le (hp : p.WeakLaw τ) (A : Format X α) (B : Format X β)
    (M : Matrix β α K) :
    p.CostLE A B M
      (p.eval (B.prod A) (fun i => M i.1 i.2) + ↑(τ.side * A.logKey)) := by
  intro d _ C t
  let u : α × α × β × d → K := fun i => M i.2.2.1 i.1 * t (i.2.1,i.2.2.2)
  change p.eval (B.prod C) (contract u) ≤ _
  have eq : p.eval (A.prod (A.prod (B.prod C))) u =
      p.eval (A.prod C) t + p.eval (B.prod A) (fun i => M i.1 i.2) := by
    rw [add_comm, ← hp.prod]
    let e : α × α × β × d ≃ (β × α) × α × d :=
      ⟨fun i => ((i.2.2.1,i.1),i.2.1,i.2.2.2),
       fun i => (i.1.2,i.2.1,i.1.1,i.2.2),fun _ => rfl,fun _ => rfl⟩
    refine p.eval_equiv e ?_ (fun _ => rfl)
    simp [e,and_assoc,and_left_comm]
  rw [← add_assoc, ← eq]
  exact hp.contract_le A _ u

theorem coeff_cost (hp : p.WeakLaw τ) (hna : τ.side = 0)
    (A : Format X α) (B : Format X β) (M : Matrix β α K) :
    p.CostLE A B M (p.eval (B.prod A) (fun i => M i.1 i.2)) := by
  simpa [hna] using hp.coeff_cost_le A B M

end Price.WeakLaw
end OAI.NumberTheory.Langlands.Tensor
