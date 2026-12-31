module

public import OAI.NumberTheory.Langlands.Tensor.Contract
public import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product
public import OAI.NumberTheory.Langlands.Tensor.Format.Local

/-! # Pure tensors, coefficient tensors -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K α : Type} [Field K]

namespace Format

def IsFull.codeEquiv {A : Format X α} (h : A.IsFull) [Nonempty α]
    {s} (hA : A.On s) : α ≃ (∀ i : s, A.Key i) :=
  Equiv.ofBijective (A.code Subtype.val)
    ⟨hA.encodes_code.injective, h.surjective_code _ Subtype.val_injective⟩

/-- Factorization of a separable array on a full format. -/
theorem Sep.factor {A : Format X α} {t : α → K}
    (h : A.Sep t) (hf : A.IsFull) {s} (hA : A.On s) :
    ∃ (c : K) (u : ∀ i : s, A.Key i → K),
      ∀ a, t a = c * ∏ i : s, u i (A.key i a) := by
  classical
  by_cases hz : t = 0
  · exact ⟨0,0,fun _ => by simp [hz]⟩
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hz
  change t b ≠ 0 at hb
  have ex (i : s) (k : A.Key i) :
      ∃ c, A.key i c = k ∧ ∀ y, y ≠ (i:X) → A.eqAt y c b := by
    obtain ⟨a,rfl⟩ := A.surjective_key i k
    simp only [key_eq]
    exact hf i a b
  choose e he hother using ex
  let u (i : s) (k : A.Key i) := t (e i k) / t b
  have eq (l : Finset s) : ∀ a, (∀ i : s, i ∉ l → A.eqAt i a b) →
      t a = t b * ∏ i ∈ l, u i (A.key i a) := by
    induction l using Finset.induction_on with
    | empty =>
      intro a ha
      have : a = b := by
        apply A.sep
        intro x
        by_cases hx : x ∈ s
        · exact ha ⟨x,hx⟩ (Finset.notMem_empty _)
        exact hA hx a b
      simp [this]
    | @insert i l hi ih =>
      intro a ha
      obtain ⟨c,hc,ho⟩ := hf i b a
      have hmix := h i a b (e i (A.key i a)) c
        ⟨(A.key_eq ..).mp (he ..), hother i _⟩ ⟨hc,ho⟩
      have hih : t c = t b * ∏ j ∈ l, u j (A.key j a) := by
        have : ∀ j : s, j ∉ l → A.eqAt j c b := by
          intro j hj
          by_cases hji : j = i
          · exact hji ▸ hc
          exact Format.eqAt_trans (ho _ (fun h => hji (Subtype.ext h)))
            (ha j (by simpa [hji] using hj))
        rw [ih c this]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [(A.key_eq ..).mpr (ho j (fun h => hi ((Subtype.ext h) ▸ hj)))]
      rw [Finset.prod_insert hi, mul_left_comm, ← hih]
      change t a = (_ / t b) * t c
      rw [div_mul_eq_mul_div, eq_div_iff hb]
      exact hmix
  exact ⟨t b,u,fun a => eq _ a (by simp)⟩

end Format

namespace Price.WeakLaw

variable [Finite α] {p : Price X K} {τ : Tariff K} {A : Format X α}

theorem sep (hp : p.WeakLaw τ) (hA : A.IsFull) {t : α → K} (ht : A.Sep t) :
    p.eval A t = τ.vec t := by
  cases isEmpty_or_nonempty α
  · have e : t = 0 := Subsingleton.elim ..
    exact (hp.bot_iff.mpr e).trans (τ.vec_eq_bot.mpr e).symm
  obtain ⟨c,u,hu⟩ := ht.factor hA A.on_support
  let e := hA.codeEquiv A.on_support
  have eq (a) : c * tpi u (e a) = t a := by
    rw [tpi, finprod_eq_prod_of_fintype]
    exact (hu a).symm
  let B : Format X (∀ i : A.support, A.Key i) := .legs Subtype.val
  have he : p.eval A t = p.eval B (fun b => c * tpi u b) :=
    p.eval_equiv e A.on_support.encodes_code eq
  have hv : τ.vec t = τ.vec (fun b => c * tpi u b) :=
    τ.vec_equiv e eq
  rw [he, hv, hp.smul, τ.vec_smul]
  simp only [B, Format.legs, hp.pi, hp.single, τ.vec_pi]

theorem full_const (hp : p.WeakLaw τ) (hA : A.IsFull) (c : K) :
    p.eval A (fun _ => c) = τ.vec (fun _ : α => c) :=
  hp.sep hA (fun _ _ _ _ _ _ _ => rfl)

theorem full_one_le (hp : p.WeakLaw τ) (hA : A.IsFull) :
    p.eval A (fun _ => 1) ≤ ↑(τ.side * Real.log (Nat.card α)) := by
  rw [hp.full_const hA, τ.vec_eq, ← zero_add (↑(τ.side * Real.log (Nat.card α)) : WithBot ℝ)]
  exact soft_le τ.side_nonneg (fun _ => τ.charge_one.le)

variable {β : Type} [Finite β] {B : Format X β} {M : Matrix β α K} {c : WithBot ℝ}

/-- Compare a uniform cost with the price of the coefficient tensor. -/
theorem coeff_le (hp : p.WeakLaw τ) (hA : A.IsFull)
    (h : p.CostLE A B M c) :
    p.eval (B.prod A) (fun i => M i.1 i.2) ≤ ↑(τ.side * Real.log (Nat.card α)) + c := by
  classical
  let t : α × α → K := fun i => if i.1 = i.2 then 1 else 0
  have e : act M t = fun i => M i.1 i.2 := by
    funext i
    rw [act, finsum_eq_single _ i.2]
    · simp [t]
    · intro a ha
      simp [t,ha]
  have v : p.eval A (fun _ => 1) = p.eval (A.prod A) t := by
    refine p.eval_pad (fun a => (a,a)) (fun _ _ _ => by simp)
      (fun _ => ite_eq_left rfl) ?_
    rintro ⟨a,b⟩ hab
    exact ite_eq_right (show a ≠ b from fun eq => hab ⟨a,Prod.ext rfl eq⟩)
  rw [← e]
  exact (h A t).trans (add_le_add_left (v.ge.trans (hp.full_one_le hA)) _)

theorem coeff_cost_iff (hp : p.WeakLaw τ) (hna : τ.side = 0) (hA : A.IsFull) :
    p.CostLE A B M c ↔ p.eval (B.prod A) (fun i => M i.1 i.2) ≤ c := by
  constructor
  · intro h
    simpa [hna] using hp.coeff_le hA h
  · intro h
    exact (hp.coeff_cost hna A B M).mono h

end Price.WeakLaw
end OAI.NumberTheory.Langlands.Tensor
