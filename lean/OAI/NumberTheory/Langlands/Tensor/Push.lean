module

public import OAI.NumberTheory.Langlands.Tensor.Box

/-! # Pushing entries forward by a deterministic sitewise rule -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K α β : Type}

namespace Format

/-- Forward map on rows is readable sitewise. -/
def Reads (A : Format X α) (B : Format X β) (f : α → β) : Prop :=
  ∀ x a a', A.eqAt x a a' → B.eqAt x (f a) (f a')

variable {A : Format X α} {B : Format X β} {f : α → β}

def Reads.keyMap (h : A.Reads B f) (x : X) : A.Key x → B.Key x :=
  A.byKey x (fun a => B.key x (f a)) fun a b e => (B.key_eq ..).mpr (h x a b e)

@[simp] theorem Reads.keyMap_key (h : A.Reads B f) (x : X) (a) :
    h.keyMap x (A.key x a) = B.key x (f a) := rfl

/-- A handy criterion to bound fibers: an extra label, together with
the output key, determines the input key. -/
theorem Reads.fiber_card_le (h : A.Reads B f) {x : X} {δ : Type} [Finite δ]
    (l : α → δ)
    (hl : ∀ a a', B.eqAt x (f a) (f a') → l a = l a' → A.eqAt x a a') (j) :
    Nat.card {i // h.keyMap x i = j} ≤ Nat.card δ := by
  choose r hr using A.surjective_key x
  apply Nat.card_le_card_of_injective (fun i => l (r i.val))
  rintro ⟨i,hi⟩ ⟨k,hk⟩ (e : l (r i) = l (r k))
  apply Subtype.ext
  change i = k
  rw [← hr i, ← hr k, Format.key_eq]
  apply hl _ _ _ e
  rw [← Format.key_eq, ← h.keyMap_key, ← h.keyMap_key, hr, hr, hi, hk]

end Format

variable [Field K]

def pushArray (f : α → β) (t : α → K) (b : β) : K :=
  ∑ᶠ a : {a // f a = b}, t a

open Classical in
def pushM (f : α → β) : Matrix β α K :=
  .of fun b a => if f a = b then 1 else 0

@[simp] theorem pushM_apply (f : α → β) (b a) [Decidable (f a = b)] :
    pushM (K := K) f b a = if f a = b then 1 else 0 := by
  unfold pushM
  by_cases h : f a = b <;> simp [h]

@[simp] theorem pushArray_id (t : α → K) : pushArray id t = t := by
  funext a
  rw [pushArray, finsum_eq_single _ ⟨a,rfl⟩]
  rintro ⟨b,rfl⟩ h
  exact (h rfl).elim

theorem onVec_pushM [Finite α] (f : α → β) (t : α → K) :
    onVec (pushM f) t = pushArray f t := by
  classical
  funext b
  symm
  refine finsum_inj Subtype.val Subtype.val_injective (fun a => ?_) ?_
  · rw [pushM_apply, ite_eq_left a.property, one_mul]
  · intro a ha
    have : f a ≠ b := fun e => ha ⟨⟨a,e⟩,rfl⟩
    rw [pushM_apply, ite_eq_right this, zero_mul]

variable {A : Format X α} {B : Format X β} {f : α → β}

theorem Format.Reads.simulates (h : A.Reads B f) {s} (hB : B.On s) :
    Simulates (piM (fun x : s => pushM (h.keyMap x))) (pushM (K := K) f)
      (A.code Subtype.val) (B.code Subtype.val) := by
  classical
  let M := piM (fun x : s => pushM (K := K) (h.keyMap x))
  have m (j a) : M j (A.code Subtype.val a) =
      if B.code Subtype.val (f a) = j then 1 else 0 := by
    simp only [M, piM_apply, finprod_eq_prod_of_fintype, pushM_apply,
      Format.code_apply, Format.Reads.keyMap_key]
    split
    · subst j
      simp
    · rename_i ne
      obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
      exact Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)
  unfold M at m
  constructor
  · intro b a
    rw [m, pushM_apply]
    simp only [hB.encodes_code.injective.eq_iff]
  · intro j hj a
    rw [m, ite_eq_right (fun e => hj ⟨f a,e⟩)]

variable [Finite α] [Finite β]

theorem Tariff.op_pushM (τ : Tariff K) {n : ℕ}
    (h : ∀ b, Nat.card {a // f a = b} ≤ n) :
    τ.op (pushM f) ≤ ↑(τ.side * Real.log n) := by
  classical
  apply τ.op_disjoint
  · intro b c a hb hc
    simp only [pushM_apply] at hb hc
    have e : f a = b := not_not.mp fun ne => hb (ite_eq_right ne)
    exact e.symm.trans (not_not.mp fun ne => hc (ite_eq_right ne))
  intro b
  have : τ.vec (pushM f b) = τ.vec (fun _ : {a // f a = b} => (1 : K)) := by
    symm
    apply τ.vec_pad Subtype.val Subtype.val_injective
    · intro a
      rw [pushM_apply, ite_eq_left a.property]
    · intro a ha
      rw [pushM_apply, ite_eq_right (fun e => ha ⟨⟨a,e⟩,rfl⟩)]
  rw [this, vec_eq]
  cases isEmpty_or_nonempty {a // f a = b}
  · rw [soft_empty]; exact bot_le
  rw [soft_const τ.side_nonneg, τ.charge_one, zero_add]
  exact WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
    (Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr (h b))) τ.side_nonneg)

variable {τ : Tariff K}

theorem Test.Restricts.pushArray (hna : τ.side = 0) (h : A.Reads B f)
    (t : α → K) :
    Test.Restricts τ (Test.mk A t) (Test.mk B (pushArray f t)) := by
  classical
  let s := A.support ∪ B.support
  have hA : A.On s := A.on_support.mono Finset.subset_union_left
  have hB : B.On s := B.on_support.mono Finset.subset_union_right
  rw [hA.encodes_code.mk, hB.encodes_code.mk, ← onVec_pushM,
    ← (h.simulates hB).onVec_pad hA.encodes_code.injective hB.encodes_code.injective,
    onVec_piM]
  apply Test.Restricts.legMap
  intro x
  rw [τ.op_nonarch_le hna]
  intro i j
  rw [pushM_apply]
  split <;> simp

namespace Price.MatrixLaw

variable {p : Price X K}

theorem pushArray (hp : p.MatrixLaw τ) (hna : τ.side = 0) (h : A.Reads B f)
    (t : α → K) :
    p.eval B (pushArray f t) ≤ p.eval A t :=
  hp.of_restricts (.pushArray hna h t)

theorem reads (hp : p.MatrixLaw τ) (hna : τ.side = 0)
    {A' : Format X α} (h : A.Reads A' id)
    (t : α → K) :
    p.eval A' t ≤ p.eval A t := by
  simpa only [pushArray_id] using hp.pushArray hna h t

theorem cost_push (hp : p.MatrixLaw τ) (h : A.Reads B f)
    {s} (hA : A.On s) (hB : B.On s) (n : X → ℕ)
    (hn : ∀ x ∈ s, ∀ j, Nat.card {i // h.keyMap x i = j} ≤ n x) :
    p.CostLE A B (pushM f) ↑(∑ x ∈ s, τ.side * Real.log (n x)) := by
  have k := hp.legs Subtype.val (fun x : s => pushM (h.keyMap x))
  apply (k.simulate hA.encodes_code hB.encodes_code (h.simulates hB)).mono
  rw [← Finset.sum_attach s, WithBot.coe_sum]
  exact Finset.sum_le_sum fun (x : s) _ => τ.op_pushM (hn x x.property)

theorem push_le (hp : p.MatrixLaw τ) (h : A.Reads B f)
    {s} (hA : A.On s) (hB : B.On s) (n : X → ℕ)
    (hn : ∀ x ∈ s, ∀ j, Nat.card {i // h.keyMap x i = j} ≤ n x)
    (t : α → K) :
    p.eval B (Tensor.pushArray f t) ≤
      p.eval A t + ↑(∑ x ∈ s, τ.side * Real.log (n x)) := by
  rw [← onVec_pushM]
  exact (hp.cost_push h hA hB n hn).eval t

end Price.MatrixLaw
end OAI.NumberTheory.Langlands.Tensor
