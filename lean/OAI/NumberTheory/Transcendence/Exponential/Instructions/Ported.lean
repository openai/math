module

public import OAI.NumberTheory.Transcendence.Exponential.Braid.Clean

/-!
# Port composition

Decomposing clean circuits across the small/spine split of the state,
with label-dependent masking constraints (see `Ported`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Braid.Ported

open scoped Classical

variable {X Y I M Z K R : Type} {slot : M → K} {read : K → I → R} {b b' : ℝ}
  {f g : X → Matrix (I × M × Z) (I × M × Z) ℂ}

theorem mono (h : Ported slot read b g) (hb : b ≤ b') :
    Ported slot read b' g := by
  obtain ⟨P, inst, ne, hb', rest⟩ := h
  exact ⟨P, inst, ne, hb'.trans hb, rest⟩

theorem precomp (h : Ported slot read b g) (a : Y → X) :
    Ported slot read b (fun y => g (a y)) := by
  obtain ⟨P, inst, ne, hb, U, V, h⟩ := h
  exact ⟨P, inst, ne, hb, fun p y => U p (a y), V, fun y => h (a y)⟩

/-- Relax the slot constraint and/or allow more read dependence. -/
theorem relax [Nonempty I] {K' R' : Type} {slot' : M → K'} {read' : K' → I → R'}
    (h : Ported slot read b g)
    (hs : ∀ m' m, slot m' = slot m → slot' m' = slot' m)
    (hr : ∀ m i' i, read' (slot' m) i' = read' (slot' m) i →
      read (slot m) i' = read (slot m) i) :
    Ported slot' read' b g := by
  obtain ⟨P, inst, ne, hb, U, V, h⟩ := h
  refine ⟨P, inst, ne, hb, fun p x r => Matrix.of fun m' m =>
    if slot m' = slot m then
      U p x (read (slot m) (Function.invFun (read' (slot' m)) r)) m' m
    else 0, V, ?_⟩
  intro x i' m' z' i m z
  rw [h]
  by_cases h₁ : i' = i
  · by_cases h₂ : slot m' = slot m
    · simp only [h₁, h₂, hs m' m h₂, and_self, ↓reduceIte, Matrix.of_apply]
      rw [hr m _ i (Function.invFun_eq ⟨i, rfl⟩)]
    · simp [h₂]
  · simp [h₁]

theorem one [DecidableEq I] [DecidableEq M] [DecidableEq Z] :
    Ported slot read 0
      (fun _ : X => (1 : Matrix (I × M × Z) (I × M × Z) ℂ)) := by
  refine ⟨Unit, inferInstance, inferInstance, logCard_unit.le,
    fun _ _ _ => 1, fun _ => 1, ?_⟩
  intros
  simp [Matrix.one_apply]
  grind

section mul
variable [Fintype I] [Fintype M] [Fintype Z]

theorem mul (hf : Ported slot read b f) (hg : Ported slot read b' g) :
    Ported slot read (b + b') (fun x => f x * g x) := by
  obtain ⟨P, instP, neP, hP, A, C, hf⟩ := hf
  obtain ⟨Q, instQ, neQ, hQ, B, D, hg⟩ := hg
  refine ⟨P × Q, inferInstance, inferInstance,
    (logCard_prod P Q).le.trans (add_le_add hP hQ),
    fun p x r => Matrix.of fun m' m =>
      ∑ n, if slot n = slot m then A p.1 x r m' n * B p.2 x r n m else 0,
    fun p => C p.1 * D p.2, ?_⟩
  intro x i' m' z' i m z
  beta_reduce
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single i]
  swap
  · intro j hj
    rw [Fintype.sum_prod_type]
    simp [hg, hj]
  rw [Fintype.sum_prod_type]
  split_ifs with h
  swap
  · apply Finset.sum_eq_zero
    intro n _
    apply Finset.sum_eq_zero
    intro t _
    rw [hf, hg]
    split_ifs <;> grind
  rcases h with ⟨rfl, hm⟩
  simp only [Matrix.of_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Matrix.mul_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hf, hg, Fintype.sum_prod_type]
  by_cases hn : slot n = slot m
  · simp only [hm, hn, and_self, ↓reduceIte]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  · simp [hn]

theorem list_prod [DecidableEq I] [DecidableEq M] [DecidableEq Z]
    {ι : Type*} {g : ι → X → Matrix (I × M × Z) (I × M × Z) ℂ}
    {b : ι → ℝ} {l : List ι}
    (hg : ∀ i ∈ l, Ported slot read (b i) (g i)) :
    Ported slot read (l.map b).sum
      (fun x => (l.map (fun i => g i x)).prod) := by
  induction l with
  | nil => simpa using (one (slot := slot) (read := read) (X := X) (Z := Z))
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact mul (hg i (by simp)) (ih fun j hj => hg j (by simp [hj]))

end mul

/-- Multiplex a family of slot-specific gates, also adding a dummy register to the spine. -/
theorem mux {J : Type} [Fintype K] [Nonempty K] [DecidableEq K] [DecidableEq J]
    {g : K → X → Matrix (I × M × Z) (I × M × Z) ℂ}
    {g' : X → Matrix (I × (K × M) × J × Z) (I × (K × M) × J × Z) ℂ}
    (hg : ∀ k, Ported (fun _ => ()) (fun _ => read k) b (g k))
    (h : ∀ x i' k' m' j' z' i k m j z,
      g' x (i', (k', m'), j', z') (i, (k, m), j, z) =
        if k' = k ∧ j' = j then g k x (i', m', z') (i, m, z) else 0) :
    Ported Prod.fst read (logCard K + b) g' := by
  choose P inst ne hb U V hu using hg
  have : Nonempty (Sigma P) := by
    let k : K := Classical.arbitrary _
    exact ⟨⟨k, Classical.choice (ne k)⟩⟩
  refine ⟨Sigma P, inferInstance, inferInstance, ?_,
    fun p x r => Matrix.of fun m' m =>
      if p.1 = m.1 then U p.1 p.2 x r m'.2 m.2 else 0,
    fun p => Matrix.of fun z' z =>
      if z'.1 = z.1 then V p.1 p.2 z'.2 z.2 else 0, ?_⟩
  · rw [logCard_le_iff_le_exp, Nat.card_sigma, Nat.cast_sum, Real.exp_add, exp_logCard,
        @Nat.card_eq_fintype_card K, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k _ => logCard_le_iff_le_exp.mp (hb k)
  · rintro x i' ⟨k', m'⟩ ⟨j', z'⟩ i ⟨k, m⟩ ⟨j, z⟩
    rw [h, hu, Fintype.sum_sigma, Fintype.sum_eq_single k]
    · by_cases hk : k' = k
      · by_cases hj : j' = j
        · simp [hk, hj]
        · simp [hj]
      · simp [hk]
    · intro a ha
      simp [ha]

/-- A fixed operation acting jointly on the slot and spine. -/
theorem shift {read : I → R} [Fintype K] [Nonempty K] [DecidableEq I] [DecidableEq M]
    {g : X → Matrix (I × (K × M) × Z) (I × (K × M) × Z) ℂ}
    (v : Matrix (K × Z) (K × Z) ℂ)
    (h : ∀ x i' k' m' z' i k m z,
      g x (i', (k', m'), z') (i, (k, m), z) =
        if i' = i ∧ m' = m then v (k', z') (k, z) else 0) :
    Ported (fun _ => ()) (fun _ => read) (2 * logCard K) g := by
  refine ⟨K × K, inferInstance, inferInstance, by rw [logCard_prod, two_mul],
    fun p _ _ => Matrix.of fun m' m =>
      if p = (m'.1, m.1) ∧ m'.2 = m.2 then 1 else 0,
    fun p => Matrix.of fun z' z => v (p.1, z') (p.2, z), ?_⟩
  rintro x i' ⟨k', m'⟩ z' i ⟨k, m⟩ z
  rw [h, Fintype.sum_eq_single (k', k)]
  · by_cases hm : m' = m <;> simp [hm]
  · intro p hp
    simp [hp]

end OAI.NumberTheory.Transcendence.Exponential.Braid.Ported
