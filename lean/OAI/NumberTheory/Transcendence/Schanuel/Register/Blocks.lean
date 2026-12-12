module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductLaws

/-!
Registers: block tests on matrix rows and columns.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Growth.LimitState Filter MovingFlags
open scoped Alphabet Matrix

variable {ι : Type}

namespace Register

section

variable {α β γ δ : Type} [Finite α] [Finite β] [Finite γ] [Finite δ]
variable {u : Ultrafilter ι} (n : ι → ℕ)

theorem q_restrict (g : Matrix β α (UltraGerm u ℂ)) (e : γ → α) {d : δ → β}
    (hd : Function.Injective d) :
    ∀ᶠ i in u, ∀ (x : ComplexDigits (n i) β) (y : ComplexDigits (n i) δ) (a : γ),
      (∀ b, x (d b) = y b) →
      (∀ b, b ∉ Set.range d → x b = 0 ∨ g b (e a) = 0) →
      q n g i x (e a) = q n (g.submatrix d e) i y a := by
  obtain ⟨g, rfl⟩ := matrixGerm_surjective u g

  have hz : ∀ᶠ i in u, ∀ b a, matrixGerm u g b a = 0 → g i b a = 0 :=
    eventually_all.mpr fun b => eventually_all.mpr fun a =>
      eventually_all.mpr fun h => Germ.coe_eq.mp h
  let := Fintype.ofFinite β
  let := Fintype.ofFinite δ
  rw [show (matrixGerm u g).submatrix d e = matrixGerm u (fun i => (g i).submatrix d e) from rfl]
  filter_upwards [hz, q_flicker u n g, q_flicker u n (fun i => (g i).submatrix d e)] with i h hi hj
  intro x y a hxy h0
  rw [hi, hj, ComplexDigits.round_apply, ComplexDigits.round_apply]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
  symm
  apply congrArg
  apply Fintype.sum_of_injective d hd
  · intro b hb
    rcases h0 b hb with h' | h'
    · simp [h']
    · simp [h b _ h']
  · intro b
    rw [hxy]

theorem q_block (g : Matrix β α (UltraGerm u ℂ)) (e : γ → α) {d : δ → β}
    (hd : Function.Injective d)
    {h : Matrix δ γ (UltraGerm u ℂ)}
    (diag : ∀ b a, g (d b) (e a) = h b a)
    (off : ∀ b a, b ∉ Set.range d → g b (e a) = 0) :
    ∀ᶠ i in u, ∀ (x : ComplexDigits (n i) β) (y : ComplexDigits (n i) δ) (a : γ),
      (∀ b, x (d b) = y b) →
      q n g i x (e a) = q n h i y a := by
  rw [← show g.submatrix d e = h from Matrix.ext diag]
  exact (q_restrict n g e hd).mono fun _ hi x y a hxy =>
    hi x y a hxy (fun b hb => .inr (off b a hb))

variable [StateSpace.Facts] {B : ScaledFamily ι} {n}

private theorem arrow_col (e : γ → α) {g : Matrix β α (UltraGerm B.U ℂ)}
    {x : Register B n γ} {y : Register B n β} :
    Map (fun i p a => q n g i p (e a)) y x ↔ Arrow (g.submatrix id e) x y :=
  map_near (.of_eventually ((q_restrict n g e Function.injective_id).mono
    fun _ hi p => funext fun a => hi p p a (fun _ => rfl)
      fun b hb => (hb ⟨b,rfl⟩).elim))

private theorem arrow_row {d : δ → β} (hd : Function.Injective d)
    {g : Matrix β α (UltraGerm B.U ℂ)}
    {f : ∀ i, ComplexDigits (n i) δ → ComplexDigits (n i) β}
    (on : ∀ i p b, f i p (d b) = p b)
    (off : ∀ i p b, b ∉ Set.range d → f i p b = 0)
    {x : Register B n α} {y : Register B n δ} :
    Map (fun i p => q n g i (f i p)) y x ↔ Arrow (g.submatrix d id) x y :=
  map_near (.of_eventually ((q_restrict n g id hd).mono
    fun i hi p => funext fun a => hi (f i p) p a (on i p)
      fun b hb => .inl (off i p b hb)))

end

variable [StateSpace.Facts] {B : ScaledFamily ι} {n : ι → ℕ} {γ : Type} [Finite γ]

section

variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')
variable {x : Register B n α} {y : Register B n γ}

theorem arrow_from_reindex {g : Matrix γ α' (UltraGerm B.U ℂ)} :
    Arrow g (reindex e x) y ↔
      Arrow (g.submatrix id e) x y :=
  (map_to_reindex e).trans (arrow_col e)

theorem arrow_to_reindex {g : Matrix α' γ (UltraGerm B.U ℂ)} :
    Arrow g y (reindex e x) ↔
      Arrow (g.submatrix e id) y x := by
  rw [Arrow, reindex, map_from_relabel (.addEquiv _)]
  apply arrow_row e.injective
  · simp
  · intro i p b hb
    exact (hb (e.surjective b)).elim

end

section

variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
variable {x₁ : Register B n α₁} {x₂ : Register B n α₂} {y : Register B n γ}

theorem arrow_from_pair {g : Matrix γ (α₁ ⊕ α₂) (UltraGerm B.U ℂ)} :
    Arrow g (pair x₁ x₂) y ↔
      Arrow (g.submatrix id Sum.inl) x₁ y ∧ Arrow (g.submatrix id Sum.inr) x₂ y :=
  map_to_pair.trans (and_congr (arrow_col _) (arrow_col _))

theorem arrow_to_pair_aux {g : Matrix (α₁ ⊕ α₂) γ (UltraGerm B.U ℂ)} (hg : B.QuasiAdditive (q n g)) :
    Arrow g y (pair x₁ x₂) ↔
      Arrow (g.submatrix Sum.inl id) y x₁ ∧ Arrow (g.submatrix Sum.inr id) y x₂ := by
  rw [Arrow, pair, map_from_relabel (.addEquiv _),
    map_from_pack (hg.comp (Scale.QuasiAdditiveEquiv.addEquiv _).quasi)]
  apply and_congr
  · apply arrow_row Sum.inl_injective (fun _ _ _ => rfl)
    rintro i p (b|b) hb
    · exact (hb ⟨b,rfl⟩).elim
    rfl
  · apply arrow_row Sum.inr_injective (fun _ _ _ => rfl)
    rintro i p (b|b) hb
    · rfl
    exact (hb ⟨b,rfl⟩).elim

end

section

variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]
variable {x : ∀ j, Register B n (α j)} {y : Register B n γ}

theorem arrow_from_deck {g : Matrix γ (Sigma α) (UltraGerm B.U ℂ)} :
    Arrow g (deck x) y ↔
      ∀ j, Arrow (g.submatrix id (Sigma.mk j)) (x j) y :=
  map_to_deck.trans (forall_congr' (fun _ => arrow_col _))

theorem arrow_to_deck_aux {g : Matrix (Sigma α) γ (UltraGerm B.U ℂ)} (hg : B.QuasiAdditive (q n g)) :
    Arrow g y (deck x) ↔
      ∀ j, Arrow (g.submatrix (Sigma.mk j) id) y (x j) := by
  classical
  rw [Arrow, deck, map_from_relabel (.addEquiv _),
    map_from_packPi (hg.comp (Scale.QuasiAdditiveEquiv.addEquiv _).quasi)]
  apply forall_congr'
  intro j
  apply arrow_row (by intro b c h; simpa using h)
  · simp
  · rintro i p ⟨k,b⟩ hb
    have h : k ≠ j := by
      rintro rfl
      exact hb ⟨b,rfl⟩
    simp [h]

end

section

variable {J : Type} [Finite J]
variable {x : J → Register B n Unit} {y : Register B n γ}

theorem arrow_from_lineup {g : Matrix γ J (UltraGerm B.U ℂ)} :
    Arrow g (lineup x) y ↔
      ∀ j, Arrow (g.submatrix id (fun _ : Unit => j)) (x j) y :=
  map_to_lineup.trans (forall_congr' (fun _ => arrow_col _))

theorem arrow_to_lineup_aux {g : Matrix J γ (UltraGerm B.U ℂ)} (hg : B.QuasiAdditive (q n g)) :
    Arrow g y (lineup x) ↔
      ∀ j, Arrow (g.submatrix (fun _ : Unit => j) id) y (x j) := by
  classical
  rw [Arrow, lineup, map_from_relabel (.addEquiv _),
    map_from_packPi (hg.comp (Scale.QuasiAdditiveEquiv.addEquiv _).quasi)]
  apply forall_congr'
  intro j
  apply arrow_row (fun _ _ _ => rfl)
  · simp
  · intro i p b hb
    have h : b ≠ j := fun h => hb ⟨(), h.symm⟩
    simp [h]

end

private theorem map_square {X Y X' Y' : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (Y' i)]
    [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
    [∀ i, Alphabet (X' i)] [∀ i, Alphabet (Y' i)]
    {f : ∀ i, Y i → X i} {F : ∀ i, Y' i → X' i}
    {e : ∀ i, X i ≃+ X' i} {d : ∀ i, Y i ≃+ Y' i}
    (h : ∀ᶠ i in B.U, ∀ p, e i (f i p) = F i (d i p))
    {x : LimitState B X} {y : LimitState B Y} :
    Map F (relabel (fun i => (d i).toEquiv) y) (relabel (fun i => (e i).toEquiv) x) ↔
      Map f y x := by
  rw [map_from_relabel (.addEquiv _), map_to_relabel (.addEquiv _)]
  exact map_near (.of_eventually (h.mono fun i hi p => by
    simpa using congrArg (e i).symm (hi p).symm))

section

variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')
variable {β β' : Type} [Finite β] [Finite β'] (d : β ≃ β')

omit [StateSpace.Facts] in
theorem q_reindex {u : Ultrafilter ι} (n : ι → ℕ)
    (g : Matrix β α (UltraGerm u ℂ)) :
    ∀ᶠ i in u, ∀ p,
      (ComplexDigits.reindex _ e) (q n g i p) =
        q n (Matrix.reindex d e g) i ((ComplexDigits.reindex _ d) p) := by
  filter_upwards [q_block n (Matrix.reindex d e g) e d.injective (h := g)
    (by simp) (by simp)] with i hi
  intro p
  ext1 a
  obtain ⟨a,rfl⟩ := e.surjective a
  rw [hi _ p a (by simp)]
  simp

theorem arrow_reindex
    (g : Matrix β α (UltraGerm B.U ℂ))
    {x : Register B n α}
    {y : Register B n β} :
    Arrow (Matrix.reindex d e g) (reindex e x) (reindex d y) ↔
      Arrow g x y :=
  map_square (q_reindex e d n g)

end

section

variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
variable {β₁ β₂ : Type} [Finite β₁] [Finite β₂]

omit [StateSpace.Facts] in
theorem q_pair {u : Ultrafilter ι} (n : ι → ℕ)
    (g₁ : Matrix β₁ α₁ (UltraGerm u ℂ)) (g₂ : Matrix β₂ α₂ (UltraGerm u ℂ)) :
    ∀ᶠ i in u, ∀ p,
      (ComplexDigits.binary _ α₁ α₂).symm (Prod.map (q n g₁ i) (q n g₂ i) p) =
        q n (Matrix.fromBlocks g₁ 0 0 g₂) i ((ComplexDigits.binary _ β₁ β₂).symm p) := by
  filter_upwards [q_block n (Matrix.fromBlocks g₁ 0 0 g₂) Sum.inl Sum.inl_injective
    (h := g₁) (fun _ _ => rfl) (by rintro (_ | _) <;> simp),
    q_block n (Matrix.fromBlocks g₁ 0 0 g₂) Sum.inr Sum.inr_injective
    (h := g₂) (fun _ _ => rfl) (by rintro (_ | _) <;> simp)] with i h₁ h₂
  intro p
  funext a
  symm
  rcases a with a | a
  · exact h₁ _ p.1 a fun _ => rfl
  · exact h₂ _ p.2 a fun _ => rfl

theorem arrow_pair
    (g₁ : Matrix β₁ α₁ (UltraGerm B.U ℂ)) (g₂ : Matrix β₂ α₂ (UltraGerm B.U ℂ))
    {x₁ : Register B n α₁} {x₂ : Register B n α₂}
    {y₁ : Register B n β₁} {y₂ : Register B n β₂} :
    Arrow (Matrix.fromBlocks g₁ 0 0 g₂) (pair x₁ x₂) (pair y₁ y₂) ↔
      Arrow g₁ x₁ y₁ ∧ Arrow g₂ x₂ y₂ :=
  (map_square (q_pair n g₁ g₂)).trans map_prod_iff

end

section

variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]
variable {β : J → Type} [∀ j, Finite (β j)]

omit [StateSpace.Facts] in
theorem q_deck [DecidableEq J] {u : Ultrafilter ι} (n : ι → ℕ)
    (g : ∀ j, Matrix (β j) (α j) (UltraGerm u ℂ)) :
    ∀ᶠ i in u, ∀ p,
      (ComplexDigits.sigma _ α).symm (fun j => q n (g j) i (p j)) =
        q n (Matrix.blockDiagonal' g) i ((ComplexDigits.sigma _ β).symm p) := by
  have hd (j : J) : Function.Injective (@Sigma.mk J β j) := by intro b c h; simpa using h
  have hh (j : J) := q_block n (Matrix.blockDiagonal' g) (Sigma.mk j) (hd j)
    (h := g j) (by simp) (by
      rintro ⟨k,b⟩ a h
      apply Matrix.blockDiagonal'_apply_ne
      rintro rfl
      exact h ⟨b,rfl⟩)
  filter_upwards [eventually_all.mpr hh] with i hi
  intro p
  funext a
  exact (hi a.1 _ (p a.1) a.2 fun _ => rfl).symm

theorem arrow_deck [DecidableEq J]
    (g : ∀ j, Matrix (β j) (α j) (UltraGerm B.U ℂ))
    {x : ∀ j, Register B n (α j)}
    {y : ∀ j, Register B n (β j)} :
    Arrow (Matrix.blockDiagonal' g) (deck x) (deck y) ↔
      ∀ j, Arrow (g j) (x j) (y j) :=
  (map_square (q_deck n g)).trans map_piMap_iff

end

section

variable {J : Type} [Finite J]

omit [StateSpace.Facts] in
theorem q_lineup [DecidableEq J] {u : Ultrafilter ι} (n : ι → ℕ)
    (g : J → UltraGerm u ℂ) :
    ∀ᶠ i in u, ∀ p,
      (ComplexDigits.singles _ J).symm (fun j => q n (g j • (1 : Matrix Unit Unit (UltraGerm u ℂ))) i (p j)) =
        q n (Matrix.diagonal g) i ((ComplexDigits.singles _ J).symm p) := by
  have hd (j : J) : Function.Injective (fun _ : Unit => j) := fun _ _ _ => rfl
  have hh (j : J) := q_block n (Matrix.diagonal g) (fun _ : Unit => j) (hd j)
    (h := (g j • (1 : Matrix Unit Unit (UltraGerm u ℂ)))) (by simp)
    (fun b _ h => Matrix.diagonal_apply_ne _ (fun h' => h ⟨(),h'.symm⟩))
  filter_upwards [eventually_all.mpr hh] with i hi
  intro p
  funext a
  exact (hi a _ (p a) () fun _ => rfl).symm

theorem arrow_lineup [DecidableEq J]
    (g : J → UltraGerm B.U ℂ)
    {x : J → Register B n Unit}
    {y : J → Register B n Unit} :
    Arrow (Matrix.diagonal g) (lineup x) (lineup y) ↔
      ∀ j, Arrow (g j • (1 : Matrix Unit Unit (UltraGerm B.U ℂ))) (x j) (y j) :=
  (map_square (q_lineup n g)).trans map_piMap_iff

end

section
variable {R : Type*} [NonAssocSemiring R]

omit [StateSpace.Facts] in
theorem scalar_reindex {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (z : R) :
    z • (1 : Matrix β β R) = Matrix.reindex e e (z • (1 : Matrix α α R)) := by
  ext; simp [Matrix.one_apply]

omit [StateSpace.Facts] in
theorem scalar_pair {α β : Type} [DecidableEq α] [DecidableEq β] [DecidableEq (α ⊕ β)]
    (z : R) :
    z • (1 : Matrix (α ⊕ β) (α ⊕ β) R) =
      Matrix.fromBlocks (z • 1) 0 0 (z • 1) := by
  ext (_|_) (_|_) <;> simp [Matrix.one_apply]

omit [StateSpace.Facts] in
theorem scalar_deck {J : Type} {α : J → Type}
    [DecidableEq J] [∀ j, DecidableEq (α j)] [DecidableEq (Sigma α)]
    (z : R) :
    z • (1 : Matrix (Sigma α) (Sigma α) R) =
      Matrix.blockDiagonal' (fun _ => z • 1) := by
  ext ⟨j,a⟩ ⟨k,b⟩
  by_cases h : j = k
  · subst k; simp [Matrix.one_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    simp [h]
end

section

variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')

theorem arrow_reindex_scalar
    [DecidableEq α] [DecidableEq α']
    (z : UltraGerm B.U ℂ) {x y : Register B n α} :
    Arrow (z • (1 : Matrix α' α' (UltraGerm B.U ℂ))) (reindex e x) (reindex e y) ↔
      Arrow (z • (1 : Matrix α α (UltraGerm B.U ℂ))) x y := by
  rw [scalar_reindex e, arrow_reindex]

theorem maxwell_reindex {M : DigitScale ι} {x : Register M.toScaledFamily n α} :
    Maxwell M (reindex e x) ↔ Maxwell M x := by
  classical
  simp only [maxwell_iff, arrow_reindex_scalar]

end

section

variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]

theorem arrow_pair_scalar
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq (α₁ ⊕ α₂)]
    (z : UltraGerm B.U ℂ) {x₁ y₁ : Register B n α₁} {x₂ y₂ : Register B n α₂} :
    Arrow (z • (1 : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) (UltraGerm B.U ℂ))) (pair x₁ x₂) (pair y₁ y₂) ↔
      Arrow (z • (1 : Matrix α₁ α₁ (UltraGerm B.U ℂ))) x₁ y₁ ∧ Arrow (z • (1 : Matrix α₂ α₂ (UltraGerm B.U ℂ))) x₂ y₂ := by
  rw [scalar_pair, arrow_pair]

theorem maxwell_pair {M : DigitScale ι} {x₁ : Register M.toScaledFamily n α₁} {x₂ : Register M.toScaledFamily n α₂} :
    Maxwell M (pair x₁ x₂) ↔ Maxwell M x₁ ∧ Maxwell M x₂ := by
  classical
  simp only [maxwell_iff, arrow_pair_scalar, forall_and]

end

section

variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]

theorem arrow_deck_scalar
    [∀ j, DecidableEq (α j)] [DecidableEq (Sigma α)]
    (z : UltraGerm B.U ℂ) {x y : ∀ j, Register B n (α j)} :
    Arrow (z • (1 : Matrix (Sigma α) (Sigma α) (UltraGerm B.U ℂ))) (deck x) (deck y) ↔
      ∀ j, Arrow (z • (1 : Matrix (α j) (α j) (UltraGerm B.U ℂ))) (x j) (y j) := by
  classical
  rw [scalar_deck, arrow_deck]

theorem maxwell_deck {M : DigitScale ι} {x : ∀ j, Register M.toScaledFamily n (α j)} :
    Maxwell M (deck x) ↔ ∀ j, Maxwell M (x j) := by
  classical
  simp only [maxwell_iff, arrow_deck_scalar]
  exact ⟨fun h j z hz => h z hz j, fun h z hz j => h j z hz⟩

end

section

variable {J : Type} [Finite J]

theorem arrow_lineup_scalar
     [DecidableEq J]
    (z : UltraGerm B.U ℂ) {x y : J → Register B n Unit} :
    Arrow (z • (1 : Matrix J J (UltraGerm B.U ℂ))) (lineup x) (lineup y) ↔
      ∀ j, Arrow (z • (1 : Matrix Unit Unit (UltraGerm B.U ℂ))) (x j) (y j) := by
  rw [Matrix.smul_one_eq_diagonal, arrow_lineup]

theorem maxwell_lineup {M : DigitScale ι} {x : J → Register M.toScaledFamily n Unit} :
    Maxwell M (lineup x) ↔ ∀ j, Maxwell M (x j) := by
  classical
  simp only [maxwell_iff, arrow_lineup_scalar]
  exact ⟨fun h j z hz => h z hz j, fun h z hz j => h j z hz⟩

end

theorem reindex_shuffle_pair {α β γ δ : Type} [Finite α] [Finite β] [Finite γ] [Finite δ]
    (x : Register B n α) (y : Register B n β) (z : Register B n γ) (w : Register B n δ) :
    reindex (Equiv.sumSumSumComm ..) (pair (pair x y) (pair z w)) =
      pair (pair x z) (pair y w) := by
  apply eq_by_maps
  intro c
  simp only [map_to_reindex, map_to_pair]
  exact and_and_and_comm

end Register
end OAI.NumberTheory.Transcendence.Schanuel
