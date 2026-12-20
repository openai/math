module
public import OAI.NumberTheory.ShaFiniteness.Op.Algebra

/-! # Gate support -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

open scoped Pointwise
variable {s t : Set G}

@[simp] theorem supported_zero (s : Set G) : (0 : Op S K G).Supported s := by
  standardize; simp

theorem Supported.mono (h : A.Supported s) (k : s ⊆ t) : A.Supported t := by
  standardize with h; exact fun _ _ _ he => k (h _ _ _ he)

theorem Supported.add (h : A.Supported s) (k : B.Supported s) : (A+B).Supported s := by
  standardize with h k
  intro i j g
  contrapose!
  intro hg
  have ha := not_imp_comm.mp (h i j g) hg
  have hb := not_imp_comm.mp (k i j g) hg
  simp_all

theorem Supported.neg (h : A.Supported s) : (-A).Supported s := by
  standardize with h; simpa

theorem Supported.sub (h : A.Supported s) (k : B.Supported s) : (A-B).Supported s := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem Supported.scalar_mul (h : A.Supported s) (x : Hy K) : (scalar x * A).Supported s := by
  standardize with h
  intro i j g
  rw [Matrix.diagonal_mul, MonoidAlgebra.coeff_single_one_mul]
  exact fun he => h i j g (right_ne_zero_of_mul he)

theorem Supported.mul (h : A.Supported s) (k : B.Supported t) : (A*B).Supported (s*t) := by
  standardize with h k
  intro i j g he
  rw [Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at he
  obtain ⟨l, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum] at he
  obtain ⟨g', _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact ⟨_, h _ _ _ (left_ne_zero_of_mul he), _, k _ _ _ (right_ne_zero_of_mul he),
    mul_inv_cancel_left _ _⟩

@[simp] theorem supported_gate (g : G) : (gate g : Op S K G).Supported {g} := by
  standardize
  intro i j h
  classical
  by_cases e : i = j <;> simp [e, Finsupp.single_apply]
  exact Eq.symm

theorem Pure.supp (h : A.Pure) : A.FiniteSupport := ⟨{1}, Set.finite_singleton _, h⟩

theorem pure_iff : A.Pure ↔ ∀ i j g, g ≠ 1 → A.coeff i j g = 0 := by
  standardize
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => not_imp_comm

theorem Pure.ofMatrix_matrix (h : A.Pure) : ofMatrix A.matrix = A := by
  apply ext; intro i j g
  by_cases e : 1 = g
  · subst g; simp [coeff_ofMatrix, matrix_apply]
  · simp [coeff_ofMatrix, e, pure_iff.mp h i j g (Ne.symm e)]

theorem Pure.commute (h : A.Pure) (g : G) : Commute A (gate g) := by
  rw [←h.ofMatrix_matrix]; exact ofMatrix_commute ..

@[simp] theorem pure_zero : (0 : Op S K G).Pure := supported_zero _
@[simp] theorem pure_one : (1 : Op S K G).Pure := by rw [←gate_one]; exact supported_gate _
@[simp] theorem pure_scalar (x : Hy K) : (scalar x : Op S K G).Pure :=
  pure_iff.mpr fun _ _ _ h => by simp [coeff_scalar, Ne.symm h]
@[simp] theorem pure_mask (f : IPred S) : (mask f : Op S K G).Pure :=
  pure_iff.mpr fun _ _ _ h => by simp [coeff_mask, Ne.symm h]
@[simp] theorem pure_ofMatrix (M : HMatrix S S K) : (ofMatrix M : Op S K G).Pure :=
  pure_iff.mpr fun _ _ _ h => by simp [coeff_ofMatrix, Ne.symm h]

theorem Scalar.pure (h : A.Scalar) : A.Pure := by obtain ⟨_, rfl⟩ := h; exact pure_scalar _
theorem Pure.add (h : A.Pure) (k : B.Pure) : (A+B).Pure := Supported.add h k
theorem Pure.neg (h : A.Pure) : (-A).Pure := Supported.neg h
theorem Pure.sub (h : A.Pure) (k : B.Pure) : (A-B).Pure := Supported.sub h k
theorem Pure.mul (h : A.Pure) (k : B.Pure) : (A*B).Pure := by
  simpa [Pure] using Supported.mul h k

theorem Pure.matrix_mul (h : A.Pure) (k : B.Pure) : (A * B).matrix = A.matrix * B.matrix := by
  rw [←h.ofMatrix_matrix, ←k.ofMatrix_matrix, ←ofMatrix_mul]
  simp

theorem FiniteSupport.add (h : A.FiniteSupport) (k : B.FiniteSupport) : (A+B).FiniteSupport := by
  obtain ⟨s, hs, ha⟩ := h; obtain ⟨t, ht, hb⟩ := k
  exact ⟨_, hs.union ht, (ha.mono Set.subset_union_left).add (hb.mono Set.subset_union_right)⟩

theorem FiniteSupport.neg (h : A.FiniteSupport) : (-A).FiniteSupport := by
  obtain ⟨s, hs, ha⟩ := h; exact ⟨s, hs, ha.neg⟩

theorem FiniteSupport.sub (h : A.FiniteSupport) (k : B.FiniteSupport) : (A-B).FiniteSupport := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem FiniteSupport.mul (h : A.FiniteSupport) (k : B.FiniteSupport) : (A*B).FiniteSupport := by
  obtain ⟨s, hs, ha⟩ := h; obtain ⟨t, ht, hb⟩ := k
  exact ⟨_, hs.mul ht, ha.mul hb⟩

theorem finiteSupport_gate (g : G) : (gate g : Op S K G).FiniteSupport :=
  ⟨_, Set.finite_singleton _, supported_gate g⟩

@[internal] def piece (A : Op S K G) (g : G) : Op S K G :=
  ofMatrix ★(A.map (fun a => a.coeff g))

@[simp] theorem pure_piece (A : Op S K G) (g : G) : (A.piece g).Pure := pure_ofMatrix _

open Classical

theorem coeff_piece (A : Op S K G) (g : G) (i j : S) (h : Hy G) :
    (A.piece g).coeff i j h = if 1 = h then A.coeff i j ★(g) else 0 := by
  rw [piece, coeff_ofMatrix]; congr 1; standardize; rfl

theorem piece_scalar_mul (A : Op S K G) (x : Hy K) (g : G) :
    (scalar x * A).piece g = scalar x * A.piece g :=
  ext fun _ _ _ => by simp [coeff_piece]

theorem coeff_piece_gate (A : Op S K G) (g : G) (i j : S) (h : Hy G) :
    (A.piece g * gate g).coeff i j h = if ★(g) = h then A.coeff i j h else 0 := by
  rw [coeff_mul_gate, coeff_piece]
  have e : 1 = h * (★(g) : Hy G)⁻¹ ↔ ★(g) = h := by
    standardize; simp [eq_comm, mul_inv_eq_one]
  rw [e]; split
  · subst h; rfl
  · rfl

theorem coeff_occurs {s : Finset G} (h : A.Supported s) {i j : S} {g : Hy G}
    (hn : A.coeff i j g ≠ 0) : ∃ g' ∈ s, ★(g') = g := by
  have hg : ★(g ∈ s) := by standardize with h hn; exact h _ _ _ hn
  clear h
  induction s using Finset.induction_on with
  | empty => exfalso; standardize with hg; simp at hg
  | @insert x s hx ih =>
    rcases (show ★(x) = g ∨ ★(g ∈ s) by standardize with hg; simpa [eq_comm] using hg) with e|e
    · exact ⟨_, Finset.mem_insert_self .., e⟩
    · obtain ⟨y, hy, h⟩ := ih e
      exact ⟨y, Finset.mem_insert_of_mem hy, h⟩

theorem Supported.expand {s : Finset G} (h : A.Supported s) :
    A = ∑ g ∈ s, A.piece g * gate g := by
  apply ext; intro i j g
  rw [coeff_sum]
  by_cases he : A.coeff i j g = 0
  · simp [coeff_piece_gate, he]
  obtain ⟨x, hx, rfl⟩ := coeff_occurs h he
  rw [Finset.sum_eq_single_of_mem x hx, coeff_piece_gate, ite_eq_left rfl]
  intro y _ hne
  rw [coeff_piece_gate, ite_eq_right]
  standardize; exact hne

theorem FiniteSupport.finset (h : A.FiniteSupport) : ∃ s : Finset G, A.Supported s := by
  obtain ⟨_, hs, h⟩ := h
  exact ⟨hs.toFinset, by simpa⟩

end OAI.NumberTheory.ShaFiniteness.Op
