module

public import OAI.NumberTheory.Transcendence.MatrixApprox.Chain
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Budget

/-!
# Height calculus for arithmetic matrices

The logarithmic affine height of *all* entries in a family, characterized
as the minimum budget cost for adelic entry bounds.
All logs are natural logs.

* `MatHeight a A` for a family of matrices, `SmallHeight` for one.
* `matHeight_iff`, `smallHeight_iff` via `affineHeight`.
* `MatHeight.mul`, `.list_prod`, `.msteps`, `.restrict` etc.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Real (exp log)
open Matrix Arith Emb
open scoped Kronecker

variable {K X Y m n p q ι : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- A simultaneous height bound. Defined via existence of an adelic budget.
Equivalent to a bound on `affineHeight` in the finite case. -/
def MatHeight (a : ℝ) (A : X → Matrix m n K) : Prop :=
  ∃ f : Emb K → ℝ, Budget f a ∧ ∀ v x i j, v.abv (A x i j) ≤ exp (f v)

/-- A height bound for a single matrix. -/
def SmallHeight (a : ℝ) (A : Matrix m n K) : Prop :=
  MatHeight a (fun _ : Unit => A)

variable {a b : ℝ}

theorem MatHeight.affineHeight_le {A : X → Matrix m n K} (h : MatHeight a A) :
    affineHeight (fun z : X × m × n => A z.1 z.2.1 z.2.2) ≤ a :=
  let ⟨_, hf, h⟩ := h
  hf.affineHeight_le (fun v z => h v z.1 z.2.1 z.2.2)

theorem SmallHeight.affineHeight_le {A : Matrix m n K} (h : SmallHeight a A) :
    affineHeight (fun z : m × n => A z.1 z.2) ≤ a :=
  let ⟨_, hf, h⟩ := h
  hf.affineHeight_le (fun v z => h v () z.1 z.2)

theorem matHeight_iff [Finite X] [Finite m] [Finite n] {A : X → Matrix m n K} :
    MatHeight a A ↔ affineHeight (fun z : X × m × n => A z.1 z.2.1 z.2.2) ≤ a := by
  refine ⟨MatHeight.affineHeight_le, fun h =>
    ⟨_, (Budget.logsAff (Set.finite_range _)).mono h, fun v x i j => ?_⟩⟩
  exact v.abv_le_exp_logsAff
    (Set.finite_range (fun z : X × m × n => A z.1 z.2.1 z.2.2)) (x, i, j)

theorem smallHeight_iff [Finite m] [Finite n] {A : Matrix m n K} :
    SmallHeight a A ↔ affineHeight (fun z : m × n => A z.1 z.2) ≤ a := by
  refine ⟨SmallHeight.affineHeight_le, fun h =>
    ⟨_, (Budget.logsAff (Set.finite_range _)).mono h, fun v _ i j => ?_⟩⟩
  exact v.abv_le_exp_logsAff (Set.finite_range (fun z : m × n => A z.1 z.2)) (i, j)

namespace MatHeight

variable {A B : X → Matrix m n K}

theorem mono (h : MatHeight a A) (hab : a ≤ b) : MatHeight b A :=
  let ⟨_, hf, h⟩ := h
  ⟨_, hf.mono hab, h⟩

theorem nonneg (h : MatHeight a A) : 0 ≤ a :=
  let ⟨_, hf, _⟩ := h
  hf.cost_nonneg

/-- Copy entries (or zero). -/
theorem restrict {B : Y → Matrix p q K} (h : MatHeight a A)
    (h' : ∀ y i j, B y i j ≠ 0 → ∃ x k l, B y i j = A x k l) :
    MatHeight a B := by
  obtain ⟨_, hf, h⟩ := h
  refine ⟨_, hf, fun v y i j => ?_⟩
  by_cases hz : B y i j = 0
  · rw [hz, map_zero]
    exact (Real.exp_pos _).le
  · obtain ⟨x, k, l, he⟩ := h' y i j hz
    rw [he]
    exact h v x k l

theorem precomp (h : MatHeight a A) (f : Y → X) : MatHeight a (fun y => A (f y)) :=
  h.restrict (fun y i j _ => ⟨f y, i, j, rfl⟩)

theorem eval (h : MatHeight a A) (x : X) : SmallHeight a (A x) :=
  h.precomp (fun _ => x)

theorem transpose (h : MatHeight a A) : MatHeight a (fun x => (A x)ᵀ) :=
  h.restrict (fun x i j _ => ⟨x, j, i, rfl⟩)

theorem submatrix (h : MatHeight a A) (f : p → m) (g : q → n) :
    MatHeight a (fun x => (A x).submatrix f g) :=
  h.restrict (fun x i j _ => ⟨x, f i, g j, rfl⟩)

theorem reindex (h : MatHeight a A) (f : m ≃ p) (g : n ≃ q) :
    MatHeight a (fun x => reindex f g (A x)) := h.submatrix _ _

theorem zero : MatHeight 0 (fun _ : X => (0 : Matrix m n K)) :=
  ⟨_, Budget.zero, by simp⟩

theorem one [DecidableEq m] : MatHeight 0 (fun _ : X => (1 : Matrix m m K)) := by
  refine ⟨_, Budget.zero, fun v _ i j => ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem neg (h : MatHeight a A) : MatHeight a (fun x => -A x) := by
  obtain ⟨_, hf, h⟩ := h
  exact ⟨_, hf, fun v x i j => by simpa using h v x i j⟩

theorem mul [Fintype n] {B : X → Matrix n p K}
    (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b + log (Fintype.card n)) (fun x => A x * B x) := by
  obtain ⟨_, hf, h⟩ := h
  obtain ⟨_, hg, h'⟩ := h'
  rw [add_comm]
  refine ⟨_, (Budget.arch (Real.log_natCast_nonneg _)).add (hf.add hg), fun v x i j => ?_⟩
  exact v.abv_sum_le (fun k _ => v.abv_mul_le (h v x i k) (h' v x k j))

theorem add (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b + log 2) (fun x => A x + B x) := by
  obtain ⟨_, hf, h⟩ := h
  obtain ⟨_, hg, h'⟩ := h'
  rw [add_comm]
  refine ⟨_, (Budget.arch (Real.log_nonneg (by norm_num))).add (hf.add hg),
    fun v x i j => v.abv_add_le ?_ ?_⟩
  · exact (h v x i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hg.nonneg v)))
  · exact (h' v x i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hf.nonneg v)))

theorem sub (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b + log 2) (fun x => A x - B x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem kronecker {B : X → Matrix p q K}
    (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b) (fun x => (A x) ⊗ₖ (B x)) :=
  let ⟨_, hf, h⟩ := h
  let ⟨_, hg, h'⟩ := h'
  ⟨_, hf.add hg, fun v x i j =>
    v.abv_mul_le (h v x i.1 j.1) (h' v x i.2 j.2)⟩

section
variable {X' m' n' : ι → Type*} {s : Finset ι}
  {F : ∀ k, X' k → Matrix (m' k) (n' k) K}
  {b : ι → ℝ}

theorem pool (h : ∀ k ∈ s, MatHeight (b k) (F k)) :
    ∃ f : Emb K → ℝ, Budget f (∑ k ∈ s, b k) ∧
      ∀ v k, k ∈ s → ∀ x i j, v.abv (F k x i j) ≤ exp (f v) := by
  choose! f hf h using h
  refine ⟨_, Budget.sum hf, fun v k hk x i j =>
    (h k hk v x i j).trans (Real.exp_le_exp.mpr ?_)⟩
  exact Finset.single_le_sum (f := fun l => f l v) (fun l hl => (hf l hl).nonneg v) hk

/-- Copy entries from several families. -/
theorem collect [Fintype ι] (h : ∀ k, MatHeight (b k) (F k))
    (h' : ∀ x i j, A x i j ≠ 0 → ∃ k y l r, A x i j = F k y l r) :
    MatHeight (∑ k, b k) A := by
  obtain ⟨_, hf, h⟩ := pool (s := Finset.univ) (fun k _ => h k)
  refine ⟨_, hf, fun v x i j => ?_⟩
  by_cases hz : A x i j = 0
  · rw [hz, map_zero]
    exact (Real.exp_pos _).le
  obtain ⟨k, y, l, r, he⟩ := h' x i j hz
  rw [he]
  exact h v k (Finset.mem_univ _) y l r

theorem finset_sum {F : ι → X → Matrix m n K}
    (h : ∀ k ∈ s, MatHeight (b k) (F k)) :
    MatHeight ((∑ k ∈ s, b k) + log s.card) (fun x => ∑ k ∈ s, F k x) := by
  obtain ⟨_, hf, h⟩ := pool h
  rw [add_comm]
  refine ⟨_, (Budget.arch (Real.log_natCast_nonneg _)).add hf, fun v x i j => ?_⟩
  simp only [Matrix.sum_apply]
  exact v.abv_sum_le (fun k hk => h v k hk x i j)

variable [Fintype ι]

theorem blockDiagonal [DecidableEq ι] {F : ι → X → Matrix m n K}
    (h : ∀ k, MatHeight (b k) (F k)) :
    MatHeight (∑ k, b k) (fun x => blockDiagonal (fun k => F k x)) := by
  apply collect h
  simp only [blockDiagonal_apply]
  intro x i j
  split_ifs
  · exact fun _ => ⟨i.2, x, i.1, j.1, rfl⟩
  · simp

theorem blockDiagonal' [DecidableEq ι] {F : ∀ k, X → Matrix (m' k) (n' k) K}
    (h : ∀ k, MatHeight (b k) (F k)) :
    MatHeight (∑ k, b k) (fun x => blockDiagonal' (fun k => F k x)) := by
  apply collect h
  rintro x ⟨k, i⟩ ⟨l, j⟩
  by_cases he : k = l
  · subst l
    rw [blockDiagonal'_apply_eq]
    exact fun _ => ⟨k, x, i, j, rfl⟩
  · rw [blockDiagonal'_apply_ne _ _ _ he]
    simp

theorem piKronecker {F : ∀ k, X → Matrix (m' k) (n' k) K}
    (h : ∀ k, MatHeight (b k) (F k)) :
    MatHeight (∑ k, b k) (fun x => piKronecker (fun k => F k x)) := by
  choose f hf h using h
  exact ⟨_, Budget.sum (fun k _ => hf k), fun v x i j =>
    v.abv_prod_le (fun k _ => h k v x (i k) (j k))⟩

end

theorem list_prod [Fintype m] [DecidableEq m] {l : List ι}
    {F : ι → X → Matrix m m K} (h : ∀ i ∈ l, MatHeight a (F i)) :
    MatHeight (l.length * (a + log (Fintype.card m)))
      (fun x => (l.map (fun i => F i x)).prod) := by
  induction l with
  | nil => simp [MatHeight.one]
  | cons i l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]

end MatHeight

namespace SmallHeight

variable {A B : Matrix m n K}

theorem const (h : SmallHeight a A) : MatHeight a (fun _ : X => A) :=
  MatHeight.precomp h (fun _ => ())

theorem mono (h : SmallHeight a A) (hab : a ≤ b) : SmallHeight b A :=
  MatHeight.mono h hab

theorem nonneg (h : SmallHeight a A) : 0 ≤ a := MatHeight.nonneg h

theorem restrict {B : Matrix p q K} (h : SmallHeight a A)
    (h' : ∀ i j, B i j ≠ 0 → ∃ k l, B i j = A k l) : SmallHeight a B :=
  MatHeight.restrict h (fun _ i j hz => ⟨(), h' i j hz⟩)

theorem transpose (h : SmallHeight a A) : SmallHeight a Aᵀ :=
  MatHeight.transpose h

theorem submatrix (h : SmallHeight a A) (f : p → m) (g : q → n) :
    SmallHeight a (A.submatrix f g) := MatHeight.submatrix h f g

theorem reindex (h : SmallHeight a A) (f : m ≃ p) (g : n ≃ q) :
    SmallHeight a (reindex f g A) := h.submatrix _ _

theorem zero : SmallHeight 0 (0 : Matrix m n K) := MatHeight.zero

theorem one [DecidableEq m] : SmallHeight 0 (1 : Matrix m m K) := MatHeight.one

theorem neg (h : SmallHeight a A) : SmallHeight a (-A) := MatHeight.neg h

theorem mul [Fintype n] {B : Matrix n p K}
    (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b + log (Fintype.card n)) (A * B) :=
  MatHeight.mul h h'

theorem add (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b + log 2) (A + B) := MatHeight.add h h'

theorem sub (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b + log 2) (A - B) := MatHeight.sub h h'

theorem kronecker {B : Matrix p q K} (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b) (A ⊗ₖ B) := MatHeight.kronecker h h'

theorem finset_sum {s : Finset ι} {F : ι → Matrix m n K} {b : ι → ℝ}
    (h : ∀ k ∈ s, SmallHeight (b k) (F k)) :
    SmallHeight ((∑ k ∈ s, b k) + log s.card) (∑ k ∈ s, F k) :=
  MatHeight.finset_sum h

theorem list_prod [Fintype m] [DecidableEq m] {l : List ι}
    {F : ι → Matrix m m K} (h : ∀ i ∈ l, SmallHeight a (F i)) :
    SmallHeight (l.length * (a + log (Fintype.card m))) (l.map F).prod :=
  MatHeight.list_prod h

variable [Fintype ι] {b : ι → ℝ} {m' n' : ι → Type*}

theorem blockDiagonal [DecidableEq ι] {F : ι → Matrix m n K}
    (h : ∀ k, SmallHeight (b k) (F k)) :
    SmallHeight (∑ k, b k) (blockDiagonal F) :=
  MatHeight.blockDiagonal h

variable {F : ∀ k, Matrix (m' k) (n' k) K}

theorem blockDiagonal' [DecidableEq ι] (h : ∀ k, SmallHeight (b k) (F k)) :
    SmallHeight (∑ k, b k) (blockDiagonal' F) :=
  MatHeight.blockDiagonal' h

theorem piKronecker (h : ∀ k, SmallHeight (b k) (F k)) :
    SmallHeight (∑ k, b k) (piKronecker F) :=
  MatHeight.piKronecker h

end SmallHeight

variable {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
  {M : ℕ → Type} [∀ i, Fintype (M i)] [DecidableEq (M 0)] {c : ℕ → ℝ} {k : ℕ}

theorem MatHeight.msteps {A : ∀ i, X → Matrix (M (i + 1)) (M i) L}
    (h : ∀ i < k, MatHeight (c i) (A i)) :
    MatHeight (∑ i ∈ Finset.range k, (c i + log (Fintype.card (M i))))
      (fun x => msteps (fun i => A i x) k) := by
  induction k with
  | zero => simp [msteps_zero, MatHeight.one]
  | succ k ih =>
    simp only [msteps_succ, Finset.sum_range_succ]
    refine ((h k (by omega)).mul (ih fun i hi => h i (by omega))).mono ?_
    rw [add_comm (c k), add_assoc]

theorem SmallHeight.msteps {A : ∀ i, Matrix (M (i + 1)) (M i) L}
    (h : ∀ i < k, SmallHeight (c i) (A i)) :
    SmallHeight (∑ i ∈ Finset.range k, (c i + log (Fintype.card (M i)))) (msteps A k) :=
  MatHeight.msteps h

end OAI.NumberTheory.Transcendence.MatrixApprox
