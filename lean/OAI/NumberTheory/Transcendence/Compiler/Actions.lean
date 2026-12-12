module

public import OAI.NumberTheory.Transcendence.Compiler.Recipe.Defs
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Tape

/-!
# Actions on rows, path expansions

The two criteria compose: good behavior reads evaluation rows across
a chain of gates; terminal behavior uses products of kernels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix Kronecker
open MumfordTate.L (msteps)

variable {S B U V T : Type}

/-! ## Moves and play -/

namespace Plays
variable {R : Type} [Semiring R] [Fintype V]
variable {A : Matrix (S × V) (S × U) R}
  {i j : S} {x : V → R} {y : U → R}

theorem one [DecidableEq (S × V)] (i : S) (x : V → R) :
    Plays 1 i x i x := by
  classical
  intro k u
  by_cases e : i = k <;>
    simp [Matrix.one_apply, e]

theorem coeff [DecidableEq S] (h : Plays A i x j y) (k : S) (u : U) :
    ∑ v, x v * A (i, v) (k, u) = if j = k then y u else 0 := by
  by_cases e : j = k <;> simpa only [e, ite_true, ite_false] using h k u

theorem mul [Fintype S] [Fintype U]
    {D : Matrix (S × U) (S × T) R} {k : S} {z : T → R}
    (h : Plays A i x j y) (g : Plays D j y k z) :
    Plays (A * D) i x k z := by
  classical
  intro l t
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp only [← mul_assoc, ← Finset.sum_mul, h.coeff, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using g l t

/-- The block transition on a sector suffices. -/
theorem of_block (M : Matrix V U R)
    (diag : ∀ v u, A (i,v) (j,u) = M v u)
    (zero : ∀ k, j ≠ k → ∀ v u, A (i,v) (k,u) = 0)
    (act : x ᵥ* M = y) :
    Plays A i x j y := by
  intro k u
  split_ifs with h
  · subst k
    simp only [diag]
    exact congrFun act u
  · simp only [zero k h, mul_zero, Finset.sum_const_zero]

/-- Pull through an embedding of this sector block into a larger gate. -/
theorem lift {S' : Type} (h : Plays A i x j y)
    (f : S → S') (hf : Function.Injective f)
    {C : Matrix (S' × V) (S' × U) R}
    (diag : ∀ k v u, C (f i,v) (f k,u) = A (i,v) (k,u))
    (zero : ∀ k ∉ Set.range f, ∀ v u, C (f i,v) (k,u) = 0) :
    Plays C (f i) x (f j) y := by
  intro k u
  by_cases hk : k ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hk
    classical
    simp only [diag, h.coeff]
    split_ifs <;> grind
  · have : f j ≠ k := fun h => hk ⟨j, h⟩
    simp only [zero k hk, mul_zero, Finset.sum_const_zero, ite_eq_right this]

theorem kron [DecidableEq S] (i : S) (M : Matrix V U R) (act : x ᵥ* M = y) :
    Plays ((1 : Matrix S S R) ⊗ₖ M) i x i y :=
  of_block M (by simp [Matrix.kroneckerMap_apply])
    (by intro k h; simp [Matrix.kroneckerMap_apply, h]) act

end Plays

section Chain

variable [Fintype S]
  {X : ℕ → Type} [∀ i, Fintype (X i)] [DecidableEq (S × X 0)]

theorem plays_msteps_cmd
    {K : Type} [Semiring K] {H M R W : Type}
    {A : ∀ i, Matrix (S × X (i+1)) (S × X i) K}
    {c : ℕ → Cmd M R W} {r : R → (H → K) → K} {w : W → H → K}
    {a : ℕ → K} {n : ℕ} {s : S}
    {e : ∀ i, (H → K) × (M → K) → X i → K}
    (h : ∀ i < n, ∀ y m, Plays (A i) s (e (i+1) (y,m)) s
      (e i ((c i).act r w (a i) y m))) (y m) :
    Plays (msteps (V := fun i => S × X i) A n)
      s (e n (y,m)) s (e 0 (Cmd.exec c r w a n y m)) := by
  induction n generalizing y m with
  | zero =>
    rw [msteps, Cmd.exec]
    exact Plays.one _ _
  | succ n ih =>
    rw [msteps, Cmd.exec]
    exact (h n (Nat.lt_succ_self n) y m).mul
      (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)) _ _)

end Chain

section Reads

variable [Fintype S]
  {Y M : ℕ → Type} [∀ i, Fintype (Y i)] [∀ i, Fintype (M i)]
  [DecidableEq (S × Y 0 × M 0)]

theorem reads_msteps_cmd
    {H R W : Type}
    {A : ∀ i, Matrix (S × Y (i+1) × M (i+1)) (S × Y i × M i) ℂ}
    {c : ℕ → Cmd (B ⊕ H) R W} {r : R → (H → ℂ) → ℂ} {w : W → H → ℂ}
    {a : ℕ → ℂ} {n : ℕ} {s : S} {z : B → ℂ}
    {b : ∀ i, Y i → H →₀ ℕ} {d : ∀ i, M i → B ⊕ H →₀ ℕ}
    (h : ∀ i < n, ∀ y m,
      let p := (c i).act r w (a i) y m
      Plays (A i) s (ev₂ (b (i+1)) (d (i+1)) y m) s (ev₂ (b i) (d i) p.1 p.2))
    (act : ∀ y x t, Cmd.exec c r w a n y (Sum.elim x t) =
      (t, Sum.elim (x - z) y)) :
    Reads (msteps (V := fun i => S × Y i × M i) A n)
      (b n) (d n) (b 0) (d 0) s z := by
  intro y x t
  have := plays_msteps_cmd (X := fun i => Y i × M i) (c := c) (r := r) (w := w)
    (a := a) (e := fun i p => ev₂ (b i) (d i) p.1 p.2) h y (Sum.elim x t)
  rw [act] at this
  exact this

end Reads

/-! ## Monomial exponents -/

section Poly

variable {σ τ : Type} {n d : ℕ}
open PolyAction

theorem Spans.mono {a : U → σ →₀ ℕ} (h : Spans d a) (le : n ≤ d) :
    Spans n a := fun m hm => h m (hm.trans le)

theorem Spans.mon (le : n ≤ d) : Spans n (Mon.val (σ := σ) (d := d)) :=
  fun m hm => ⟨⟨m, hm.trans le⟩, rfl⟩

theorem BoundedDeg.mono {a : U → σ →₀ ℕ} (h : BoundedDeg d a) (le : d ≤ n) :
    BoundedDeg n a := fun i => (h i).trans le

theorem BoundedDeg.mon (le : d ≤ n) : BoundedDeg n (Mon.val (σ := σ) (d := d)) :=
  fun i => i.le.trans le

theorem ev₂_mon {K : Type} [CommMonoid K] (y : σ → K) (m : τ → K)
    (i : Mon σ n × Mon τ d) :
    ev₂ Mon.val Mon.val y m i = evalVec n y i.1 * evalVec d m i.2 := rfl

end Poly

/-! ## Common kernels

For a family of expansions (e.g., one in each block of a block diagonal
matrix), we may need a *common* set of kernel polynomials. We package
these separately from the sector witnesses.
-/

/-- The kernel part of `Expansion`. -/
structure Kernel (B V U : Type) where
  Tag : Type
  [finTag : Fintype Tag]
  ker : Tag → Matrix V U (MvPolynomial B ℂ)

attribute [instance] Kernel.finTag

/-- A matrix admits expansion with the specified kernel and points. -/
def Expands (W : S → B → ℂ) (K : Kernel B V U)
    (A : Matrix (S × V) (S × U) ℂ) : Prop :=
  ∃ aux : K.Tag → Matrix S S ℂ,
    (∀ t i j, aux t i j ≠ 0 → W i = W j) ∧
    ∀ i j v u, A (i,v) (j,u) =
      ∑ t, aux t i j * MvPolynomial.eval (W i) (K.ker t v u)

variable {W : S → B → ℂ} {K : Kernel B V U}

def Expansion.kernel (E : Expansion W V U) : Kernel B V U :=
  ⟨E.Tag, E.ker⟩

theorem Expansion.expands (E : Expansion W V U) :
    Expands W E.kernel E.mat :=
  ⟨E.aux, E.respect, fun _ _ _ _ => rfl⟩

namespace Kernel

def LowDeg (K : Kernel B V U) (d : ℕ) : Prop :=
  ∀ t v u, (K.ker t v u).totalDegree ≤ d

def size (K : Kernel B V U) : ℕ := Fintype.card K.Tag

theorem LowDeg.mono {n m : ℕ} (h : K.LowDeg n) (le : n ≤ m) : K.LowDeg m :=
  fun t v u => (h t v u).trans le

def mul [Fintype U] (K : Kernel B V U) (L : Kernel B U T) : Kernel B V T where
  Tag := K.Tag × L.Tag
  ker t := K.ker t.1 * L.ker t.2

@[simp] theorem size_mul [Fintype U] (K : Kernel B V U) (L : Kernel B U T) :
    (K.mul L).size = K.size * L.size :=
  Fintype.card_prod _ _

theorem LowDeg.mul [Fintype U] {L : Kernel B U T} {m n : ℕ}
    (h : K.LowDeg m) (g : L.LowDeg n) :
    (K.mul L).LowDeg (m+n) := by
  rintro ⟨t, s⟩ v u
  change ((K.ker t * L.ker s) v u).totalDegree ≤ m+n
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum ..).trans (Finset.sup_le ?_)
  exact fun i _ => (MvPolynomial.totalDegree_mul ..).trans
    (Nat.add_le_add (h t v i) (g s i u))

def single (p : Matrix V U (MvPolynomial B ℂ)) : Kernel B V U where
  Tag := Unit
  ker _ := p

@[simp] theorem size_single (p : Matrix V U (MvPolynomial B ℂ)) :
    (single p).size = 1 := Fintype.card_unit

def constant (B : Type) (M : Matrix V U ℂ) : Kernel B V U :=
  single (M.map MvPolynomial.C)

@[simp] theorem size_constant (B : Type) (M : Matrix V U ℂ) :
    (constant B M).size = 1 := size_single _

theorem constant_lowDeg (B : Type) (M : Matrix V U ℂ) :
    (constant B M).LowDeg 0 := by
  intro _ i j
  exact le_of_eq (MvPolynomial.totalDegree_C _)

end Kernel

namespace Expands
variable {A : Matrix (S × V) (S × U) ℂ}

theorem expansion (h : Expands W K A) :
    ∃ E : Expansion W V U, E.mat = A ∧ E.kernel = K := by
  obtain ⟨aux, h, g⟩ := h
  refine ⟨⟨_,aux,h,K.ker⟩, ?_, rfl⟩
  ext ⟨i, v⟩ ⟨j, u⟩
  exact (g i j v u).symm

theorem mul [Fintype S] [Fintype U]
    {D : Matrix (S × U) (S × T) ℂ} {L : Kernel B U T}
    (h : Expands W K A) (g : Expands W L D) :
    Expands W (K.mul L) (A * D) := by
  obtain ⟨a, ra, ha⟩ := h
  obtain ⟨d, rd, hd⟩ := g
  refine ⟨fun t => a t.1 * d t.2, ?_, ?_⟩
  · rintro ⟨t, s⟩ i j h
    change (a t * d s) i j ≠ 0 at h
    rw [Matrix.mul_apply] at h
    obtain ⟨l, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (ra t i l (left_ne_zero_of_mul h)).trans
      (rd s l j (right_ne_zero_of_mul h))
  intro i j v u
  change _ = ∑ t : K.Tag × L.Tag, (a t.1 * d t.2) i j *
    MvPolynomial.eval (W i) ((K.ker t.1 * L.ker t.2) v u)
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ha, hd, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul_sum]
  -- left: l y t s; right: (t,s) l y. swap l, y through (t,s)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun s _ => ?_))
  by_cases e : a t i l = 0
  · simp only [e, zero_mul]
  · rw [← ra t i l e]
    ring

theorem single (p : Matrix V U (MvPolynomial B ℂ)) (a : Matrix S S ℂ)
    (ha : ∀ i j, a i j ≠ 0 → W i = W j)
    (eq : ∀ i j v u, A (i, v) (j, u) = a i j * MvPolynomial.eval (W i) (p v u)) :
    Expands W (Kernel.single p) A := by
  refine ⟨fun _ => a, fun _ => ha, fun i j v u => ?_⟩
  rw [eq]
  change _ = ∑ _ : Unit, a i j * MvPolynomial.eval (W i) (p v u)
  simp

theorem kron (M : Matrix V U ℂ) (a : Matrix S S ℂ)
    (ha : ∀ i j, a i j ≠ 0 → W i = W j) :
    Expands W (Kernel.constant B M) (a ⊗ₖ M) :=
  single _ a ha (by simp [Matrix.kroneckerMap_apply])

theorem one [DecidableEq V] [DecidableEq (S × V)] :
    Expands W (Kernel.constant B (1 : Matrix V V ℂ)) 1 := by
  classical
  apply single _ (1 : Matrix S S ℂ)
  · simp +contextual [Matrix.one_apply]
  intro i j v u
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

end Expands

section Family

variable {X : Type} [Fintype X] {F : X → Kernel B V U}

/-- Pay for a finite menu of kernels in the alphabet size. -/
def Kernel.union (F : X → Kernel B V U) : Kernel B V U where
  Tag := Σ x, (F x).Tag
  ker t := (F t.1).ker t.2

theorem Kernel.size_union (F : X → Kernel B V U) :
    (union F).size = ∑ x, (F x).size := Fintype.card_sigma

theorem Kernel.lowDeg_union {d : ℕ} (h : ∀ x, (F x).LowDeg d) :
    (Kernel.union F).LowDeg d := fun t => h t.1 t.2

theorem Expands.sum {A : X → Matrix (S × V) (S × U) ℂ}
    (h : ∀ x, Expands W (F x) (A x)) :
    Expands W (Kernel.union F) (∑ x, A x) := by
  choose a ha he using h
  refine ⟨fun t => a t.1 t.2, fun t => ha t.1 t.2, fun i j v u => ?_⟩
  change _ = ∑ t : Σ x, (F x).Tag, a t.1 t.2 i j *
    MvPolynomial.eval (W i) ((F t.1).ker t.2 v u)
  simp only [Fintype.sum_sigma, Matrix.sum_apply, he]

theorem Expands.zero : Expands W K 0 :=
  ⟨fun _ => 0, by simp, by simp⟩

theorem Expands.union {x : X} {A : Matrix (S × V) (S × U) ℂ}
    (h : Expands W (F x) A) :
    Expands W (Kernel.union F) A := by
  classical
  have g (y : X) : Expands W (F y) (if x = y then A else 0) := by
    split
    · subst y; exact h
    · exact .zero
  simpa using Expands.sum g

end Family

/-! ## Kernel chains -/

section Chain

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [DecidableEq (X 0)]

def Kernel.chain (f : ∀ i, Kernel B (X (i+1)) (X i)) : ∀ n, Kernel B (X n) (X 0)
  | 0 => Kernel.constant B 1
  | n+1 => (f n).mul (chain f n)

variable {f : ∀ i, Kernel B (X (i+1)) (X i)}

theorem Kernel.chain_lowDeg {d n : ℕ} (h : ∀ i < n, (f i).LowDeg d) :
    (chain f n).LowDeg (n * d) := by
  induction n with
  | zero => rw [chain, zero_mul]; exact constant_lowDeg _ _
  | succ n ih =>
    rw [chain, Nat.succ_mul, Nat.add_comm (n * d)]
    exact (h n (Nat.lt_succ_self n)).mul (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

theorem Kernel.size_chain (f : ∀ i, Kernel B (X (i+1)) (X i)) (n : ℕ) :
    (chain f n).size = ∏ i ∈ Finset.range n, (f i).size := by
  induction n with
  | zero => simp [chain]
  | succ n ih => rw [chain, size_mul, ih, Finset.prod_range_succ, Nat.mul_comm]

theorem Kernel.size_chain_le {n : ℕ} {h : ℝ} (g : ∀ i < n, ((f i).size : ℝ) ≤ Real.exp h) :
    ((chain f n).size : ℝ) ≤ Real.exp (n * h) := by
  rw [size_chain, Nat.cast_prod, Real.exp_nat_mul]
  exact le_trans (Finset.prod_le_prod₀ (by intros; positivity)
    (fun i hi => g i (Finset.mem_range.mp hi))) (by simp)

theorem expands_msteps [Fintype S] [DecidableEq (S × X 0)]
    {A : ∀ i, Matrix (S × X (i+1)) (S × X i) ℂ} {n : ℕ}
    (h : ∀ i < n, Expands W (f i) (A i)) :
    Expands W (Kernel.chain f n) (msteps (V := fun i => S × X i) A n) := by
  induction n with
  | zero => rw [Kernel.chain, msteps]; exact .one
  | succ n ih =>
    rw [Kernel.chain, msteps]
    exact (h n (Nat.lt_succ_self n)).mul (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

end Chain

end OAI.NumberTheory.Transcendence.Compiler
