module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Edge

/-!
# Exchange square

Paper 4, local algebra.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Gauge (matrix)

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S]

/--
The exchange equation for a square is
`Dₓ g Dᵧ = a Dᵧ b Dₓ c`.
We write it with `D` = `Step.shrink`, instead of the usual diagonal steps;
the same scalar on both sides cancels.
-/
@[ext]
structure Square (n : ℕ) (E R : Type) [CommRing R] where
  g : Gauge n E R
  a : Gauge n E R
  b : Gauge n E R
  c : Gauge n E R

variable (d : Square n E R) (x y : Step n E) (γ α : R)

def Square.Valid : Prop :=
  x.shrink γ * matrix d.g * y.shrink α =
    matrix d.a * y.shrink α * matrix d.b * x.shrink γ * matrix d.c

def Square.swap : Square n E R := ⟨d.b, d.a⁻¹, d.g, d.c⁻¹⟩

@[simp] lemma Square.swap_swap : d.swap.swap = d := by
  cases d; simp [swap]

def Square.map (f : R →+* S) : Square n E S :=
  ⟨Gauge.map f d.g, Gauge.map f d.a, Gauge.map f d.b, Gauge.map f d.c⟩

/-- Transport matrices crossing the old second step to the new first step. -/
def Square.K : MatFamily n E R := matrix d.a⁻¹ * x.shrink γ * matrix d.g

def Square.T : MatFamily n E R := matrix d.b * x.shrink γ * matrix d.c

/-- Cleared inverse. -/
def Square.K' : MatFamily n E R := matrix d.g⁻¹ * x.rev.shrink γ * matrix d.a

def Square.T' : MatFamily n E R := matrix d.c⁻¹ * x.rev.shrink γ * matrix d.b⁻¹

variable {d x y γ α}

lemma drop_matrix (u : Gauge n E R) (v : MatFamily n E R) :
    matrix u⁻¹ * (matrix u * v) = v := by
  rw [← mul_assoc, Gauge.matrix_inv_mul_matrix, one_mul]

lemma drop_matrix_inv (u : Gauge n E R) (v : MatFamily n E R) :
    matrix u * (matrix u⁻¹ * v) = v := by
  rw [← mul_assoc, Gauge.matrix_mul_matrix_inv, one_mul]

lemma Square.Valid.swap (h : d.Valid x y γ α) : d.swap.Valid y x α γ := by
  replace h := congrArg (fun v => matrix d.a⁻¹ * v * matrix d.c⁻¹) h
  simpa only [Valid, Square.swap, mul_assoc, Gauge.matrix_mul_matrix_inv, mul_one,
    drop_matrix] using h.symm

lemma Square.Valid.map (h : d.Valid x y γ α) (f : R →+* S) :
    (d.map f).Valid x y (f γ) (f α) := by
  simpa only [Valid, Square.map, Gauge.matrix_map, map_mul, Step.map_shrink] using
    congrArg (MatFamily.map f) h

lemma Square.valid_map_iff {f : R →+* S} (hf : Function.Injective f) :
    (d.map f).Valid x y (f γ) (f α) ↔ d.Valid x y γ α := by
  refine ⟨fun h => MatFamily.map_injective hf ?_, fun h => h.map _⟩
  simpa only [map_mul, Step.map_shrink]

lemma shrink_scale_diag (x : Step n E) (u : Rˣ) :
    ∃ z : Rˣ, x.shrink u.val = z.val • matrix (x.diag u) := by
  unfold Step.diag
  split
  · exact ⟨1, (one_smul R _).symm⟩
  · let v := x.rev.shrinkUnit u
    refine ⟨u, ?_⟩
    have h : x.shrink u.val * matrix v = u.val • (1 : MatFamily n E R) :=
      x.shrink_mul_shrink_rev u.val
    replace h := congrArg (· * matrix v⁻¹) h
    rwa [mul_assoc, Gauge.matrix_mul_matrix_inv, mul_one, smul_mul_assoc, one_mul] at h

lemma Square.valid_unit_iff {u v : Rˣ} :
    d.Valid x y u.val v.val ↔
      x.diag u * d.g * y.diag v = d.a * y.diag v * d.b * x.diag u * d.c := by
  obtain ⟨s, hs⟩ := shrink_scale_diag x u
  obtain ⟨t, ht⟩ := shrink_scale_diag y v
  rw [Valid, hs, ht, ← Gauge.matrix_injective.eq_iff]
  simp only [map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm s.val t.val]
  exact (MulAction.injective (t*s)).eq_iff

lemma Square.valid_iff : d.Valid x y γ α ↔
    d.K x γ * y.shrink α = y.shrink α * d.T x γ := by
  constructor
  · intro h
    simpa only [K, T, mul_assoc, drop_matrix] using congrArg (matrix d.a⁻¹ * ·) h
  · intro h
    simpa only [K, T, mul_assoc, drop_matrix_inv, Valid] using congrArg (matrix d.a * ·) h

lemma wrap_comp (a b : Gauge n E R) (x : Step n E) (γ : R) :
    (matrix a * x.shrink γ * matrix b) * (matrix b⁻¹ * x.rev.shrink γ * matrix a⁻¹) =
      γ • (1 : MatFamily n E R) := by
  simp only [mul_assoc, drop_matrix_inv]
  rw [← mul_assoc (x.shrink γ), Step.shrink_mul_shrink_rev, smul_mul_assoc, one_mul,
    mul_smul_comm, Gauge.matrix_mul_matrix_inv]

variable (d x γ) in
lemma Square.K_mul_K' :
    d.K x γ * d.K' x γ = γ • (1 : MatFamily n E R) := by
  simpa only [inv_inv, K, K'] using wrap_comp d.a⁻¹ d.g x γ

variable (d x γ) in
lemma Square.K'_mul_K :
    d.K' x γ * d.K x γ = γ • (1 : MatFamily n E R) := by
  simpa only [inv_inv, Step.rev_rev, K, K'] using wrap_comp d.g⁻¹ d.a x.rev γ

variable (d x γ) in
lemma Square.T_mul_T' :
    d.T x γ * d.T' x γ = γ • (1 : MatFamily n E R) :=
  wrap_comp d.b d.c x γ

variable (d x γ) in
lemma Square.T'_mul_T :
    d.T' x γ * d.T x γ = γ • (1 : MatFamily n E R) := by
  simpa only [inv_inv, Step.rev_rev, T, T'] using wrap_comp d.c⁻¹ d.b⁻¹ x.rev γ

lemma scalar_injective (hα : IsRegular α) :
    Function.Injective (fun X : MatFamily n E R => α • X) := by
  intro X Y h
  ext e i j
  exact hα.left (congrArg (fun Z => Z e i j) h)

lemma regular_of_factors (hα : IsRegular α) {X Y : MatFamily n E R}
    (hl : X * Y = α • (1 : MatFamily n E R)) (hr : Y * X = α • (1 : MatFamily n E R)) :
    IsRegular X := by
  constructor
  · intro a b h
    apply scalar_injective hα
    simpa only [← mul_assoc, hr, smul_mul_assoc, one_mul] using congrArg (Y * ·) h
  · intro a b h
    apply scalar_injective hα
    simpa only [mul_assoc, hl, mul_smul_comm, mul_one] using congrArg (· * Y) h

lemma rev_shrink_mul_shrink (y : Step n E) (α : R) :
    y.rev.shrink α * y.shrink α = α • (1 : MatFamily n E R) := by
  simpa using y.rev.shrink_mul_shrink_rev α

lemma regular_shrink (y : Step n E) (hα : IsRegular α) :
    IsRegular (y.shrink α) :=
  regular_of_factors hα (y.shrink_mul_shrink_rev _) (rev_shrink_mul_shrink y _)

lemma across_of_mul (hα : IsRegular α) {X Y : MatFamily n E R}
    (h : X * y.shrink α = y.shrink α * Y) : y.Across α X Y := by
  refine ⟨h.symm, (regular_shrink y hα).left ?_⟩
  dsimp only
  rw [← mul_assoc, ← mul_assoc, ← h, mul_assoc X, Step.shrink_mul_shrink_rev,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

lemma Square.Valid.across (h : d.Valid x y γ α) (hα : IsRegular α) :
    y.Across α (d.K x γ) (d.T x γ) :=
  across_of_mul hα (Square.valid_iff.mp h)

lemma Square.Valid.across' (h : d.Valid x y γ α) (hγ : IsRegular γ) (hα : IsRegular α) :
    y.Across α (d.K' x γ) (d.T' x γ) := by
  apply across_of_mul hα
  apply (regular_of_factors hγ (d.K_mul_K' x γ) (d.K'_mul_K x γ)).left
  dsimp only
  rw [← mul_assoc, d.K_mul_K', ← mul_assoc, Square.valid_iff.mp h, mul_assoc,
    d.T_mul_T', smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- Collision gauge compatibility. All frame changes point from d to d'. -/
structure Square.Coheres (d d' : Square n E R)
    (P : x.Edge γ) (Q U : y.Edge α) (V : x.Edge γ) : Prop where
  g : P.dst * d.g = d'.g * Q.src
  a : P.src * d.a = d'.a * U.src
  b : U.dst * d.b = d'.b * V.src
  c : V.dst * d.c = d'.c * Q.dst

variable {d' : Square n E R} {P : x.Edge γ} {Q U : y.Edge α} {V : x.Edge γ}

lemma Square.Coheres.swap (h : d.Coheres d' P Q U V) :
    d.swap.Coheres d'.swap U V P Q := by
  refine ⟨h.b, ?_, h.g, ?_⟩
  · change U.src * d.a⁻¹ = d'.a⁻¹ * P.src
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h.a, mul_inv_cancel_right]
  · change Q.dst * d.c⁻¹ = d'.c⁻¹ * V.dst
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h.c, mul_inv_cancel_right]

lemma Square.Coheres.K (h : d.Coheres d' P Q U V) :
    matrix U.src * d.K x γ = d'.K x γ * matrix Q.src := by
  have h₁ : matrix U.src * matrix d.a⁻¹ = matrix d'.a⁻¹ * matrix P.src :=
    congrArg matrix h.swap.a
  rw [Square.K, Square.K, ← mul_assoc, ← mul_assoc, h₁, mul_assoc _ _ (x.shrink γ),
    ← P.across.1]
  simp only [mul_assoc]
  rw [← map_mul, h.g, map_mul]

lemma Square.Coheres.T (h : d.Coheres d' P Q U V) :
    matrix U.dst * d.T x γ = d'.T x γ * matrix Q.dst := by
  rw [Square.T, Square.T, ← mul_assoc, ← mul_assoc, ← map_mul, h.b, map_mul,
    mul_assoc _ _ (x.shrink γ), ← V.across.1]
  simp only [mul_assoc]
  rw [← map_mul, h.c, map_mul]

structure PairReg (γ α : R) : Prop where
  fst : IsRegular γ
  snd : IsRegular α
  sep ⦃x : R⦄ : α ∣ γ * x → α ∣ x

lemma PairReg.symm (h : PairReg γ α) : PairReg α γ := by
  refine ⟨h.snd, h.fst, ?_⟩
  rintro x ⟨y, hy⟩
  obtain ⟨z, rfl⟩ := h.sep ⟨x, hy.symm⟩
  exact ⟨z, h.snd.left (hy.trans (mul_left_comm ..))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange

/-! ## Existence and uniqueness of the new gauge changes -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Gauge (matrix)
open Step

variable {n : ℕ} {E R : Type} [CommRing R] {x y : Step n E} {γ α : R}

def two (x y : Step n E) (γ α : R) (g : Gauge n E R) : MatFamily n E R :=
  x.shrink γ * matrix g * y.shrink α

variable {g g' l r : Gauge n E R}

private lemma through (h : PairReg γ α) {X Y : MatFamily n E R}
    (e : α • X = x.shrink γ * Y) :
    ∃ Z, X = x.shrink γ * Z := by
  have hdiv (d : E) (i j : Fin n) : ∃ z, X d i j = (if x.High d i then γ else 1) * z := by
    split
    · rename_i hi
      apply h.symm.sep
      exact ⟨Y d i j, by
        simpa [shrink, hi] using congrArg (fun Z => Z d i j) e⟩
    · exact ⟨_, (one_mul _).symm⟩
  choose Z hZ using hdiv
  refine ⟨fun d => Matrix.of (Z d), ?_⟩
  ext d i j
  simpa [shrink] using hZ d i j

private lemma left_triangle (h : PairReg γ α)
    (e : matrix l * two x y γ α g = two x y γ α g' * matrix r) :
    ∃ Z, matrix l * x.shrink γ = x.shrink γ * Z := by
  let m := y.rev.shrink α * matrix g⁻¹
  have ht : two x y γ α g * m = α • x.shrink γ := by
    rw [two, mul_assoc]
    unfold m
    rw [← mul_assoc (y.shrink α), shrink_mul_shrink_rev, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_assoc, Gauge.matrix_mul_matrix_inv, mul_one]
  replace e := congrArg (· * m) e
  rw [mul_assoc, ht, mul_smul_comm] at e
  unfold two at e
  simp only [mul_assoc] at e
  exact through h e

private lemma left_edge (h : PairReg γ α)
    (e : matrix l * two x y γ α g = two x y γ α g' * matrix r) :
    ∃ u : Gauge n E R, matrix l * x.shrink γ = x.shrink γ * matrix u := by
  have e' : matrix l⁻¹ * two x y γ α g' = two x y γ α g * matrix r⁻¹ := by
    simpa only [mul_assoc, Gauge.matrix_mul_matrix_inv, mul_one, drop_matrix] using
      congrArg (fun X => matrix l⁻¹ * (X * matrix r⁻¹)) e.symm
  obtain ⟨X, eX⟩ := left_triangle h e
  obtain ⟨Y, eY⟩ := left_triangle h e'
  refine ⟨Gauge.ofMatrix X Y ?_ ?_, eX⟩
  all_goals
    apply (regular_shrink x h.fst).left
    dsimp only
    rw [mul_one, ← mul_assoc]
  · rw [← eX, mul_assoc, ← eY, drop_matrix_inv]
  · rw [← eY, mul_assoc, ← eX, drop_matrix]

theorem exists_edges (h : PairReg γ α)
    (e : matrix l * two x y γ α g = two x y γ α g' * matrix r) :
    ∃ (P : x.Edge γ) (Q : y.Edge α),
      P.src = l ∧ Q.dst = r ∧ P.dst * g = g' * Q.src := by
  obtain ⟨u, hu⟩ := left_edge h e
  let v := g'⁻¹ * (u * g)
  have mid : u * g = g' * v := (mul_inv_cancel_left _ _).symm
  refine ⟨Edge.mk _ _ (across_of_mul h.fst hu), Edge.mk v r (across_of_mul h.snd ?_),
    rfl, rfl, mid⟩
  have aux : matrix u * (matrix g * y.shrink α) = matrix g' * (y.shrink α * matrix r) := by
    apply (regular_shrink x h.fst).left
    dsimp only
    rw [← mul_assoc, ← hu]
    simpa only [two, mul_assoc] using e
  simpa only [v, map_mul, mul_assoc, drop_matrix] using
    congrArg (matrix g'⁻¹ * ·) aux

lemma two_edges {P : x.Edge γ} {Q : y.Edge α} (mid : P.dst * g = g' * Q.src) :
    matrix P.src * two x y γ α g = two x y γ α g' * matrix Q.dst := by
  unfold two
  rw [← mul_assoc, ← mul_assoc, ← P.across.1, mul_assoc _ _ (matrix g), ← map_mul, mid,
    map_mul]
  simp only [mul_assoc]
  rw [Q.across.1]

variable {d d' : Square n E R}

lemma Square.Valid.two_eq (hd : d.Valid x y γ α) :
    two x y γ α d.g = matrix d.a * two y x α γ d.b * matrix d.c := by
  simpa only [two, mul_assoc, Square.Valid] using hd

theorem exists_coheres (h : PairReg γ α) (hd : d.Valid x y γ α) (hd' : d'.Valid x y γ α)
    {P : x.Edge γ} {Q : y.Edge α} (mid : P.dst * d.g = d'.g * Q.src) :
    ∃ U V, d.Coheres d' P Q U V := by
  have he := two_edges mid
  rw [hd.two_eq, hd'.two_eq] at he
  let l := d'.a⁻¹ * (P.src * d.a)
  let r := d'.c * Q.dst * d.c⁻¹
  have he' : matrix l * two y x α γ d.b = two y x α γ d'.b * matrix r := by
    simpa only [l, r, map_mul, mul_assoc, Gauge.matrix_mul_matrix_inv, mul_one, drop_matrix] using
      congrArg (fun X => matrix d'.a⁻¹ * (X * matrix d.c⁻¹)) he
  obtain ⟨U, V, hs, ht, e⟩ := exists_edges h.symm he'
  refine ⟨U, V, mid, ?_, e, ?_⟩
  · rw [hs, show d'.a * l = P.src * d.a from mul_inv_cancel_left _ _]
  · rw [ht]
    exact inv_mul_cancel_right _ _

lemma edge_ext_src (h : IsRegular γ) {P P' : x.Edge γ} (e : P.src = P'.src) : P = P' := by
  refine Edge.ext e (Gauge.matrix_injective ((regular_shrink x h).left ?_))
  dsimp only
  rw [P.across.1, e, P'.across.1]

theorem unique_coheres (h : PairReg γ α) {P : x.Edge γ} {Q : y.Edge α}
    {U U' : y.Edge α} {V V' : x.Edge γ}
    (e : d.Coheres d' P Q U V) (e' : d.Coheres d' P Q U' V') :
    U = U' ∧ V = V' := by
  obtain rfl : U = U' := edge_ext_src h.snd (mul_left_cancel (e.a.symm.trans e'.a))
  exact ⟨rfl, edge_ext_src h.fst (mul_left_cancel (e.b.symm.trans e'.b))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
