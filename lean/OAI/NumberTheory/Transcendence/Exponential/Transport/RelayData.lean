module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Center
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Score
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Grid
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Tile

/-!
# A relay from drive to score

Part of the core argument for transport of independent columns. This file:
the setup, allowed commands, and the interpretation of shear and translation
commands at the two kinds of embeddings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport
open Matrix MatrixApprox PolyAction Lift Layout Groups Fintype
open scoped Kronecker

-- Nested state spaces over finite types.
set_option synthInstance.maxSize 1024

section
variable {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]
variable {V : Type} [DecidableEq V] [Fintype V]

/-- Parallel view: the action in each column is identical. -/
def View.parallel (R : Pair K p V) (Col : Type) [DecidableEq Col] [Fintype Col] :
    View R (Col × V) where
  promote :=
    { toFun := fun A => 1 ⊗ₖ A
      map_one' := one_kronecker_one
      map_mul' := by intros; rw [← mul_kronecker_mul, Matrix.one_mul] }
  natural := by intros; simp [map_kronecker]
  entries := by
    intro A _ M i j
    by_cases h : i.1 = j.1
    · right; right; exact ⟨i.2,j.2,by simp [one_apply, h]⟩
    · left; simp [one_apply, h]
  D := glCopies Col R.tr
  intertwine f _ _ h := by
    simp [glCopies_val, map_kronecker, ← mul_kronecker_mul, h]

variable {ℓ : Nat.Primes} {R : Pair K p V} {e : V → ℤ}

lemma Fixed.neg (h : Fixed R ℓ e) : Fixed R ℓ (-e) := by
  have eq (A : Type) [Ring A] : ivec A (-e) = - ivec A e := by ext; simp [ivec]
  constructor
  · rw [eq, mulVec_neg, h.left]
  · rw [eq, mulVec_neg, h.right]
  · rw [eq, mulVec_neg, h.tr]
  · intro δ σ; rw [eq, mulVec_neg, h.pass]

lemma Fixed.passMod (h : Fixed R ℓ e) (m : ℕ) (δ σ : GK K) :
    (R.passMod ℓ m δ σ).val *ᵥ ivec _ e = ivec _ e := by
  have eq := congrArg (fun v => PadicInt.toZModPow m ∘ v) (h.pass δ σ)
  have hvec : PadicInt.toZModPow m ∘ ivec ℤ_[ℓ.val] e = ivec _ e := by ext; simp [ivec]
  rw [← hvec]
  convert eq using 1
  exact funext fun i => ((PadicInt.toZModPow (p := ℓ.val) m).map_mulVec _ _ i).symm

variable {ι : Type} [DecidableEq ι] [Fintype ι]

lemma Projects.passMod {π : Matrix ι V ℤ} {X : Pair K p ι}
    (h : Projects R X π ℓ) (m : ℕ) (δ σ : GK K) :
    imat _ π * (R.passMod ℓ m δ σ).val = (X.passMod ℓ m δ σ).val * imat _ π := by
  have eq := congrArg (·.map (PadicInt.toZModPow m)) (h.pass δ σ)
  rw [Matrix.map_mul, Matrix.map_mul] at eq
  rw [show imat _ π = (imat ℤ_[ℓ.val] π).map (PadicInt.toZModPow m) by ext; simp [imat]]
  exact eq
end

namespace Relay

/-- Slack exponent. -/
def slack (c : ℕ) := 20 * (c + 1)

/-- Command count. -/
def count (cells n c : ℕ) := cells * (n * (2 * (c * (4 * c + 4))))

/-- Exponent overhead per side-length. -/
def overhead (B L n v : ℕ) := B * v + L * (n * v + v)

/-- Fixed-scale packet. -/
structure Kit where
  K : IntermediateField ℚ ℂ
  p : ℕ
  [prime : Fact p.Prime]
  ℓ : Nat.Primes
  S : Scale ℓ
  c : ℕ
  d : ℕ
  E : ℕ
  h : ℕ

  ι : Type
  [decI : DecidableEq ι]
  [finI : Fintype ι]
  X : Pair K p ι
  V : Type
  [decV : DecidableEq V]
  [finV : Fintype V]
  R : Pair K p V
  wt : V → ℕ
  weight : ∀ i, wt i ≤ d
  π : Matrix ι V ℤ
  projects : Projects R X π ℓ

  H : Type
  [decH : DecidableEq H]
  [finH : Fintype H]
  [neH : Nonempty H]
  cmd : Type
  [finCmd : Fintype cmd]
  panel : Panel V S H cmd
  valid : panel.Valid wt c E
  excite : Excites R S π wt d c panel.g
  ctr : Center S ι

  deg_gap : ctr.m * S.s ^ 4 ≤ S.deg
  acc_gap : S.a + 10 ≤ S.B
  level_gap : slack c + 2 * (S.B * d) ≤ S.L
  large : 10 ≤ S.s
  large_L : S.L ≤ S.s
  large_V : card V ≤ S.s
  large_lens : card (Fin h × ι) ≤ S.s
  large_axes : card (Fin h × V) + card (Fin h × Fin h) + 1 ≤ S.s
  large_x : card (V × (Fin h × ι)) ≤ S.s
  large_pi : ∀ i j, (π i j).natAbs ≤ S.s
  large_P : MatSmall S.s R.left.P.val
  large_inv : MatSmall S.s R.left.P⁻¹.val
  /-- Score tolerance. -/
  ε : ℝ
  /-- Rank tolerance for drive gates. -/
  η : ℝ
  /-- Rank tolerance for one cell. -/
  μ : ℝ
  cell_rank : card (Fin h × Fin h) * μ ≤ η
  cell_rank_pos : 0 < μ
  tol : 3 * η ≤ ε / (count (card (Fin h × Fin h)) (card ι) c + 1 : ℝ)
  large_tol : (S.s : ℝ)⁻¹ ≤ η

namespace Kit

attribute [instance] prime decI finI decV finV decH finH neH finCmd

variable (P : Kit)

abbrev L : Layout where
  n := P.S.N
  V := P.V
  T := P.ι
  Row := Fin P.h
  Col := Fin P.h
  Pad := P.ctr.Pad
  d := P.S.deg
  m := P.ctr.m

abbrev Aux := P.L.book.Lower × P.L.Shell P.H
abbrev State := P.L.State P.H
abbrev DriveSt := P.S.State P.H P.L.Axis

def v : View P.R P.L.Axis := View.parallel P.R P.L.Col

abbrev D := slack P.c
abbrev e := P.E + P.h * overhead P.S.B P.S.L (card P.ι) (card P.V)
abbrev t := count (card P.L.Cell) (card P.ι) P.c
abbrev save (T : ℕ) := T * card P.L.Cell
abbrev limit := P.ε / (P.t + 1 : ℝ)

/-- One row, multiple of the projection matrix. -/
structure Shear where
  i : P.L.Row
  q : ℤ
  fits : q.natAbs * P.S.M ^ P.d ≤ P.S.width P.D

/-- One column, invariant vector. -/
structure Seed where
  j : P.L.Col
  vec : P.V → ℤ
  fixed : Fixed P.R P.ℓ vec
  fits : P.S.InBox P.wt P.c vec

private def cage {m : ℕ} (x : ℤ) (hx : x.natAbs ≤ m) : Set.Icc (-(m : ℤ)) m :=
  ⟨x, by constructor <;> omega⟩

instance : Finite P.Shear := by
  have h (x : P.Shear) : x.q.natAbs ≤ P.S.width P.D :=
    (Nat.le_mul_of_pos_right _ (pow_pos P.S.M_pos _)).trans x.fits
  exact Finite.of_injective (fun x => (x.i, cage x.q (h x))) (by
    rintro ⟨i, q, _⟩ ⟨j, r, _⟩ e
    have hij : i = j := congrArg Prod.fst e
    have hqr : q = r := congrArg (fun a => a.2.val) e
    subst j r
    rfl)

instance : Finite P.Seed :=
  Finite.of_injective (fun y => (y.j, fun i => cage (y.vec i) (y.fits i))) (by
    rintro ⟨i, x, _, _⟩ ⟨j, y, _, _⟩ e
    have hij : i = j := congrArg Prod.fst e
    have hxy : x = y := funext fun k => congrArg (fun a => (a.2 k).val) e
    subst j y
    rfl)

instance : Neg P.Shear :=
  ⟨fun x => ⟨x.i, -x.q, by rw [Int.natAbs_neg]; exact x.fits⟩⟩

instance : Neg P.Seed :=
  ⟨fun y => ⟨y.j, -y.vec, y.fixed.neg, fun i => by simpa using y.fits i⟩⟩

abbrev Cmd := P.cmd ⊕ P.Shear ⊕ P.Seed

variable (x : P.Shear) (y : P.Seed)

def Xarg : P.L.XDir ℤ :=
  of fun (i,t) k => if i = x.i then x.q * P.π t k else 0

def Yarg : P.L.YDir ℤ :=
  of fun k j => if j = y.j then y.vec k else 0

lemma Xarg_neg : P.Xarg (-x) = -P.Xarg x := by
  ext ⟨i,t⟩ k
  change (if i = x.i then (-x.q) * _ else (0 : ℤ)) = _
  simp [Xarg, apply_ite Neg.neg]

lemma Yarg_neg : P.Yarg (-y) = -P.Yarg y := by
  ext i j
  change (if j = y.j then -(y.vec i) else 0) = _
  simp [Yarg, apply_ite Neg.neg]

variable {A B : Type} [CommRing A] [CommRing B]

lemma invariant_Y (C : Matrix P.V P.V A) (h : C *ᵥ ivec A y.vec = ivec A y.vec) :
    C * imat A (P.Yarg y) = imat A (P.Yarg y) := by
  refine Matrix.ext_col fun j => ?_
  change C *ᵥ (imat A (P.Yarg y)).col j = _
  rw [show (imat A (P.Yarg y)).col j = if j = y.j then ivec A y.vec else 0 by
    ext i; simp [Yarg, ivec, imat, ite_apply]]
  split_ifs <;> simp [h]

lemma invariant_X (D : GL P.ι A) (C : Matrix P.V P.V A)
    (h : imat A P.π * C = D.val * imat A P.π) :
    imat A (P.Xarg x) * C = (glCopies P.L.Row D).val * imat A (P.Xarg x) := by
  ext ⟨i,t⟩ k
  suffices (imat A (P.Xarg x) * C) (i,t) k =
      (if i = x.i then (x.q : A) else 0) * (imat A P.π * C) t k by
    rw [this, h, mul_apply, mul_apply, sum_prod_type]
    simp [Xarg, imat, glCopies_val_apply, Finset.mul_sum, mul_left_comm]
  simp [Xarg, imat, mul_apply, Finset.mul_sum, mul_assoc]

/-- Shear from a row. -/
def ribbon (α : P.ι → A) := P.L.sense α * imat A (P.Xarg x)

lemma ribbon_mul (α : P.ι → A) (D : GL P.ι A) (C : GL P.V A)
    (h : imat A P.π * C.val = D.val * imat A P.π) :
    P.ribbon x α * C.val = P.ribbon x (α ᵥ* D.val) := by
  rw [ribbon, Matrix.mul_assoc, P.invariant_X x D C.val h, ← Matrix.mul_assoc]
  have : P.L.sense α * (glCopies P.L.Row D).val = P.L.sense (α ᵥ* D.val) := by
    ext i ⟨j,k⟩
    rw [sense_mul]
    simp [glCopies_val_apply, sense, vecMul, dotProduct]
  rw [this, ribbon]

lemma map_ribbon (α : P.ι → A) (f : A →+* B) :
    (P.ribbon x α).map f = P.ribbon x (f ∘ α) := by
  rw [ribbon, ribbon, Matrix.map_mul]
  congr 1
  · ext; simp [sense, apply_ite f]
  · ext; simp [imat]

/-! ## Additive commands -/

def pad (A : Type) [Semiring A] : P.L.PadRule A :=
  fun v => basisMap A (· + P.ctr.pad v)

lemma pad_rep : P.L.PadRep (P.pad A) := by
  constructor
  · simp [pad]; exact basisMap_id A
  · intro v w
    rw [pad, pad, pad, ← basisMap_comp]
    congr 1
    funext t
    rw [map_add, Function.comp_apply, add_assoc, add_comm (P.ctr.pad w)]

lemma map_pad (f : A →+* B) :
    (fun v => (P.pad A v).map f) = P.pad B := by
  ext; simp [pad, basisMap_apply]

abbrev Gate (A : Type) := Matrix P.State P.State A

def shear (α : P.ι → A) : P.Gate A :=
  P.L.rawX (P.pad A) (fun j => imat _ (P.Xarg x) * (P.panel.frame j).val) (P.ribbon x α)

def seed (A : Type) [CommRing A] : P.Gate A :=
  P.L.rawY (fun j => P.L.dy (P.panel.frame j) (P.Yarg y)) (imat A (P.Yarg y))

lemma map_shear (α : P.ι → A) (f : A →+* B) :
    (P.shear x α).map f = P.shear x (f ∘ α) := by
  rw [shear, map_rawX, map_ribbon, map_pad, shear]

lemma map_seed (f : A →+* B) :
    (P.seed y A).map f = P.seed y B := by
  rw [seed, map_rawY, seed]
  congr 1
  ext; simp [imat]

/-- Reference comparison. -/
def left (α : P.ι → ℂ) : P.L.System where
  C := P.R.left.P
  ℓ := α ᵥ* P.X.left.P.val
  twist := 1
  p := P.pad ℂ
  padRep := P.pad_rep

variable (α : P.ι → ℂ)

lemma shear_left :
    P.shear x α = (P.left α).X P.panel.frame (P.Xarg x) := by
  rw [shear, System.X]
  congr 1
  · funext j
    have : (P.left α).turn = glCopies P.L.Row 1 := rfl
    rw [System.dx, this, map_one, Units.val_one, Matrix.one_mul]; rfl
  · change _ = P.ribbon x (α ᵥ* P.X.left.P.val) * P.R.left.P⁻¹.val
    rw [← P.ribbon_mul x α _ _ P.projects.left, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

lemma seed_left :
    P.seed y ℂ = (P.left α).Y P.panel.frame (P.Yarg y) := by
  rw [seed, System.Y]
  congr 1
  exact (P.invariant_Y y _ y.fixed.left).symm

lemma step_left (w : P.ι → ℤ) :
    (P.left α).step w =
      P.ctr.shift (α ⬝ᵥ (P.X.left.P.val *ᵥ ivec ℂ w)) (P.ctr.pad (ivec _ w)) := by
  rw [dotProduct_mulVec, System.step]
  have : (P.left α).twist = 1 := rfl
  rw [this, Units.val_one, one_mulVec]
  rfl

variable (δ σ : GK P.K) (β : P.ι → ℂ)

/-- Terminal passage (output). -/
def out := P.X.passMod P.ℓ P.S.level δ σ
/-- Terminal passage (auxiliary). -/
def aux := P.R.passMod P.ℓ P.S.level δ σ

def frame (j : P.H) := P.aux δ σ * P.panel.frame j

/-- Terminal comparison. -/
def right : P.L.System where
  C := P.R.right.P
  ℓ := β ᵥ* P.X.right.P.val
  twist := (P.out δ σ)⁻¹
  p := P.pad ℂ
  padRep := P.pad_rep

lemma shear_right :
    P.shear x β = (P.right δ σ β).X (P.frame δ σ) (P.Xarg x) := by
  rw [shear, System.X]
  congr 1
  · funext j
    have h := P.invariant_X x (P.out δ σ) (P.aux δ σ).val (P.projects.passMod ..)
    change _ = (glCopies P.L.Row (P.out δ σ)⁻¹).val * imat _ (P.Xarg x) *
      ((P.aux δ σ).val * (P.panel.frame j).val)
    rw [map_inv, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (P.aux δ σ).val, h,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · change _ = P.ribbon x (β ᵥ* P.X.right.P.val) * P.R.right.P⁻¹.val
    rw [← P.ribbon_mul x β _ _ P.projects.right, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

lemma seed_right :
    P.seed y ℂ = (P.right δ σ β).Y (P.frame δ σ) (P.Yarg y) := by
  rw [seed, System.Y]
  congr 1
  · funext j
    have h := P.invariant_Y y (P.aux δ σ).val (y.fixed.passMod ..)
    rw [dy, dy, frame, _root_.mul_inv_rev, Units.val_mul]
    unfold imat at h
    rw [Matrix.mul_assoc]
    congr 1
    nth_rw 2 [← h]
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · exact (P.invariant_Y y _ y.fixed.right).symm

lemma step_right (w : P.ι → ℤ) :
    (P.right δ σ β).step w =
      P.ctr.shift (β ⬝ᵥ (P.X.right.P.val *ᵥ ivec ℂ w))
        (P.ctr.pad ((P.out δ σ)⁻¹.val *ᵥ ivec _ w)) := by
  rw [dotProduct_mulVec]
  rfl

/-! ## Rank bookkeeping -/

lemma η_pos : 0 < P.η :=
  lt_of_lt_of_le (inv_pos.mpr (by exact_mod_cast P.S.s_pos)) P.large_tol

lemma η_le : P.η ≤ P.limit :=
  le_trans (by linarith [P.η_pos] : P.η ≤ 3 * P.η) P.tol

lemma limit_pos : 0 < P.limit := P.η_pos.trans_le P.η_le

lemma limit_le : P.limit ≤ P.ε :=
  calc
    P.limit ≤ P.limit * (P.t + 1 : ℝ) := le_mul_of_one_le_right P.limit_pos.le (by simp)
    _ = _ := div_mul_cancel₀ _ (by positivity)

lemma s2 : 2 ≤ P.S.s := le_trans (by decide) P.large

lemma s1 : 1 ≤ (P.S.s : ℝ) := by exact_mod_cast P.S.s_pos

lemma s_pos : 0 < (P.S.s : ℝ) := by exact_mod_cast P.S.s_pos

lemma axes : card P.L.Axis ≤ P.S.s :=
  (Nat.le_add_right _ _).trans ((Nat.le_succ _).trans P.large_axes)

lemma cells : card P.L.Cell ≤ P.S.s :=
  (Nat.le_add_left _ _).trans ((Nat.le_succ _).trans P.large_axes)

lemma waste : P.L.book.waste ≤ P.η := by
  have hc : card P.L.Cell * P.ctr.m ≤ P.S.deg :=
    calc
      _ ≤ P.S.s ^ 4 * P.ctr.m :=
        Nat.mul_le_mul_right _ (P.cells.trans (Nat.le_self_pow (by decide) _))
      _ ≤ _ := by rw [mul_comm]; exact P.deg_gap
  have h : card P.L.Cell * P.ctr.m * card P.L.Axis * P.S.s ≤ P.S.deg :=
    calc
      _ ≤ P.S.s * P.ctr.m * P.S.s * P.S.s := by gcongr; exact P.cells; exact P.axes
      _ = P.ctr.m * P.S.s ^ 3 := by ring
      _ ≤ _ := le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right P.S.s_pos (by decide)))
        P.deg_gap
  refine (P.L.book.waste_le P.S.deg_pos hc).trans (le_trans ?_ P.large_tol)
  rw [← one_div, div_le_div_iff₀ (by exact_mod_cast P.S.deg_pos) P.s_pos, one_mul]
  exact_mod_cast h

def fee := P.L.book.waste + card P.L.Cell * P.μ

lemma fee_nonneg : 0 ≤ P.fee :=
  add_nonneg P.L.book.waste_nonneg (mul_nonneg (by positivity) P.cell_rank_pos.le)

lemma fee_le : P.fee ≤ P.η + P.η := add_le_add P.waste P.cell_rank

lemma sum_limit {a b : ℝ} (ha : a ≤ P.η) (hb : b ≤ P.η) :
    a + b ≤ P.limit :=
  le_trans (add_le_add ha hb) (le_trans (by linarith [P.η_pos] : _ ≤ 3 * P.η) P.tol)

lemma fee_limit : P.fee ≤ P.limit := P.fee_le.trans (P.sum_limit le_rfl le_rfl)

end Kit
end Relay
end OAI.NumberTheory.Transcendence.Exponential.Transport
