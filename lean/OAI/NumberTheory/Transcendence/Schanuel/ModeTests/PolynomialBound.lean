module

public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.TraceMaps
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term
public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Basic
import OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight.Coefficients

/-! # Bounds for a polynomial matrix (§K5)

On modes, use the nilpotent convolution (`Winding.wind`) of polynomial
coefficients. The dressed test uses the **unit radius** convolution
for arithmetic entries, with the true radius moved to input and output
weights. Column scores only; they can be read on mode index at site 0.
We finance the unimpaired unit-radius convolution via the polynomial
height, both archimedean operator and ultrametric entries, with no
degree penalty here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Presentation Matrix Winding

section Finite

variable {X : Type}

open scoped Matrix.Norms.L2Operator in
lemma cash_wind [Fintype X] [DecidableEq X]
    {g : Matrix X X (Polynomial ℂ)} {μ : Places.Law} {d : ℕ} {b : ℝ}
    (h : MatrixHeight.MeanPolyBound μ d b g) (n : ℕ) : HeightBound μ b (wind 1 n g) := by
  apply HeightBound.iff.mpr
  apply MatrixHeight.MeanMajorant.imp h
  intro v c k
  cases v with
  | fin w =>
    intro i j
    rw [wind_apply]
    split
    · simpa only [Complex.ofReal_one, one_pow, mul_one, map_apply] using
        (k.coeff (i.1.val - j.1.val) i.2 j.2)
    · simp [Real.exp_nonneg]
  | arch σ =>
    let G := g.map (Polynomial.map σ.toAlgHom.toRingHom)
    rw [MatrixHeight.LocalBound, show (wind 1 n g).map σ = wind 1 n G from by
      ext i j
      simp [wind_apply,G,apply_ite σ]]
    apply wind_norm_le _ _ _ (Real.exp_nonneg _)
    intro z
    rw [Complex.ofReal_one,one_mul]
    convert k.arch z (Circle.norm_coe _).le using 2
    ext i j
    simp [G,MatrixHeight.run,Polynomial.eval_map]

/-- Complex diagonal weight for mark k. -/
def mark (r : ℝ) (k : ℕ) : ℂ :=
  Real.exp (-(k * Real.log r))

lemma mark_ne_zero (r : ℝ) (k : ℕ) : mark r k ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

lemma mark_eq {r : ℝ} (hr : 0 < r) (k : ℕ) : mark r k = (r:ℂ)⁻¹ ^ k := by
  simp [mark,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hr, inv_pow]

private lemma mark_cancel {r : ℝ} (hr : 0 < r) {i j : ℕ} (h : j ≤ i) :
    mark r i * (r:ℂ) ^ (i-j) = mark r j := by
  rw [mark_eq hr, mark_eq hr]
  conv_lhs =>
    lhs; rw [← Nat.add_sub_of_le h, pow_add, inv_pow (r:ℂ) (i-j)]
  rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')), mul_one]

variable [DecidableEq X]

def unroll (r : ℝ) (n : ℕ) (X : Type) [DecidableEq X] :
    Matrix (Fin n × X) (Fin n × X) ℂ :=
  diagonal fun i => mark r i.1

lemma surj_mark [Fintype X] (r : ℝ) (k : X → ℕ) :
    Surj (diagonal fun i => mark r (k i)) := by
  intro v
  refine ⟨fun i => (mark r (k i))⁻¹ * v i, ?_⟩
  ext i
  simp [mulVec,dotProduct,diagonal_apply,mark_ne_zero]

variable [Fintype X]

lemma surj_unroll (r : ℝ) (n : ℕ) : Surj (unroll r n X) := surj_mark _ _

lemma surj_wind (r : ℝ) (n : ℕ) (g : Pairing.PolyGate X) :
    Surj (wind r n g.val) :=
  fun x => ⟨wind r n g⁻¹.val *ᵥ x, by
    rw [mulVec_mulVec, ← wind_mul, Units.mul_inv, wind_one, one_mulVec]⟩

/-- Wire all input modes in parallel by adding mode index at site zero. -/
def array (n : ℕ) (L : Layout ℝ X) : Layout ℝ (Fin n × X) :=
  (Layout.atom 0 _).prod L

variable [Nonempty X]

lemma sites_array (n : ℕ) [NeZero n] (L : Layout ℝ X) :
    (Gen.pulse (array n L)).portLayout.sites ⊆ (Gen.pulse L).portLayout.sites := by
  intro y hy
  rw [PortLayout.mem_sites] at hy ⊢
  rcases hy with h|h
  · exact Or.inl h
  rcases Layout.supp_prod (.atom 0 (Fin n)) L h with h|h
  · exact Or.inl (Layout.supp_atom _ _ h)
  · exact Or.inr h

lemma rad_array (n : ℕ) [NeZero n] (L : Layout ℝ X) :
    (Gen.pulse (array n L)).portLayout.rad ≤ (Gen.pulse L).portLayout.rad :=
  (PortLayout.rad_le_iff ..).mpr fun _ h => PortLayout.le_rad _ (sites_array _ _ h)

variable (t s r : ℝ) (n : ℕ) [NeZero n] (L : Layout ℝ X) (g : Pairing.PolyGate X)

@[implicit_reducible]
def dress : RowTest (Fin n × X) where
  g :=
    { portLayout := (Gen.pulse (array n L)).portLayout
      mat := wind 1 n g.val
      surj := surj_wind _ _ _ }
  score i := s / t + -(i.1.val * Real.log r)

lemma dress_score :
    (dress t s r n L g).g.portLayout.net.At 0 (dress t s r n L g).score := by
  intro i j h
  simp only [dress]
  rw [h.1 rfl]

lemma cash_dress {μ : Places.Law} {d : ℕ} {c : ℝ} (h : MatrixHeight.MeanPolyBound μ d c g.val) :
    HeightBound μ c (dress t s r n L g).g.mat :=
  cash_wind h n

variable (σ : Places.Arch) (G : Pairing.PolyGate X)

lemma eval_dress_mat (hr : 0 < r)
    (hg : ∀ i j k, (G.val i j).coeff k = σ ((g.val i j).coeff k)) :
    ((dress t s r n L g).eval σ).mat =
      unroll r n X * (dilation t s _ * wind r n G.val) := by
  ext i j
  rw [RowTest.eval_mat]
  simp only [dress, Real.exp_add, Complex.ofReal_mul, unroll, diagonal_mul, dilation,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
    wind_apply, hg, Complex.ofReal_one, one_pow, mul_one]
  split
  · rw [← mark, ← mark_cancel hr (by assumption)]
    ring
  · simp

lemma eval_dress (hr : 0 < r)
    (hg : ∀ i j k, (G.val i j).coeff k = σ ((g.val i j).coeff k)) :
    (Trace.leaf (dress t s r n L g)).eval σ =
      (Gen.pulse (array n L)).pp.push _ ((surj_unroll r n).mul
        ((Surj.dilation t s _).mul (surj_wind r n G))) := by
  rw [Trace.eval_leaf]
  simp only [Gen.pp, PP.push, Gen.push, Gen.rows, Gen.pulse, eval_dress_mat t s r n L g σ G hr hg]
  congr 2
  ext (_|i) j
  · contradiction
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  change Fin n × X at j
  simp [one_apply]
  let A := unroll r n X * (dilation t s (Fin n × X) * wind r n G.val)
  change A i j = ∑ a, A i a * if a = j then 1 else 0
  simp [mul_ite]

end Finite

section Families

open Calibration

abbrev rackArray (X : Reg ℕ) (n : ℕ → ℕ) [∀ b, NeZero (n b)] : Reg ℕ :=
  .mkOf fun b => Fin (n b) × X b

lemma Decode.dress [Sound] {W : Env ℕ} {d : Bulk ℕ} (X : Reg ℕ)
    (n : ℕ → ℕ) [∀ b, NeZero (n b)]
    (L : ∀ b, Layout ℝ (X b)) (g G : ∀ b, Pairing.PolyGate (X b)) (σ : ℕ → Places.Arch)
    (s r : ℝ) (hr : 0 < r)
    (hg : ∀ b i j k, ((G b).val i j).coeff k = σ b (((g b).val i j).coeff k))
    (p : Rep W d (rackArray X n))
    (hp : ∀ b, p.pp b = (Gen.pulse (array (n b) (L b))).pp) :
    Decode σ (fun b => .leaf (dress (W.t b) s r (n b) (L b) (g b)))
      ((ShiftedLattice.shift (p.lat.push (rackArray X n) _ (fun b => surj_wind r (n b) (G b))) s).push
        (rackArray X n) _ (fun b => surj_unroll r (n b))) := by
  simp only [Lat.shift_eq, Lat.push_push]
  rw [←Rep.push_lat]
  refine ⟨_,rfl, fun b => ?_⟩
  rw [Rep.push_pp, hp]
  exact (eval_dress (W.t b) s r (n b) (L b) (g b) (σ b) (G b) hr (hg b)).symm

abbrev modeRack (X : Rack) (width : ℕ → ℕ → ℕ) [∀ n b, NeZero (width n b)] :
    Rack := fun n => rackArray (X n) (width n)

open Filter

lemma Funded.dress (p : Plan) (X : Rack)
    (width : ℕ → ℕ → ℕ) [∀ n b, NeZero (width n b)] (s : ℝ) (r : ℕ → ℝ)
    (L : ∀ n b, Layout ℝ (X n b)) (g : ∀ n b, Pairing.PolyGate (X n b))
    (hr : p.Budget (fun n b => (Gen.pulse (L n b)).portLayout.rad))
    (hn : p.Bounded (fun n b => (Gen.pulse (L n b)).portLayout.sites.card))
    {c : Dim} (hc : p.Cheap c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, ∃ d, MatrixHeight.MeanPolyBound (p.μ n) d (c n b) (g n b).val) :
    Funded p (modeRack X width).dim (X := fun n => modeRack X width n)
      (fun n b => .leaf (dress (p.t n b) s (r n) (width n b) (L n b) (g n b))) := by
  refine Funded.leaf _ _ (hr.mono ?_) (hn.mono ?_) hc
    (fun n b => dress_score _ _ _ _ _ _) ?_ (fun _ _ => le_rfl)
  · exact .of_forall fun n => .of_forall fun b => rad_array ..
  · exact .of_forall fun n => .of_forall fun b =>
      Nat.cast_le.mpr (Finset.card_le_card (sites_array _ _))
  · exact h.mono fun _ hh => hh.mono fun _ ⟨_,he⟩ => cash_dress _ _ _ _ _ _ he

end Families

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
