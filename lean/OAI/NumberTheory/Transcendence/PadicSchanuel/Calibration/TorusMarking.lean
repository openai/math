module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.CoordinateHeights
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.Branches
public import OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths.Basic

/-!
# Root markings of torus coordinates

Each coordinate has a chosen root. The choices at the two local
specializations yield a root-of-unity shift in the Kummer packet
coordinates.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open PolyAction OAI.NumberTheory.Transcendence.Schanuel.Places

/-- Eyes on an arithmetic shot, including two specialization variables. -/
structure Shot where
  place : Place
  v : Place
  σ : ℂ →+* ℂ
  map_a : v.a = place.a
  map_abv (x) : v.abv (σ x) = place.abv x
  normal : v.a = 1 → v = .arch 1
  u : ℂ
  y : ℂ

def Shot.h (S : Shot) (k a : ℝ) : ℝ :=
  if S.v.a = 0 then k ^ a else 1

lemma Shot.h_pos (S : Shot) {k : ℝ} (hk : 0 < k) (a : ℝ) :
    0 < S.h k a := by
  unfold h
  split <;> positivity

/-- Refined cost cap on good tests. -/
def cap (k a : ℝ) : ℝ := k ^ (a / 10000)

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}

structure Marks (A : Preset B) (i : I) (N : ℕ) where
  ζ : ℂ
  ζ_prim : IsPrimitiveRoot ζ N
  r : ThetaLimit n → ℂ
  r_pow (q) : r q ^ N = A.raw i q

def Base.rise (B : Base P) (i : I) (N : ℕ) (S : Shot) (j : Coord n) : ℂ :=
  (B.X i j).eval₂ S.σ (S.y ^ N) - 1

namespace Marks
variable {A : Preset B} {i : I} {N : ℕ}
variable (M : Marks A i N)

lemma r_ne [NeZero N] (q) : M.r q ≠ 0 := by
  intro h
  apply A.raw_ne i q
  rw [← M.r_pow, h, zero_pow (NeZero.ne _)]

/-- Common specialization uses global roots for x and t.
ArithmeticArcs specialization uses the arc interpolation and y. -/
def root (arc : Bool) (S : Shot) : ThetaLimit n → ℂ
  | .u => S.u
  | .t => if arc then S.y else S.σ (M.r .t)
  | .x j => if arc then Radicals.branchRoot N S.v.abv (B.rise i N S j) else S.σ (M.r (.x j))
  | .j => S.σ (M.r .j)
  | .c => S.σ (M.r .c)
  | .b => S.σ (M.r .b)
  | .v => S.σ (M.r .v)
  | .w => S.σ (M.r .w)

structure Good (arc : Bool) (S : Shot) (s : ℝ) : Prop where
  tame : Radicals.Tame N S.v.abv
  envelope : Envelope A i N S.place (S.v.a * cap (C.k i) C.a) (cap (C.k i) C.a)
  radius_u : S.v.abv S.u = Real.exp (-(C.k i ^ s) / N / S.h (C.k i) C.a)
  radius_y : S.v.abv S.y = Real.exp (Real.log ‖t‖ * C.k i ^ C.a / N / S.h (C.k i) C.a)
  branch (j) : Radicals.Branch N S.v.abv (B.rise i N S j) (M.root true S (.x j))
  ne (q) : M.root arc S q ≠ 0
  decay (U) (hU : ThetaLimit.u ∈ U) (m) (fits : Fits arc (C.k i) C.a m) :
    S.v.abv (monoEval m (TorusPaths.maskOne U (M.root arc S)) ^ N) ≤
      Real.exp (-(C.k i ^ s / 2 / S.h (C.k i) C.a * m .u))

lemma Good.small {M : Marks A i N} {arc S s} (h : M.Good arc S s)
    (U) (hU : ThetaLimit.u ∈ U) (m) (fits : Fits arc (C.k i) C.a m) (pos : 0 < m .u) :
    S.v.abv (monoEval m (TorusPaths.maskOne U (M.root arc S))) < 1 := by
  have hs := h.decay U hU m fits
  rw [map_pow] at hs
  by_contra! h'
  have hk := C.k_pos i
  have hy := S.h_pos hk C.a
  have ht : Real.exp (-(C.k i ^ s / 2 / S.h (C.k i) C.a * m .u)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  exact (hs.trans_lt ht).not_ge (one_le_pow₀ h')

end Marks
end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
