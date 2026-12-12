module

import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.TensorPowers
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ValuedDiagonalization
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Unitary

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue

/-!
# Thermal price under matrix operations

We bound the cost of multiplying a priced matrix on either side, prove
invariance under split isometries at a site, and evaluate the cost at two
sites in terms of the logarithmic singular values.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Unitary`.
-/

public section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open Tensor OAI.NumberTheory.Transcendence.Schanuel.Spectrum
open scoped Matrix Kronecker Classical

variable {X Y Z W : Type} [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype W]
  {LX : Layout Plane X} {LY : Layout Plane Y} {LZ : Layout Plane Z}
  {LW : Layout Plane W}
  {a b t : ℝ}

namespace NonarchimedeanPrice

variable [UltrametricAbsoluteValue ℂ]
variable (P : NonarchimedeanPrice ℂ t) [Nonempty X] [Nonempty Y] [Nonempty Z]

theorem kernel_left {M : Matrix X Y ℂ} (h : TP (LX.prod LY) (vec M) a) (hop : EntrywiseNormBound M b)
    (LZ : Layout Plane Z) (A : Matrix Y Z ℂ) :
    P.ρ (LX.prod LZ) (vec (M * A)) ≤ 2 ^ a * b ^ t * P.ρ (LY.prod LZ) (vec A) := by
  have k := P.kernel (tp_kron h (tp_one LZ)) hop.kronecker_one (vec A)
  rw [add_zero] at k
  have e : vec (M * A) = (M ⊗ₖ (1 : Matrix Z Z ℂ)) *ᵥ vec A := by
    ext ⟨i,j⟩
    rw [kronecker_one_mulVec]; rfl
  rwa [e]

theorem transpose (LX : Layout Plane X) (LY : Layout Plane Y) (A : Matrix X Y ℂ) :
    P.ρ (LY.prod LX) (vec Aᵀ) = P.ρ (LX.prod LY) (vec A) :=
  P.equiv (e := Equiv.prodComm ..)
    (by rintro _ _ _ ⟨r,s⟩; exact ⟨s,r⟩) (vec A)

theorem kernel_right {M : Matrix Y X ℂ} (h : TP (LY.prod LX) (vec M) a) (hop : EntrywiseNormBound M b)
    (LZ : Layout Plane Z) (A : Matrix Z Y ℂ) :
    P.ρ (LZ.prod LX) (vec (A * M)) ≤ 2 ^ a * b ^ t * P.ρ (LZ.prod LY) (vec A) := by
  rw [← transpose, Matrix.transpose_mul, ← P.transpose LZ LY]
  exact P.kernel_left (tp_transpose h) hop.transpose LZ Aᵀ

theorem diag_pair [DecidableEq X] {p q : Plane} (hpq : 0 < dist p q) (x : X → ℂ) :
    P.ρ ((Layout.atom p X).prod (.atom q X)) (vec (Matrix.diagonal x)) ^
      (dist p q)⁻¹ =
      ∑ i, (ν (x i) ^ t) ^ (dist p q)⁻¹ := by
  let L := (Layout.atom p X).prod (.atom q X)
  let δ (i : X) : X × X → ℂ := Pi.single (i,i) (x i)
  have hd : vec (Matrix.diagonal x) = ∑ i, δ i := by
    ext ⟨j,k⟩
    simp [vec, Matrix.diagonal_apply, δ, Pi.single_apply, ite_and, eq_comm]
  have hn {i z} (h : δ i z ≠ 0) : z = (i,i) := by
    by_contra he
    simp [δ, he] at h
  have hb : Flat.Profile.Block {p,q} L δ := by
    intro r hr i j z z' h hz hz'
    obtain rfl := hn hz
    obtain rfl := hn hz'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h.1 rfl
    · exact h.2 rfl
  have hL : L.supp ⊆ (↑({p,q} : Finset Plane) : Set Plane) := by
    push_cast
    intro r hr
    rcases Layout.supp_prod _ _ hr with h | h
    · exact .inl (Layout.supp_atom _ _ h)
    · exact .inr (Layout.supp_atom _ _ h)
  rw [hd, ← Flat.Cap.width_pair]
  simpa only [δ, single] using P.direct hb (by simp) hL (by rwa [Flat.Cap.width_pair])

theorem log_kernel_left {M : Matrix X Y ℂ} (h : TP (LX.prod LY) (vec M) a)
    (hop : EntrywiseNormBound M (Real.exp b)) (LZ : Layout Plane Z) {A : Matrix Y Z ℂ}
    (hne : vec (M * A) ≠ 0) :
    P.log (LX.prod LZ) (vec (M * A)) ≤
      P.log (LY.prod LZ) (vec A) + (a * Real.log 2 + t * b) := by
  have hp := P.pos (LX.prod LZ) hne
  have hk := P.kernel_left h hop LZ A
  have hn := (hp.trans_le hk).ne'
  apply (Real.log_le_log hp hk).trans
  rw [Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_exp, add_comm (_ + _)]
  exact le_rfl

theorem log_kernel_right {M : Matrix Y X ℂ} (h : TP (LY.prod LX) (vec M) a)
    (hop : EntrywiseNormBound M (Real.exp b)) (LZ : Layout Plane Z) {A : Matrix Z Y ℂ}
    (hne : vec (A * M) ≠ 0) :
    P.log (LZ.prod LX) (vec (A * M)) ≤
      P.log (LZ.prod LY) (vec A) + (a * Real.log 2 + t * b) := by
  unfold log
  rw [← transpose, ← P.transpose LZ LY, Matrix.transpose_mul]
  apply P.log_kernel_left (tp_transpose h) hop.transpose LZ
  rw [← Matrix.transpose_mul]
  intro he
  exact hne (funext fun z => congrFun he z.swap)

theorem log_shift_left [DecidableEq X] {L K : Layout Plane X}
    (h : TP (L.prod K) (vec (1 : Matrix X X ℂ)) a)
    (LZ : Layout Plane Z) {A : Matrix X Z ℂ} (hne : vec A ≠ 0) :
    |P.log (L.prod LZ) (vec A) - P.log (K.prod LZ) (vec A)| ≤ a * Real.log 2 := by
  have hop : EntrywiseNormBound (1 : Matrix X X ℂ) (Real.exp 0) := Real.exp_zero.symm ▸ EntrywiseNormBound.one
  have hn : vec ((1 : Matrix X X ℂ) * A) ≠ 0 := by rwa [Matrix.one_mul]
  have hk := tp_transpose h
  rw [Matrix.transpose_one] at hk
  have h₁ := P.log_kernel_left h hop LZ hn
  have h₂ := P.log_kernel_left hk hop LZ hn
  rw [Matrix.one_mul] at h₁ h₂
  rw [abs_le]; constructor <;> linarith

theorem log_shift_right [DecidableEq X] {L K : Layout Plane X}
    (h : TP (L.prod K) (vec (1 : Matrix X X ℂ)) a)
    (LZ : Layout Plane Z) {A : Matrix Z X ℂ} (hne : vec A ≠ 0) :
    |P.log (LZ.prod L) (vec A) - P.log (LZ.prod K) (vec A)| ≤ a * Real.log 2 := by
  unfold log
  rw [← transpose, ← P.transpose LZ K]
  exact P.log_shift_left h LZ (fun he => hne (funext fun z => congrFun he z.swap))

end NonarchimedeanPrice

theorem NonarchimedeanPrice.log_hub [UltrametricAbsoluteValue ℂ] [Nonempty X] [Nonempty Z]
    (P : NonarchimedeanPrice ℂ t) (p q : Plane) (LZ : Layout Plane Z) {A : Matrix X Z ℂ} (hne : vec A ≠ 0) :
    |P.log ((Layout.atom p X).prod LZ) (vec A) -
      P.log ((Layout.atom q X).prod LZ) (vec A)| ≤ dist p q * Real.log (Fintype.card X) := by
  have h := P.log_shift_left (tp_move p q X) LZ hne
  rw [bits_eq, Real.logb, mul_assoc, div_mul_cancel₀] at h
  · exact h
  · exact (Real.log_pos (by norm_num)).ne'

namespace NonarchimedeanPrice

variable [HasFullValueGroup]
variable (P : NonarchimedeanPrice ℂ t) [Nonempty X] [Nonempty Y] [Nonempty Z]

theorem iso_right {M : Matrix Y X ℂ} (h : ValuedOrthonormalRows M)
    (p : Plane) (LZ : Layout Plane Z) (A : Matrix Z Y ℂ) :
    P.ρ (LZ.prod (.atom p X)) (vec (A * M)) = P.ρ (LZ.prod (.atom p Y)) (vec A) := by
  obtain ⟨N,op,e⟩ := h.retract
  apply le_antisymm
  · simpa using P.kernel_right (tp_site p _) h.op LZ A
  · simpa [Matrix.mul_assoc, e] using
      P.kernel_right (tp_site p _) op LZ (A * M)

theorem iso_left {M : Matrix X Y ℂ} (h : ValuedOrthonormalRows Mᵀ)
    (p : Plane) (LZ : Layout Plane Z) (A : Matrix Y Z ℂ) :
    P.ρ ((Layout.atom p X).prod LZ) (vec (M * A)) = P.ρ ((Layout.atom p Y).prod LZ) (vec A) := by
  rw [← transpose, ← P.transpose (Layout.atom p Y) LZ, Matrix.transpose_mul]
  exact P.iso_right h p LZ Aᵀ

theorem stave_pair [DecidableEq X] {p q : Plane} (hpq : 0 < dist p q) {M : Matrix X Y ℂ} (s : ValuedSVD M) :
    P.ρ ((Layout.atom p X).prod (.atom q Y)) (vec M) ^ (dist p q)⁻¹ =
      ∑ i, Real.exp ((t * s.pitch i) / (dist p q)) := by
  conv_lhs => rw [s.eq_mul]
  rw [P.iso_right s.right_mul, P.iso_left s.left_mul.transpose, keysₚ, diag_pair _ hpq]
  apply Finset.sum_congr rfl
  intro i _
  rw [HasFullValueGroup.ν_exp,
    ← Real.exp_mul, ← Real.exp_mul, mul_comm _ t]
  simp only [div_eq_mul_inv]

end NonarchimedeanPrice

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
