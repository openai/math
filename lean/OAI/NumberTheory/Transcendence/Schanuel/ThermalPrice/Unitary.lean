module

import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.Norm

/-!
## Thermal hands

Multiplying a priced matrix on either side; invariance under split
isometries at a site. Explicit price on two sites via the LogSVD readings.
-/

public section
namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Spectrum
open scoped Matrix Kronecker Classical

variable {X Y Z W : Type} [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype W]
  {LX : Layout Plane X} {LY : Layout Plane Y} {LZ : Layout Plane Z}
  {LW : Layout Plane W}
  {a b t : ℝ}

lemma tp_kron {M : Matrix X Y ℂ} {N : Matrix Z W ℂ}
    (h : TP (LX.prod LY) (vec M) a) (k : TP (LZ.prod LW) (vec N) b) :
    TP ((LX.prod LZ).prod (LY.prod LW)) (vec (M ⊗ₖ N)) (a+b) :=
  (h.tmul k).pull (f := Equiv.prodProdProdComm ..)
    (by rintro _ _ _ ⟨⟨r,s⟩,⟨t,u⟩⟩; exact ⟨⟨r,t⟩,⟨s,u⟩⟩)

lemma tp_transpose {M : Matrix X Y ℂ} (h : TP (LX.prod LY) (vec M) a) :
    TP (LY.prod LX) (vec Mᵀ) a :=
  h.pull (f := Prod.swap) (by rintro _ _ _ ⟨r,s⟩; exact ⟨s,r⟩)

lemma tp_one (LX : Layout Plane X) [DecidableEq X] :
    TP (LX.prod LX) (vec (1 : Matrix X X ℂ)) 0 := by
  have e : (1 : Matrix X X ℂ) = policy ℂ id := by
    ext; simp [policy, Matrix.one_apply]
  rw [e]
  exact (policy_pure (by intro _ _ _ h; exact h)).tp

lemma tp_site (p : Plane) (M : Matrix X Y ℂ) :
    TP ((Layout.atom p X).prod (.atom p Y)) (vec M) 0 := by
  apply Layout.At.tp (s := p)
  intro _ _ h
  exact congrArg (vec M) (Prod.ext (h.1 rfl) (h.2 rfl))

namespace Thermal

variable (P : Thermal t) [Nonempty X] [Nonempty Y] [Nonempty Z]

theorem kernel_left {M : Matrix X Y ℂ} (h : TP (LX.prod LY) (vec M) a) (hop : Op M b)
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

theorem kernel_right {M : Matrix Y X ℂ} (h : TP (LY.prod LX) (vec M) a) (hop : Op M b)
    (LZ : Layout Plane Z) (A : Matrix Z Y ℂ) :
    P.ρ (LZ.prod LX) (vec (A * M)) ≤ 2 ^ a * b ^ t * P.ρ (LZ.prod LY) (vec A) := by
  rw [← transpose, Matrix.transpose_mul, ← P.transpose LZ LY]
  exact P.kernel_left (tp_transpose h) hop.transpose LZ Aᵀ

theorem iso_right [DecidableEq Y] {M : Matrix Y X ℂ} (h : M * Mᴴ = 1)
    (p : Plane) (LZ : Layout Plane Z) (A : Matrix Z Y ℂ) :
    P.ρ (LZ.prod (.atom p X)) (vec (A * M)) = P.ρ (LZ.prod (.atom p Y)) (vec A) := by
  have hop : Op M 1 := (op_iff _ _).mpr (Spectrum.norm_le_one h)
  apply le_antisymm
  · simpa using P.kernel_right (tp_site p _) hop LZ A
  · simpa [Matrix.mul_assoc, h] using
      P.kernel_right (tp_site p _) hop.conjTranspose LZ (A * M)

theorem iso_left [DecidableEq Y] {M : Matrix X Y ℂ} (h : Mᴴ * M = 1)
    (p : Plane) (LZ : Layout Plane Z) (A : Matrix Y Z ℂ) :
    P.ρ ((Layout.atom p X).prod LZ) (vec (M * A)) = P.ρ ((Layout.atom p Y).prod LZ) (vec A) := by
  rw [← transpose, ← P.transpose (Layout.atom p Y) LZ, Matrix.transpose_mul]
  apply iso_right
  change Mᵀ * Mᴴᵀ = 1
  rw [← Matrix.transpose_mul, h, Matrix.transpose_one]

theorem diag_pair [DecidableEq X] (p q : Plane) (x : X → ℂ) :
    P.ρ ((Layout.atom p X).prod (.atom q X)) (vec (Matrix.diagonal x)) ^
      (dist p q + t / 2)⁻¹ =
      ∑ i, (‖x i‖ ^ t) ^ (dist p q + t / 2)⁻¹ := by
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
  simpa only [δ, single] using P.direct hb (by simp) hL

theorem stave_pair [DecidableEq X] (p q : Plane) {M : Matrix X Y ℂ} (s : LogSVD M) :
    P.ρ ((Layout.atom p X).prod (.atom q Y)) (vec M) ^ (dist p q + t / 2)⁻¹ =
      ∑ i, Real.exp ((t * s.pitch i) / (dist p q + t / 2)) := by
  conv_lhs => rw [s.eq_mul]
  rw [P.iso_right s.right_mul, P.iso_left s.mul_left, keys, diag_pair]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ← Real.exp_mul, ← Real.exp_mul, mul_comm _ t]
  simp only [div_eq_mul_inv]

theorem log_kernel_left {M : Matrix X Y ℂ} (h : TP (LX.prod LY) (vec M) a)
    (hop : Op M (Real.exp b)) (LZ : Layout Plane Z) {A : Matrix Y Z ℂ}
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
    (hop : Op M (Real.exp b)) (LZ : Layout Plane Z) {A : Matrix Z Y ℂ}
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
  have hop : Op (1 : Matrix X X ℂ) (Real.exp 0) := Real.exp_zero.symm ▸ Op.one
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

end Thermal

theorem tp_move (p q : Plane) (X : Type) [Fintype X] [DecidableEq X] :
    TP ((Layout.atom p X).prod (.atom q X)) (vec (1 : Matrix X X ℂ)) (dist p q * bits X) := by
  have e : vec (1 : Matrix X X ℂ) = wire X ℂ := by
    ext ⟨i,j⟩
    simp [vec, Matrix.one_apply, wire]
  rw [e]
  exact tp_wire p q X

theorem Thermal.log_hub [Nonempty X] [Nonempty Z]
    (P : Thermal t) (p q : Plane) (LZ : Layout Plane Z) {A : Matrix X Z ℂ} (hne : vec A ≠ 0) :
    |P.log ((Layout.atom p X).prod LZ) (vec A) -
      P.log ((Layout.atom q X).prod LZ) (vec A)| ≤ dist p q * Real.log (Fintype.card X) := by
  have h := P.log_shift_left (tp_move p q X) LZ hne
  rw [bits_eq, Real.logb, mul_assoc, div_mul_cancel₀] at h
  · exact h
  · exact (Real.log_pos (by norm_num)).ne'

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
