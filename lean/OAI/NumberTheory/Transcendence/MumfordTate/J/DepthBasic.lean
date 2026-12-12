module

import Mathlib.Topology.Algebra.Group.Units

public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import OAI.NumberTheory.Transcendence.Shared.MatrixUltra
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.GroupTheory.Index

/-!
# Congruence subgroups and tangents

Basic tools for the depth theory in Paper 1 §J. Subgroups of GL over ℤ_p
need not be closed. We study a Lie-like invariant, defined purely as the
dimension of the space spanned by sequences of limiting slopes. Its
computation on congruence layers will allow detecting depth effectively
without appealing to analytic group theory.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open scoped Matrix.Norms.Elementwise MatrixUltra
open Matrix Topology Filter

variable (p : Nat.Primes) {n : Type} [Fintype n] [DecidableEq n]

def redPow (a : ℕ) : GL n ℤ_[p] →* GL n (ZMod (p.val ^ a)) :=
  GeneralLinearGroup.map (PadicInt.toZModPow a)

variable (n) in
def depth (a : ℕ) : Subgroup (GL n ℤ_[p]) :=
  (redPow p a).ker

def layerIndex (H : Subgroup (GL n ℤ_[p])) (a : ℕ) : ℕ :=
  (H ⊓ depth p n (a+1)).relIndex (H ⊓ depth p n a)

namespace Depth

def mat : GL n ℤ_[p] →* Matrix n n ℚ_[p] :=
  (Units.coeHom _).comp (GeneralLinearGroup.map PadicInt.Coe.ringHom)

def slope (a : ℕ) (x : GL n ℤ_[p]) : Matrix n n ℚ_[p] :=
  (p.val : ℚ_[p])⁻¹ ^ a • (mat p x - 1)

def limiting (H : Subgroup (GL n ℤ_[p])) : Set (Matrix n n ℚ_[p]) :=
  {X | ∃ x : ℕ → GL n ℤ_[p], (∀ a, x a ∈ H) ∧
    Tendsto (fun a ↦ slope p a (x a)) atTop (𝓝 X)}

def space (H : Subgroup (GL n ℤ_[p])) : Submodule ℚ_[p] (Matrix n n ℚ_[p]) :=
  Submodule.span _ (limiting p H)

end Depth

open Depth

def slopeDim (H : Subgroup (GL n ℤ_[p])) : ℕ :=
  Module.finrank ℚ_[p] (space p H)

theorem space_mono {H K : Subgroup (GL n ℤ_[p])} (h : H ≤ K) :
    space p H ≤ space p K := by
  refine Submodule.span_mono ?_
  rintro X ⟨x,hx,ht⟩
  exact ⟨x, fun a ↦ h (hx a), ht⟩

theorem slopeDim_mono {H K : Subgroup (GL n ℤ_[p])} (h : H ≤ K) :
    slopeDim p H ≤ slopeDim p K :=
  Submodule.finrank_mono (space_mono p h)

/-! ## Depth API -/

theorem mem_depth (a : ℕ) (x : GL n ℤ_[p]) :
    x ∈ depth p n a ↔ redPow p a x = 1 := Iff.rfl

instance depth_normal (a : ℕ) : (depth p n a).Normal :=
  MonoidHom.normal_ker _

instance depth_finiteIndex (a : ℕ) : (depth p n a).FiniteIndex := by
  unfold depth
  infer_instance

namespace Depth

abbrev uniformizer : ℚ_[p] := (p.val : ℚ_[p])
def r : ℝ := ‖uniformizer p‖

theorem dne : uniformizer p ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero

theorem r_pos : 0 < r p := norm_pos_iff.mpr (dne p)

theorem r_lt : r p < 1 := by
  rw [r, uniformizer, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)

theorem pow_le (a : ℕ) : r p ^ a ≤ 1 :=
  pow_le_one₀ (r_pos p).le (r_lt p).le

theorem pow_mono {a b : ℕ} (h : a ≤ b) : r p ^ b ≤ r p ^ a :=
  pow_le_pow_of_le_one (r_pos p).le (r_lt p).le h

theorem decay : Tendsto (fun a : ℕ ↦ r p ^ a) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (r_pos p).le (r_lt p)

theorem small (a : ℕ) (x y : ℤ_[p]) :
    ‖(x : ℚ_[p]) - (y : ℚ_[p])‖ ≤ r p ^ a ↔
    PadicInt.toZModPow a x = PadicInt.toZModPow a y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg, zpow_natCast,
    r, uniformizer, Padic.norm_p, inv_pow, ← PadicInt.coe_sub]
  rfl

theorem mat_apply (x : GL n ℤ_[p]) (i j : n) :
    mat p x i j = (x.val i j : ℚ_[p]) := rfl

theorem norm_mat_le (x : GL n ℤ_[p]) : ‖mat p x‖ ≤ 1 :=
  (Matrix.norm_le_iff zero_le_one).mpr fun _ _ => PadicInt.norm_le_one _

theorem mat_continuous : Continuous (mat p (n := n)) := by
  refine continuous_matrix ?_
  intro i j
  have h : Continuous (fun x : GL n ℤ_[p] => x.val i j) :=
    Units.continuous_val.matrix_elem i j
  exact continuous_subtype_val.comp h

theorem mat_injective : Function.Injective (mat p (n := n)) := by
  intro x y he
  exact Units.ext (Matrix.ext fun i j => PadicInt.ext (Matrix.ext_iff.mpr he i j))

theorem mat_isEmbedding : Topology.IsEmbedding (mat p (n := n)) := by
  have : CompactSpace (Matrix n n ℤ_[p]) := inferInstanceAs (CompactSpace (n → n → ℤ_[p]))
  exact ((mat_continuous p).isClosedEmbedding (mat_injective p)).isEmbedding

theorem redPow_eq_iff (x y : GL n ℤ_[p]) (a : ℕ) :
    redPow p a x = redPow p a y ↔ ‖mat p x - mat p y‖ ≤ r p ^ a := by
  rw [Units.ext_iff, ← Matrix.ext_iff, Matrix.norm_le_iff (pow_nonneg (r_pos p).le _)]
  simp only [Matrix.sub_apply, mat_apply, small]
  rfl

end Depth

theorem depth_iff (x : GL n ℤ_[p]) (a : ℕ) :
    x ∈ depth p n a ↔ ‖mat p x - 1‖ ≤ r p ^ a := by
  rw [mem_depth, ← map_one (redPow p a (n := n)), redPow_eq_iff, map_one]

variable (n)

theorem depth_anti : Antitone (depth p n) := fun _ _ hab _ hx =>
  (depth_iff ..).mpr (((depth_iff ..).mp hx).trans (pow_mono p hab))

theorem depth_isOpen (a : ℕ) :
    IsOpen (depth p n a : Set (GL n ℤ_[p])) := by
  have e : (depth p n a : Set (GL n ℤ_[p])) =
      mat p ⁻¹' Metric.closedBall 1 (r p ^ a) := by
    ext x
    change x ∈ depth p n a ↔ mat p x ∈ Metric.closedBall _ _
    rw [depth_iff, Metric.mem_closedBall, dist_eq_norm]
  rw [e]
  exact (IsUltrametricDist.isOpen_closedBall _ (pow_pos (r_pos p) _).ne').preimage
    (mat_continuous p)

theorem depth_basis : (𝓝 (1 : GL n ℤ_[p])).HasBasis (fun _ ↦ True)
    (fun a ↦ (depth p n a : Set (GL n ℤ_[p]))) := by
  rw [(mat_isEmbedding p).nhds_eq_comap, map_one]
  apply (Metric.nhds_basis_closedBall.comap _).to_hasBasis
  · intro ε hε
    obtain ⟨a, ha⟩ := ((decay p).eventually (ge_mem_nhds hε)).exists
    refine ⟨a, trivial, fun x hx ↦ ?_⟩
    change mat p x ∈ Metric.closedBall _ _
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact ((depth_iff ..).mp hx).trans ha
  · rintro a -
    refine ⟨_, pow_pos (r_pos p) a, fun x hx ↦ ?_⟩
    apply (depth_iff ..).mpr
    rwa [← dist_eq_norm]

variable {n}

theorem layerIndex_eq (H : Subgroup (GL n ℤ_[p])) (a : ℕ) :
    layerIndex p H a = Nat.card ((H ⊓ depth p n a).map (redPow p (a+1))) := by
  rw [← Subgroup.relIndex_ker]
  unfold layerIndex Subgroup.relIndex
  congr 1
  ext x
  exact and_iff_right x.prop.1

theorem layerIndex_mono {H K : Subgroup (GL n ℤ_[p])} (h : H ≤ K) (a : ℕ) :
    layerIndex p H a ≤ layerIndex p K a := by
  rw [layerIndex_eq, layerIndex_eq]
  exact Subgroup.card_le_of_le (Subgroup.map_mono (inf_le_inf_right _ h))

namespace Depth

theorem recover (a : ℕ) (x : GL n ℤ_[p]) :
    (uniformizer p) ^ a • slope p a x = mat p x - 1 := by
  rw [slope, inv_pow, smul_smul, mul_inv_cancel₀ (pow_ne_zero a (dne p)), one_smul]

theorem norm_recover (a : ℕ) (x : GL n ℤ_[p]) :
    r p ^ a * ‖slope p a x‖ = ‖mat p x - 1‖ := by
  rw [← recover p a x, norm_smul, norm_pow]
  rfl

theorem depth_iff_slope (x : GL n ℤ_[p]) (a : ℕ) :
    x ∈ depth p n a ↔ ‖slope p a x‖ ≤ 1 := by
  rw [depth_iff, ← norm_recover p a x, mul_le_iff_le_one_right (pow_pos (r_pos p) _)]

theorem slope_one (a : ℕ) : slope p a (1 : GL n ℤ_[p]) = 0 := by
  simp [slope]

theorem slope_mul (a : ℕ) (x y : GL n ℤ_[p]) :
    slope p a (x*y) = slope p a x * mat p y + slope p a y := by
  unfold slope
  rw [smul_mul_assoc, ← smul_add, map_mul, sub_mul, one_mul]
  rw [← add_sub_assoc, sub_add_cancel]

theorem slope_conj (a : ℕ) (x y : GL n ℤ_[p]) :
    slope p a (x * y * x⁻¹) = mat p x * slope p a y * mat p x⁻¹ := by
  unfold slope
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, mul_one, sub_mul,
    ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]

theorem slope_inv (a : ℕ) (x : GL n ℤ_[p]) :
    slope p a x⁻¹ = -(slope p a x * mat p x⁻¹) := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← slope_mul, mul_inv_cancel, slope_one]

theorem slope_add_left (a b : ℕ) (x : GL n ℤ_[p]) :
    slope p (a+b) x = (uniformizer p)⁻¹ ^ b • slope p a x := by
  rw [slope, slope, Nat.add_comm, pow_add, mul_smul]

theorem slope_pow_slope (a m : ℕ) (x : GL n ℤ_[p]) :
    slope p a (x^m) =
      (∑ i ∈ Finset.range m, slope p a x * mat p (x ^ i)) := by
  induction m with
  | zero => simp [slope_one]
  | succ m ih =>
    rw [pow_succ', slope_mul, ih, Finset.sum_range_succ, add_comm]

end Depth

/-! ## Slopes and their linear structure -/

namespace Depth

theorem norm_slope_pow_le (a m : ℕ) (x : GL n ℤ_[p]) :
    ‖slope p a (x^m)‖ ≤ ‖slope p a x‖ := by
  rw [slope_pow_slope]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ =>
    (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_mat_le ..))

theorem slope_pow_close (a m : ℕ) (x : GL n ℤ_[p]) :
    ‖slope p a (x^m) - (m : ℚ_[p]) • slope p a x‖ ≤
      ‖slope p a x‖ * (r p ^ a * ‖slope p a x‖) := by
  rw [slope_pow_slope, Nat.cast_smul_eq_nsmul, ← Finset.card_range m,
    ← Finset.sum_const, Finset.card_range, ← Finset.sum_sub_distrib]
  have h := r_pos p
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro i _
  rw [← mul_sub_one]
  refine (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← norm_recover p a]
  exact mul_le_mul_of_nonneg_left (norm_slope_pow_le ..) (pow_nonneg h.le _)

variable {X Y : Matrix n n ℚ_[p]} {x : ℕ → GL n ℤ_[p]}

theorem tendsto_mat (h : Tendsto (fun a => slope p a (x a)) atTop (𝓝 X)) :
    Tendsto (fun a => mat p (x a)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr_dist
  simp_rw [dist_comm (1 : Matrix n n ℚ_[p]), dist_eq_norm]
  have h' := (decay p).mul h.norm
  simpa only [norm_recover, zero_mul] using h'

theorem tendsto_one (h : Tendsto (fun a => slope p a (x a)) atTop (𝓝 X)) :
    Tendsto x atTop (𝓝 1) := by
  rw [(mat_isEmbedding p).nhds_eq_comap, map_one, tendsto_comap_iff]
  exact tendsto_mat p h

theorem tendsto_pow {m : ℕ → ℕ} {z : ℚ_[p]}
    (hm : Tendsto (fun a => (m a : ℚ_[p])) atTop (𝓝 z))
    (h : Tendsto (fun a => slope p a (x a)) atTop (𝓝 X)) :
    Tendsto (fun a => slope p a (x a ^ m a)) atTop (𝓝 (z • X)) := by
  apply (hm.smul h).congr_dist
  have h' := h.norm.mul ((decay p).mul h.norm)
  rw [zero_mul, mul_zero] at h'
  refine squeeze_zero (fun _ => dist_nonneg) (fun a => ?_) h'
  rw [dist_comm, dist_eq_norm]
  exact slope_pow_close ..

variable {H : Subgroup (GL n ℤ_[p])}

theorem limiting_shift (b : ℕ)
    (h : Tendsto (fun a => slope p (a+b) (x a)) atTop (𝓝 X)) (hm : ∀ a, x a ∈ H) :
    X ∈ limiting p H := by
  refine ⟨fun a ↦ x (a-b), fun a ↦ hm _, ?_⟩
  apply (tendsto_add_atTop_iff_nat b).mp
  simpa only [Nat.add_sub_cancel] using h

theorem limiting_smul (c : ℚ_[p]) (h : X ∈ limiting p H) :
    c • X ∈ limiting p H := by
  rcases h with ⟨x,hx,ht⟩
  have e := (decay p).mul_const ‖c‖
  rw [zero_mul] at e
  obtain ⟨b,hb⟩ := (e.eventually (ge_mem_nhds zero_lt_one)).exists
  let z : ℤ_[p] := ⟨uniformizer p ^ b * c, by rw [norm_mul, norm_pow]; exact hb⟩
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff_seq_limit.mp (PadicInt.denseRange_natCast z)
  choose m hm using hw
  have tw : Tendsto (fun a => (m a : ℚ_[p])) atTop (𝓝 (uniformizer p ^ b * c)) := by
    have hmw : (fun a => (m a : ℤ_[p])) = w := funext hm
    rw [← hmw] at hw'
    refine ((continuous_subtype_val.tendsto z).comp hw').congr (fun _ => ?_)
    exact PadicInt.coe_natCast _
  apply limiting_shift p b _ (fun a => H.pow_mem (hx a) (m a))
  simp_rw [slope_add_left]
  convert (tendsto_pow p tw ht).const_smul ((uniformizer p)⁻¹ ^ b) using 2
  rw [smul_smul, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (dne p))]

theorem mem_space : X ∈ space p H ↔ X ∈ limiting p H := by
  refine ⟨?_, fun h => Submodule.subset_span h⟩
  intro h
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨fun _ ↦ 1, fun _ ↦ H.one_mem, by simp [slope_one]⟩
  | add X Y _ _ h g =>
    rcases h with ⟨x,hx,tx⟩
    rcases g with ⟨y,hy,ty⟩
    refine ⟨_, fun a => H.mul_mem (hx a) (hy a), ?_⟩
    simp only [slope_mul]
    simpa only [mul_one] using (tx.mul (tendsto_mat p ty)).add ty
  | smul c X hX g => exact limiting_smul p c g

theorem mem_space_of_tendsto
    (h : Tendsto (fun a => slope p a (x a)) atTop (𝓝 X)) (hx : ∀ᶠ a in atTop, x a ∈ H) :
    X ∈ space p H := by
  classical
  apply (mem_space p).mpr
  refine ⟨fun a => if x a ∈ H then x a else 1, fun a => ?_, h.congr' ?_⟩
  · beta_reduce; split; exact ‹_›; exact H.one_mem
  · filter_upwards [hx] with a ha using by rw [ite_eq_left ha]

theorem space_conj (h : X ∈ space p H) (g : GL n ℤ_[p]) (hg : ∀ y ∈ H, g*y*g⁻¹ ∈ H) :
    mat p g * X * mat p g⁻¹ ∈ space p H := by
  rcases (mem_space p).mp h with ⟨x,hx,tx⟩
  refine (mem_space p).mpr ⟨_, fun a => hg _ (hx a), ?_⟩
  simp only [slope_conj]
  exact (tendsto_const_nhds.mul tx).mul tendsto_const_nhds

variable {K : Subgroup (GL n ℤ_[p])}

theorem space_le_of_pow_mem {m : ℕ} (hm : m ≠ 0)
    (h : ∀ᶠ x in 𝓝 (1 : GL n ℤ_[p]), x ∈ K → x^m ∈ H) :
    space p K ≤ space p H := by
  intro X hX
  rcases (mem_space p).mp hX with ⟨x,hx,tx⟩
  have ht : Tendsto (fun a => slope p a (x a ^ m)) atTop (𝓝 ((m : ℚ_[p]) • X)) :=
    tendsto_pow p tendsto_const_nhds tx
  rw [← Submodule.smul_mem_iff _ (show (m : ℚ_[p]) ≠ 0 from Nat.cast_ne_zero.mpr hm)]
  apply mem_space_of_tendsto p ht
  filter_upwards [(tendsto_one p tx).eventually h] with a ha using ha (hx a)

theorem space_le_of_relIndex (h : H.relIndex K ≠ 0) :
    space p K ≤ space p H := by
  apply space_le_of_pow_mem p (Nat.factorial_ne_zero (H.relIndex K))
  refine Eventually.of_forall fun x hx => ?_
  obtain ⟨a, ha, ha', ha'', _⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero h hx
  obtain ⟨b,hb⟩ := Nat.dvd_factorial ha ha'
  rw [hb, pow_mul]
  exact H.pow_mem ha'' _

end Depth

variable {H K : Subgroup (GL n ℤ_[p])}

theorem slopeDim_le_of_relIndex (h : H.relIndex K ≠ 0) :
    slopeDim p K ≤ slopeDim p H :=
  Submodule.finrank_mono (space_le_of_relIndex p h)

/-- Useful e.g. for local openness of a morphism with image containing powers near 1. -/
theorem slopeDim_le_of_pow_mem {m : ℕ} (hm : m ≠ 0)
    (h : ∀ᶠ x in 𝓝 (1 : GL n ℤ_[p]), x ∈ K → x^m ∈ H) :
    slopeDim p K ≤ slopeDim p H :=
  Submodule.finrank_mono (space_le_of_pow_mem p hm h)

end OAI.NumberTheory.Transcendence.MumfordTate.J
