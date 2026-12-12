module

public import OAI.NumberTheory.Transcendence.Curves.Cover.FrameDefs
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Polynomial.CauchyBound

/-! # Sup norm of sections over a disk

The spectral norm is the sup norm over sheet values on the closed disk, omitting
punctures. Basic inequalities here, using regularity (integrality) to ensure boundedness.
Usually the target field is algebraically closed and nontrivially normed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Polynomial
open scoped NNReal

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {Ω : Type*} [NormedField Ω] (ι : k →+* Ω) (c : Ω) (r : ℝ)

def spectralAt (x : A) : ℝ :=
  max 0 (⨆ p : {p : A.Pt ι // ‖A.z p - c‖ ≤ r}, ‖p.1 x‖)

/-- Sup norm on the unit disk. -/
def spectral : A → ℝ := A.spectralAt ι 0 1

theorem spectralAt_nonneg (x : A) : 0 ≤ A.spectralAt ι c r x := le_max_left ..

theorem spectral_nonneg (x : A) : 0 ≤ A.spectral ι x := spectralAt_nonneg ..

private theorem poly_bdd (f : k[X]) :
    ∃ M : ℝ≥0, ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p (algebraMap _ _ f)‖ ≤ M := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨M,hM⟩ := hf; obtain ⟨N,hN⟩ := hg
    refine ⟨M+N, fun p hp => ?_⟩
    rw [_root_.map_add, _root_.map_add]
    exact (norm_add_le ..).trans (add_le_add (hM p hp) (hN p hp))
  | monomial n a =>
    refine ⟨‖ι a‖₊ * (r.toNNReal + ‖c‖₊)^n, fun p hp => ?_⟩
    rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow, ← A.t_eq,
        ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, _root_.map_mul,
        _root_.map_pow, Sol.commutes, norm_mul, norm_pow]
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add, coe_nnnorm]
    gcongr
    calc
      ‖A.z p‖ = ‖(A.z p - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le ..).trans (add_le_add (hp.trans (le_max_left ..)) le_rfl)


private theorem pt_bdd {x : A} (hx : x ∈ A.reg) :
    ∃ M : ℝ, ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M := by
  obtain ⟨f,hf,hx⟩ := hx
  choose M hM using poly_bdd A ι c r
  let m := (Finset.range f.natDegree).sup fun i => M (f.coeff i)
  refine ⟨(m : ℝ) + 1, fun p hp => ?_⟩
  let g := p.toRingHom.comp (algebraMap k[X] A)
  have hz : (f.map g).IsRoot (p.toRingHom x) := by
    rw [IsRoot, eval_map, ← hom_eval₂, hx, map_zero]
  have h : (f.map g).cauchyBound ≤ m + 1 := by
    rw [cauchyBound, (hf.map g).leadingCoeff, nnnorm_one, div_one, hf.natDegree_map]
    refine add_le_add (Finset.sup_le fun i hi => ?_) le_rfl
    rw [coeff_map]
    exact le_trans (show ‖g (f.coeff i)‖₊ ≤ M (f.coeff i) from hM _ p hp)
      (Finset.le_sup (f := fun i => M (f.coeff i)) hi)
  exact NNReal.coe_le_coe.mpr ((hz.norm_lt_cauchyBound (hf.map g).ne_zero).le.trans h)

variable {A ι c r}

theorem spectralAt_le {x : A} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M) :
    A.spectralAt ι c r x ≤ M :=
  max_le hM (Real.iSup_le (fun p => h p.1 p.2) hM)

theorem le_spectralAt {x : A} (hx : x ∈ A.reg)
    (p : A.Pt ι) (hp : ‖A.z p - c‖ ≤ r) : ‖p x‖ ≤ A.spectralAt ι c r x := by
  refine le_max_of_le_right (le_ciSup
    (f := fun p : {p : A.Pt ι // ‖A.z p - c‖ ≤ r} => ‖p.1 x‖) ?_ ⟨p,hp⟩)
  obtain ⟨M,hM⟩ := pt_bdd A ι c r hx
  exact ⟨M, by rintro _ ⟨q,rfl⟩; exact hM q.1 q.2⟩

theorem spectral_le {x : A} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p : A.Pt ι, ‖A.z p‖ ≤ 1 → ‖p x‖ ≤ M) :
    A.spectral ι x ≤ M :=
  spectralAt_le hM (by simpa)

theorem le_spectral {x : A} (hx : x ∈ A.reg)
    (p : A.Pt ι) (hp : ‖A.z p‖ ≤ 1) : ‖p x‖ ≤ A.spectral ι x :=
  le_spectralAt hx p (by simpa)

theorem spectralAt_mono {x : A} (hx : x ∈ A.reg) {r' : ℝ} (h : r ≤ r') :
    A.spectralAt ι c r x ≤ A.spectralAt ι c r' x :=
  spectralAt_le (spectralAt_nonneg ..) fun p hp => le_spectralAt hx p (hp.trans h)

section
variable (A ι c r)

@[simp] theorem spectralAt_zero : A.spectralAt ι c r 0 = 0 :=
  le_antisymm (spectralAt_le le_rfl fun _ _ => by simp) (spectralAt_nonneg ..)

@[simp] theorem spectral_zero : A.spectral ι 0 = 0 :=
  spectralAt_zero ..

@[simp] theorem spectralAt_neg (x : A) : A.spectralAt ι c r (-x) = A.spectralAt ι c r x := by
  simp [spectralAt]

@[simp] theorem spectral_neg (x : A) : A.spectral ι (-x) = A.spectral ι x :=
  spectralAt_neg ..

theorem spectralAt_one_le : A.spectralAt ι c r 1 ≤ 1 :=
  spectralAt_le zero_le_one fun _ _ => by simp

theorem spectral_one_le : A.spectral ι 1 ≤ 1 :=
  spectralAt_one_le ..

theorem spectral_t_le : A.spectral ι A.t ≤ 1 :=
  spectral_le zero_le_one fun _ h => h

end

section
variable (ι c r) {x y : A} (hx : x ∈ A.reg) (hy : y ∈ A.reg)

include hx hy

theorem spectralAt_add_le :
    A.spectralAt ι c r (x+y) ≤ A.spectralAt ι c r x + A.spectralAt ι c r y := by
  refine spectralAt_le (add_nonneg (spectralAt_nonneg ..) (spectralAt_nonneg ..))
    fun p hp => ?_
  rw [_root_.map_add]
  exact (norm_add_le ..).trans (add_le_add (le_spectralAt hx p hp) (le_spectralAt hy p hp))

theorem spectral_add_le :
    A.spectral ι (x+y) ≤ A.spectral ι x + A.spectral ι y :=
  spectralAt_add_le ι _ _ hx hy

theorem spectralAt_add_le_max [IsUltrametricDist Ω] :
    A.spectralAt ι c r (x+y) ≤ max (A.spectralAt ι c r x) (A.spectralAt ι c r y) := by
  refine spectralAt_le (le_max_of_le_left (spectralAt_nonneg ..)) fun p hp => ?_
  rw [_root_.map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le_max (le_spectralAt hx p hp) (le_spectralAt hy p hp))

theorem spectral_add_le_max [IsUltrametricDist Ω] :
    A.spectral ι (x+y) ≤ max (A.spectral ι x) (A.spectral ι y) :=
  spectralAt_add_le_max ι _ _ hx hy

theorem spectralAt_mul_le :
    A.spectralAt ι c r (x*y) ≤ A.spectralAt ι c r x * A.spectralAt ι c r y := by
  refine spectralAt_le (mul_nonneg (spectralAt_nonneg ..) (spectralAt_nonneg ..))
    fun p hp => ?_
  rw [_root_.map_mul, norm_mul]
  exact mul_le_mul (le_spectralAt hx p hp) (le_spectralAt hy p hp)
    (norm_nonneg _) (spectralAt_nonneg ..)

theorem spectral_mul_le :
    A.spectral ι (x*y) ≤ A.spectral ι x * A.spectral ι y :=
  spectralAt_mul_le ι _ _ hx hy

omit hy

theorem spectralAt_smul (a : k) :
    A.spectralAt ι c r (a • x) = ‖ι a‖ * A.spectralAt ι c r x := by
  refine le_antisymm (spectralAt_le (mul_nonneg (norm_nonneg _) (spectralAt_nonneg ..))
    (fun p hp => ?_)) ?_
  · rw [Sol.map_smul, norm_mul]
    exact mul_le_mul_of_nonneg_left (le_spectralAt hx p hp) (norm_nonneg _)
  · by_cases ha : a = 0
    · simp [ha]
    have h : 0 < ‖ι a‖ := norm_pos_iff.mpr (by simpa)
    rw [← le_div_iff₀' h]
    refine spectralAt_le (div_nonneg (spectralAt_nonneg ..) h.le) fun p hp => ?_
    rw [le_div_iff₀' h, ← norm_mul, ← p.map_smul]
    exact le_spectralAt ((A.reg.restrictScalars k).smul_mem hx a) p hp

theorem spectral_smul (a : k) :
    A.spectral ι (a • x) = ‖ι a‖ * A.spectral ι x :=
  spectralAt_smul ι _ _ hx _

theorem spectral_t_pow_mul_le (n : ℕ) : A.spectral ι (A.t^n * x) ≤ A.spectral ι x := by
  refine spectral_le (spectral_nonneg ..) fun p hp => ?_
  rw [_root_.map_mul, _root_.map_pow, norm_mul, norm_pow]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp))
    (le_spectral hx p hp)

theorem spectralAt_hom_le {B : Cover L} (f : A →ₐ[L.R] B) :
    B.spectralAt ι c r (f x) ≤ A.spectralAt ι c r x :=
  spectralAt_le (spectralAt_nonneg ..) fun p hp =>
    le_spectralAt hx (pull f p) (by simpa)

theorem spectral_hom_le {B : Cover L} (f : A →ₐ[L.R] B) :
    B.spectral ι (f x) ≤ A.spectral ι x :=
  spectralAt_hom_le ι _ _ hx _

end
end OAI.NumberTheory.Transcendence.Curves.Cover
