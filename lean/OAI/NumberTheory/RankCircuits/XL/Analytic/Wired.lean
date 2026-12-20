module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Cord
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Diagonal

/-!
# Weak modular forms with specified coefficient field

Auxiliary file for the torsion coordinate constructions.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open UpperHalfPlane LaurentSeries

structure Wired (N : ℕ) (K : Subfield ℂ) (k : ℤ) (f : ℍ → ℂ) : Prop where
  weak : Weak N k f
  fixed (σ : Gal(ℂ/ℚ)) (h : ∀ c ∈ K, σ c = c) :
    MCurve.auto σ.toRingEquiv (expansion N f) = expansion N f

variable {N : ℕ} {K : Subfield ℂ} {k l : ℤ} {f g : ℍ → ℂ}

namespace Wired

lemma coeff (hf : Wired N K k f) (i) : (expansion N f).coeff i ∈ K := by
  apply mem_of_fixed
  intro σ h
  change σ.toRingEquiv _ = _
  rw [← auto_coeff, hf.fixed σ h]

lemma of_coeff (hf : Weak N k f) (h : ∀ i, (expansion N f).coeff i ∈ K) :
    Wired N K k f := by
  refine ⟨hf, fun σ hs => ?_⟩
  ext i
  rw [auto_coeff]
  exact hs _ (h i)

lemma cast (hf : Wired N K k f) (e : k = l) : Wired N K l f := e ▸ hf

variable [NeZero N]

lemma fiber (hf : Wired N K 0 f) : shape f ∈ fiber N K :=
  mem_fiber.mpr ⟨shape_full hf.weak, ((Reads.of_shape hf.weak).based_iff K).mpr hf.coeff⟩

lemma level (hf : Wired N K k f) {M} [NeZero M] (d : N ∣ M) :
    Wired M K k f where
  weak := hf.weak.mono d
  fixed σ h := by
    obtain ⟨t,rfl⟩ := d
    let m : ℕ+ := ⟨t, Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (N*t)))⟩
    apply widen_inj (N*(m:ℕ))
    change widen (N*(m:ℕ)) (MCurve.auto σ.toRingEquiv (expansion (N*(m:ℕ)) f)) =
      widen _ (expansion (N*(m:ℕ)) f)
    rw [widen_auto, (hf.weak.has.expand m).eq, widen_expand, ← widen_auto, hf.fixed σ h]

lemma C {c : ℂ} (h : c ∈ K) : Wired N K 0 (fun _ => c) := by
  apply of_coeff (Weak.const _)
  intro i
  rw [(HasExpansion.C c).eq, HahnSeries.C_apply, HahnSeries.coeff_single]
  split
  · exact h
  · exact zero_mem _

lemma zero : Wired N K k 0 := by
  apply of_coeff Weak.zero
  intro i
  rw [HasExpansion.zero.eq, HahnSeries.coeff_zero]
  exact zero_mem _

lemma add (hf : Wired N K k f) (hg : Wired N K k g) :
    Wired N K k (f + g) where
  weak := hf.weak.add hg.weak
  fixed σ h := by
    rw [(hf.weak.has.add hg.weak.has).eq, map_add, hf.fixed σ h, hg.fixed σ h]

lemma sub (hf : Wired N K k f) (hg : Wired N K k g) :
    Wired N K k (f - g) where
  weak := hf.weak.sub hg.weak
  fixed σ h := by
    rw [(hf.weak.has.sub hg.weak.has).eq, map_sub, hf.fixed σ h, hg.fixed σ h]

lemma mul (hf : Wired N K k f) (hg : Wired N K l g) :
    Wired N K (k+l) (f * g) where
  weak := hf.weak.mul hg.weak
  fixed σ h := by
    rw [(hf.weak.has.mul hg.weak.has).eq, map_mul, hf.fixed σ h, hg.fixed σ h]

lemma div (hf : Wired N K k f) (hg : Wired N K l g) (hn : ∀ z, g z ≠ 0) :
    Wired N K (k-l) (f / g) where
  weak := hf.weak.div hg.weak hn
  fixed σ h := by
    rw [(hf.weak.has.div hg.weak.has).eq, map_div₀, hf.fixed σ h, hg.fixed σ h]

lemma pow (hf : Wired N K k f) (n : ℕ) : Wired N K (k*n) (f^n) where
  weak := hf.weak.pow _
  fixed σ h := by rw [(hf.weak.has.pow n).eq, map_pow, hf.fixed σ h]

lemma inv (hf : Wired N K k f) (hn : ∀ z, f z ≠ 0) : Wired N K (-k) f⁻¹ where
  weak := hf.weak.inv hn
  fixed σ h := by rw [hf.weak.has.inv.eq, map_inv₀, hf.fixed σ h]

end Wired

variable [Weighted] [NeZero N] {P Q R S : Col N}

lemma wired_torsion (hK : HasRoots K N) {k : ℕ} (hk : k = 2 ∨ k = 3)
    {v : Row N} (hv : v ≠ 0) : Wired N K k (torsion k v) where
  weak := weak_torsion hk hv
  fixed σ h := by
    have e : Matrix.vecMul v (MCurve.diag 1) = v :=
      row_ext (diag_zero _) (by rw [diag_one, Units.val_one, mul_one])
    rw [auto_torsion _ hk hv, cyc_fixed hK h, e]

lemma wired_tx (hK : HasRoots K N) (hP : P ≠ 0) : Wired N K 2 (tx P) :=
  wired_torsion hK (Or.inl rfl) (asRow_ne hP)

lemma weak_tx (hP : P ≠ 0) : Weak N 2 (tx P) := (wired_tx (HasRoots.top _) hP).weak

lemma Apart.wired (h : Apart P Q) (hK : HasRoots K N) :
    Wired N K 2 (tx P - tx Q) := (wired_tx hK h.left).sub (wired_tx hK h.right)

lemma wired_ratio (hK : HasRoots K N) (hP : P ≠ 0) (hQ : Q ≠ 0) (d : Apart R S) :
    Wired N K 0 ((tx P - tx Q) / (tx R - tx S)) :=
  ((wired_tx hK hP).sub (wired_tx hK hQ)).div (d.wired hK) d.tx_ne

lemma weak_ratio (hP : P ≠ 0) (hQ : Q ≠ 0) (d : Apart R S) :
    Weak N 0 ((tx P - tx Q) / (tx R - tx S)) :=
  (wired_ratio (HasRoots.top _) hP hQ d).weak

lemma ratio_mem (hK : HasRoots K N) (hP : P ≠ 0) (hQ : Q ≠ 0) (d : Apart R S) :
    ratio P Q R S ∈ fiber N K :=
  (wired_ratio hK hP hQ d).fiber

lemma ratio_full (hP : P ≠ 0) (hQ : Q ≠ 0) (d : Apart R S) :
    ratio P Q R S ∈ full N := shape_full (weak_ratio hP hQ d)

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
