module

public import OAI.NumberTheory.Langlands.Satake.Zonal
import OAI.NumberTheory.Langlands.Satake.Dual

/-!
# Twist and dual laws

We finish the unitary Satake laws. To see inverse roots for dual representations
we express the complex conjugate minuscule sum in terms of the complementary sum
and central character.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Finset

namespace OAI.NumberTheory.Langlands.Satake

variable {n : ℕ}

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma det_step (J : Finset (Fin n)) :
    MGL.det (step K J) = uniformizer K ^ J.card := by
  ext
  change (step K J).val.det = _
  simp [step, apply_ite]

namespace Zonal

open Langlands Langlands.Extensions

variable {π : HilbDual (MGL n K)} {f : MGL n K → ℂ}
  (hf : Zonal π f) (H : HilbBase n K)
include hf H

lemma formula (r : ℕ) (hr : r ≤ n) :
    eigen n K π.satake r =
      ∑ J ∈ subsets n r, (resCard K : ℂ) ^ (pairs J).card * f (step K J) := by
  rw [hf.eigen_eq H r hr,
    hf.right.hecke_eval r (fun J => f (step K J))
      (fun p => hf.left _ (echU_mem_maxK p))]
  simp only [nsmul_eq_mul, Nat.cast_pow]

lemma twist_satake {χ : LocalChar K} (hχ : χ.Unramified) (hu : χ.IsUnitary) :
    (π.detTwist χ hu).satake = π.satake.map ((χ (uniformizer K) : ℂ) * ·) := by
  have hz := hf.twist hχ hu
  refine ext_eigen (K:=K) (hz.card H) (by rw [Multiset.card_map, hf.card H]) ?_
  intro r hr
  rw [hz.formula H r hr, eigen, Multiset.esymm_map_mul, mul_left_comm]
  change _ = _ * eigen n K π.satake r
  rw [hf.formula H r hr, mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  rw [det_step, mem_subsets.mp hJ, map_pow, Units.val_pow_eq_pow_val, mul_left_comm]

lemma dual_conj : π.dual.satake = π.satake.map conj := by
  refine ext_eigen (K:=K) (hf.dual.card H) (by rw [Multiset.card_map, hf.card H]) ?_
  intro r hr
  rw [hf.dual.eigen_eq H r hr]
  simp only [hecke, ← map_sum]
  change conj (hecke r f) = _
  rw [← hf.eigen_eq H r hr]
  simp [eigen, Multiset.esymm_map]

lemma dual_satake : π.dual.satake = π.satake.map (·⁻¹) := by
  refine ext_eigen (K:=K) (hf.dual.card H) (by rw [Multiset.card_map, hf.card H]) ?_
  intro r hr
  have hnz : π.satake.prod ≠ 0 := by rw [hf.prod H]; exact Units.ne_zero _
  have hrs : r + (n-r) = n := by omega
  apply mul_left_cancel₀ hnz
  rw [eigen_compl (hf.card H) (mt Multiset.prod_eq_zero_iff.mpr hnz) hrs,
    hf.dual.formula H r hr, hf.eigen_eq H _ (Nat.sub_le ..), ← hf.right.hecke_flip hrs]
  have hk : RightK (fun g => f (cellFlip g)) := by
    intro g k hk
    dsimp only
    rw [cellFlip, map_mul, ← mul_assoc, hf.right _ (contragredient_mem hk)]
    rfl
  rw [hk.hecke_eval r (fun J => π.satake.prod * conj (f (step K J))) ?_]
  · rw [mul_sum]
    exact sum_congr rfl fun _ _ => by rw [nsmul_eq_mul, Nat.cast_pow, mul_left_comm]
  · intro p
    rw [cellFlip, triangular, map_mul, hf.scalar H, hf.left _ (contragredient_mem (echU_mem_maxK p)),
      hf.conj_apply, step, contragredient_diag, hf.prod H]

lemma laws : Laws π where
  hasSatake := (hf.satake_bound H).1
  unramified := hf.unramified H
  prod_eq := hf.prod H
  norm_le := (hf.satake_bound H).2 _
  unitary := (hf.dual_conj H).symm.trans (hf.dual_satake H)
  dual := hf.dual.spherical
  dual_satake := hf.dual_satake H
  twist hχ hu := (hf.twist hχ hu).spherical
  twist_satake := hf.twist_satake H

end Zonal

theorem proveLaw (H : ∀ n (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K], HilbBase n K) : Law where
  holds h :=
    let ⟨_,hf⟩ := exists_zonal h
    hf.laws (H _ _)

end OAI.NumberTheory.Langlands.Satake
