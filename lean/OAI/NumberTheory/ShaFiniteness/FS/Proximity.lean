module

public import OAI.NumberTheory.ShaFiniteness.FS.BranchAPI
import OAI.NumberTheory.RankCircuits.Place.Residue

/-! Branches in each inertia block of a horizontal place have the same vertical place. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.ShaFiniteness.Script

lemma Block.proximity {D : Script} {q : Nat.Primes} {u : FinEmb D.K q} {σ τ : D.Br}
    (h : D.Block u σ τ) :
    VPlace.mk (D.emb u σ) = VPlace.mk (D.emb u τ) := by
  have h : padAV (D.emb u σ) = padAV (D.emb u τ) := by
    apply padCongr_norm one_ne_zero
    intro x
    rw [pow_one]
    change ‖u (σ x) - u (τ x)‖ < 1
    have hh : ‖u (σ (τ.symm (τ x))) - u (τ x)‖ < 1 :=
      h (τ x) (finEmb_norm_le_one (D.emb u τ) x)
    rwa [AlgEquiv.symm_apply_apply] at hh
  exact VPlace.mk_eq_mk.mpr (fun x => DFunLike.congr_fun h x)

end OAI.NumberTheory.ShaFiniteness.Script
