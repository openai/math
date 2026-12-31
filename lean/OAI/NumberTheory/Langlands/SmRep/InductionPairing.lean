module

public import OAI.NumberTheory.Langlands.SmRep.Mass
public import OAI.NumberTheory.Langlands.SmRep.DualBasic
public import OAI.NumberTheory.Langlands.SmRep.InductionCell

/-!
# Natural invariant pairing on (compact) induction

For `f : H → G` and `π` a representation of H, an invariant pairing
of compact induction of π and induction of its dual twisted by the relative
module. Computed on an elementary cell, this amounts to the original pairing
scaled by a strictly positive constant (`Mass.vol`).

-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

open Topology.Langlands

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open _root_.Topology

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

variable (f : H →ₜ* G) (π : SmRep H)

/-- Smooth dual twisted by the relative module. -/
abbrev relDual : SmRep H := π.dual.twist (relMod f)

lemma relDual_eval (h : H) (l : π.relDual f) (v : π) :
    π.eval ((π.relDual f).ρ h l) (π.ρ h v) = relMod f h * π.eval l v := by
  rw [twist_ρ, map_smul, LinearMap.smul_apply, eval_invariant, smul_eq_mul]

lemma relDual_fixed {J : Subgroup H} (hJ : IsCompact (J : Set H)) (l : π.dual) :
    l ∈ (π.relDual f).fixed J ↔ l ∈ π.dual.fixed J := by
  simp only [mem_fixed, relDual, twist_ρ]
  exact forall_congr' fun h => forall_congr' fun hh => by
    rw [relMod_of_compact f hJ hh, Units.val_one, one_smul]

variable {f π}

def pairingDensity (l : (π.relDual f).ind f) (v : π.cind f) : densities f :=
  mkCind _ _ (fun g => π.eval ((π.relDual f).evalInd f g l) (π.evalCind f g v))
    (by intro h g; rw [evalInd_mul, evalCind_mul]; exact relDual_eval ..)
    (by
      filter_upwards [smooth_ind _ _ l, smooth_cind _ _ v] with k hl hv g
      rw [hl, hv])
    (by
      obtain ⟨C, hC, hv⟩ := compact_cind _ _ v
      exact ⟨C, hC, fun g hg => hv g (fun he => hg (by rw [he, map_zero]))⟩)

lemma eval_pairingDensity (l : (π.relDual f).ind f) (v : π.cind f) (g : G) :
    densEval f g (pairingDensity l v) =
      π.eval ((π.relDual f).evalInd f g l) (π.evalCind f g v) := rfl

lemma pairingDensity_ρ (l : (π.relDual f).ind f) (v : π.cind f) (g : G) :
    pairingDensity (((π.relDual f).ind f).ρ g l) ((π.cind f).ρ g v) =
      (densities f).ρ g (pairingDensity l v) := dens_ext fun _ => rfl

variable (π) in
def Mass.dualHom (μ : Mass f) :
    ((π.relDual f).ind f).Hom (π.cind f).dual :=
  Hom.ofPairing _ _
    { toFun := fun l =>
        { toFun := fun v => μ.val (pairingDensity l v)
          map_add' := by
            intro v w
            rw [← map_add]
            exact congrArg μ.val (dens_ext (by simp [eval_pairingDensity]))
          map_smul' := by
            intro z v
            rw [RingHom.id_apply, ← map_smul]
            exact congrArg μ.val (dens_ext (by simp [eval_pairingDensity])) }
      map_add' := by
        intro l k
        refine LinearMap.ext fun v => ?_
        change μ.val _ = μ.val (pairingDensity l v) + μ.val (pairingDensity k v)
        rw [← map_add]
        exact congrArg μ.val (dens_ext (by simp [eval_pairingDensity]))
      map_smul' := by
        intro z l
        refine LinearMap.ext fun v => ?_
        change μ.val _ = z • μ.val (pairingDensity l v)
        rw [← map_smul]
        exact congrArg μ.val (dens_ext (by simp [eval_pairingDensity])) }
    fun g l v => show μ.val (pairingDensity _ _) = _ by
      rw [pairingDensity_ρ]
      exact μ.invariant _ _

lemma Mass.eval_dualHom (μ : Mass f) (l : (π.relDual f).ind f) (v : π.cind f) :
    (π.cind f).eval (μ.dualHom π l) v = μ.val (pairingDensity l v) := rfl

variable {K : Subgroup G} (hf : IsClosedEmbedding f)

section

variable (x : G) (hK : IsCO K)

def cellDensity : densities f :=
  indSingle _ f x hK ⟨(1 : ℂ), fun h hh => by
    rw [char_ρ, relMod_of_compact f (indStab_co hf x hK).isCompact hh,
      Units.val_one, one_mul]⟩

lemma cellDensity_self :
    densEval f x (cellDensity hf x hK) = 1 := indSingle_self hK _

lemma cellDensity_zero {g : G} (hg : g ∉ indCell f x K) :
    densEval f g (cellDensity hf x hK) = 0 := indSingle_zero hK _ hg

lemma cellDensity_cell (h : H) {k : G} (hk : k ∈ K) :
    densEval f (f h * x * k) (cellDensity hf x hK) = relMod f h := by
  unfold cellDensity densEval
  rw [indSingle_cell _ _ _ hk, char_ρ]
  exact mul_one _

lemma cellDensity_nonneg (g : G) :
    0 ≤ (densEval f g (cellDensity hf x hK)).re ∧
      (densEval f g (cellDensity hf x hK)).im = 0 := by
  by_cases hg : g ∈ indCell f x K
  · obtain ⟨h, k, hk, rfl⟩ := mem_indCell.mp hg
    rw [cellDensity_cell _ _ _ _ hk]
    exact ⟨(relMod_pos _ _).le, relMod_im ..⟩
  · rw [cellDensity_zero _ _ _ hg]
    simp

namespace Mass

variable (μ : Mass f)

def vol : ℝ := (μ.val (cellDensity hf x hK)).re

lemma vol_pos : 0 < μ.vol hf x hK :=
  μ.pos (fun g => (cellDensity_nonneg _ _ _ g).1) ⟨x, by simp [cellDensity_self]⟩

lemma coe_vol_ne_zero : (μ.vol hf x hK : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (μ.vol_pos hf x hK).ne'

lemma val_cellDensity :
    μ.val (cellDensity hf x hK) = μ.vol hf x hK :=
  Complex.ext (Complex.ofReal_re _).symm
    ((μ.real fun g => (cellDensity_nonneg _ _ _ g).2).trans (Complex.ofReal_im _).symm)

lemma dualHom_single {l : (π.relDual f).ind f}
    (hl : l ∈ ((π.relDual f).ind f).fixed K) (v : π.fixed (indStab f x K)) :
    (π.cind f).eval (μ.dualHom π l) (π.indSingle f x hK v) =
      μ.vol hf x hK * π.eval ((π.relDual f).evalInd f x l) v := by
  rw [eval_dualHom, mul_comm, ← μ.val_cellDensity, ← smul_eq_mul, ← map_smul]
  refine congrArg μ.val (dens_ext fun g => ?_)
  rw [eval_pairingDensity, map_smul, smul_eq_mul]
  by_cases hg : g ∈ indCell f x K
  · obtain ⟨h, k, hk, rfl⟩ := mem_indCell.mp hg
    rw [indSingle_cell _ _ _ hk, evalInd_cell hl _ _ hk, relDual_eval,
      cellDensity_cell _ _ _ _ hk, mul_comm]
  · rw [cellDensity_zero _ _ _ hg, indSingle_zero _ _ hg, mul_zero, map_zero]

end Mass

end

end OAI.NumberTheory.Langlands.SmRep
