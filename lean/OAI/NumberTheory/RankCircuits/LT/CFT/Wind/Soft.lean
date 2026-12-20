module

public import OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Head
public import OAI.NumberTheory.RankCircuits.XL.Seed.Soft

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {S : Parcel}

lemma soft_iff {x : Kˣ} {d} :
    Soft S d ((x:K) - 1) ↔ ∀ p ∈ S,
      dist ((Ade.diagU x).val (some p)) 1 ≤ d := by
  change _ ↔ ∀ p ∈ S, dist ((Ade.diag (x:K)) (some p)) 1 ≤ d
  simp only [dist_eq_norm, Ade.diag_apply, B.norm_le_iff, B.sub_apply, B.diag_apply,
    B.one_apply, liftAir_some, Soft, map_sub, map_one]

lemma tip_soft {d} (hd : 0 < d) :
    ∀ᶠ x : Kˣ in comap Ade.diagU (head (K:=K) S), Soft S d ((x:K) - 1) := by
  simp only [soft_iff]
  refine (eventually_all_finset _).mpr fun p hp => ?_
  exact (((Units.continuous_val.tendsto _).comp (head_some hp)).comp tendsto_comap)
    (Metric.closedBall_mem_nhds _ hd)

/-- Conversely the soft criterion suffices if we trim off archimedean. -/
lemma trim {U : Set (Ide K)} (h : U ∈ head S) :
    ∃ d > 0, ∀ x : Kˣ, Soft S d ((x:K)-1) →
      ∃ z, Ade.diagU x * Ade.postU none z ∈ U := by
  by_contra! bad
  obtain ⟨d, _,pos,lim⟩ := exists_seq_strictAnti_tendsto 0 (α := ℝ)
  choose x hx g using fun n => bad (d n) (pos n)
  let z d := (Ade.getU none (Ade.diagU (x d)))⁻¹
  have hh : Tendsto (fun n => Ade.diagU (x n) * Ade.postU none (z n)) atTop (head S) := by
    rw [tendsto_head]
    simp only [map_mul]
    rintro (_|p) hp
    · have eq (n) : Ade.getU none (Ade.postU none (z n)) = z n :=
        Units.ext (Ade.post_apply _)
      simpa only [eq,z,mul_inv_cancel] using tendsto_const_nhds
    · have eq (n) : Ade.getU (some p) (Ade.postU none (z n)) = 1 :=
        Units.ext (Ade.post_apply_of_ne (by simp) _)
      simp only [eq,mul_one]
      rw [Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff]
      exact tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ => dist_nonneg) (fun n => soft_iff.mp (hx n) p hp) lim)
  obtain ⟨n,hn⟩ := (hh.eventually (eventually_mem_set.mpr h)).exists
  exact g n _ hn
