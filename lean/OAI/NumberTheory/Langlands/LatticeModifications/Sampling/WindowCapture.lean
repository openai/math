module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Window
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.WindowProjection
import OAI.AlgebraicGeometry.Langlands.Affinoid.Overconverge
import OAI.AlgebraicGeometry.Langlands.Affinoid.Height
import OAI.AlgebraicGeometry.Langlands.WeierstrassDomain

/-! Trap on relative subdomains with continuous barrier. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands

open Affinoid Berk Set Topology Filter

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A]
    [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A]

private lemma capture_of_proj {d : ℕ} (hd : PureDim A d)
    {U : Set (Berk A)} (hp : HasProjection K U d) (M : ℝ) :
    Capture (Window M) (pt (K := K) ⁻¹' U) 0 := by
  obtain ⟨V,B,f,p,r,hu,-,hf,hp,hr,hr',e⟩ := hp univ isOpen_univ (subset_univ _)
  intro a b h
  simp only [Pi.zero_apply, add_zero]
  have hB : PureDim B (Nat.card (Fin d)) := by simpa using hd.dom hf
  obtain ⟨C,hc,hs,ht⟩ := compact_projection p hp hB M hr hr' h
  refine ⟨(fun z => z.comp f) '' C,?_,hc.image ?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (e (pt z)).mpr (hs _ hz)
  · exact continuous_pts_iff.mpr fun _ => continuous_eval_pt _
  intro u hw hb x hx
  obtain ⟨y,rfl⟩ := hf.surj_pt (interior_subset (hu hx))
  exact ht (fun z => u (z.comp f)) ⟨fun _ => hw.bound _,
    fun hB g => hw.pull hB (g.comp f)⟩
    (fun z hz => hb _ (mem_image_of_mem _ hz)) y ((e (pt y)).mp hx)

theorem window_capture : WindowCapture K := by
  classical
  intro ι _ M a ha ha' D V g hg he
  have : Capture (Window M) (pt ⁻¹' D) (g ∘ pt (K := K)) := by
    have hk : IsCompact D := by
      dsimp [D]; rw [ofPred_forall]
      exact (isClosed_iInter (fun _ => isClosed_le (Berk.continuous_eval _) continuous_const)).isCompact
    refine Capture.of_basis hk pt hg ?_
    intro x hx U hu
    obtain ⟨V,hV,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
    obtain ⟨s,t,hx',hs⟩ := exists_laurent K hV
    have hL : laurent s t ∩ D ∈ 𝓝[D] x :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (laurent_mem_nhds s t hx')) self_mem_nhdsWithin
    refine ⟨_,hL,fun _ hy => h ⟨hs hy.1,hy.2⟩,
      capture_of_proj (pureDim_tate K ι) ?_ _⟩
    let f (i : ι) := a⁻¹ • TateAlg.X (A := K) i
    let s' := s ∪ Finset.univ.image f
    have eq : laurent s t ∩ D = laurent s' t := by
      ext y
      simp [laurent,D,s', or_imp, forall_and,f, apply_smul, inv_mul_le_iff₀ ha]
      tauto
    have w : Generates (Algebra.ofId K (TateAlg ι K)) TateAlg.X :=
      ⟨.id _ _,Function.surjective_id,fun _ => rfl,fun _ => rfl⟩
    rw [eq]
    exact projection_laurent _ _ (pureDim_tate K ι)
      ⟨x, eq ▸ mem_of_mem_nhdsWithin hx hL⟩ w
      (fun y hy i => ((eq.symm.subset hy).2 i).trans_lt ha')
  intro a b h
  obtain ⟨C,hC,hk,t⟩ := this a b h
  refine ⟨C,hC,hk,fun w hw hlow x hx => ?_⟩
  rw [← he hx]
  exact t w hw (fun y hy => (he (hC hy)).symm ▸ hlow y hy) x hx

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
