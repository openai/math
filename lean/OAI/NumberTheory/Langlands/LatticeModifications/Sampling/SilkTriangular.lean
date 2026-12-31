module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SamplingTriangular
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Pool
import OAI.AlgebraicGeometry.Langlands.Affinoid.MonicRoot
import OAI.AlgebraicGeometry.Langlands.Berk.Gauss

/-!
# Triangular degree stability on the polydisk
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands

open Affinoid

open TateAlg

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] {ι : Type} [Finite ι]

lemma polyDisk_value {f : (ι → K) → K} (h : PolyDisk f)
    {A : Type} [CommRing A] [Algebra K A] (x : ι → A) :
    ∃ a, ∀ z : A →ₐ[K] K, InDisk (z ∘ x) → z a = f (z ∘ x) := by
  obtain ⟨g,e⟩ := h
  refine ⟨MvPolynomial.aeval x g, fun z hz => ?_⟩
  rw [← e _ hz, ← MvPolynomial.aeval_eq_eval]
  exact DFunLike.congr_fun (MvPolynomial.comp_aeval x z) g

lemma inDisk_pt (z : TateAlg ι K →ₐ[K] K) : InDisk (z ∘ X) :=
  disk_le z

variable [LinearOrder ι] {n : ℕ} {f : (ι → K) → ι → K}

lemma MonOfPower.stroke (h : MonOfPower n f) (hn : 0 < n)
    (a : ι → TateAlg ι K) (ha : ∀ (z : TateAlg ι K →ₐ[K] K) i, z (a i) = f (z ∘ X) i) :
    Stroke K a (n ^ Nat.card ι) := by
  have le (z : TateAlg ι K →ₐ[K] K) (i) : ‖z (a i)‖ ≤ 1 :=
    (ha z i).symm ▸ h.mem _ (inDisk_pt z) i
  obtain ⟨g,eg⟩ := disk_hom a le
  choose p ep using fun i : ι => disk_hom (K := K)
    (fun j => if j < i then (X j : TateAlg ι K) else 0) (fun z j => by
      split
      · exact disk_le z j
      · simp)
  let t (i) := p i (a i)
  have hd (i) : Depends {j | j < i} (t i) := by
    intro B _ _ _ _ _ u v he
    have : u.comp (p i) = v.comp (p i) := disk_hom_ext (fun j => by
      rw [AlgHom.comp_apply,AlgHom.comp_apply,ep]
      split
      · exact he j ‹_›
      · simp)
    exact DFunLike.congr_fun this _
  have ht (i) : ‖t i‖ ≤ 1 := pt_bound (K := K) (a := t i)
    (fun z => le (z.comp (p i)) i) (Berk.gauss ..)
  obtain ⟨w,hw,ew⟩ := triangular id hn t ht hd
  refine (hw.perturb_disk (Parameters.disk K ι) g ?_).stroke eg
  intro z i
  let y := z.comp (p i)
  have ey : (y ∘ X) i = 0 := by simp [y,ep]
  have et : z (t i) = f (y ∘ X) i := ha y i
  have hs := h.same i _ _ (inDisk_pt y) (inDisk_pt z)
    (fun j hj => by simp [y,ep,hj])
  rw [ey,zero_pow hn.ne',sub_zero,sub_sub_eq_add_sub] at hs
  rw [ew,map_add,map_pow,et,eg,ha,add_comm]
  exact hs

theorem triangularLaw : TriangularLaw where
  solve := by
    intro ι K _ _ _ _ _ _ n hn f hf hp
    choose a ha using fun i => polyDisk_value (hp i) (X : ι → TateAlg ι K)
    obtain ⟨x,hx⟩ := (hf.stroke hn a (fun z i => ha i z (inDisk_pt z))).solve
      (pow_pos hn _) 0 (by simp)
    exact ⟨_,inDisk_pt x,funext fun i => (ha i x (inDisk_pt x)).symm.trans (hx i)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
