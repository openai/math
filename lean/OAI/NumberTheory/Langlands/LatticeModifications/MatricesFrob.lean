module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatFrob
public import OAI.NumberTheory.Langlands.LatticeModifications.Corr

/-! # Frobenius and relabelling on correspondences -/

@[expose] public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {u v w : List (Step n E)}

variable {E' : Type} (d : ℤ) (σ : E ≃ E')

namespace pair
open chain

variable (p k) in
/-- Frobenius on both chains. -/
def F (u v : List (Step n E)) :
    pair p k u v ⟶ pair p k (u.map (Step.map σ)) (v.map (Step.map σ)) :=
  lift (fst .. ≫ chain.F p k d σ _) (snd .. ≫ chain.F p k d σ _)
    (by simp only [Category.assoc, F_src, condition_src_assoc])
    (by simp only [Category.assoc, F_tgt, condition_tgt_assoc])

@[reassoc (attr := simp)] lemma F_fst :
    F p k d σ u v ≫ fst .. = fst .. ≫ chain.F p k d σ _ := rfl

@[reassoc (attr := simp)] lemma F_snd :
    F p k d σ u v ≫ snd .. = snd .. ≫ chain.F p k d σ _ := rfl

instance : IsIso (F p k d σ u v) := by
  let h := lift (fst _ _ (u.map _) (v.map _) ≫ inv (chain.F p k d σ u))
    (snd .. ≫ inv (chain.F p k d σ v))
    (by
      rw [← cancel_mono (latSpace.F p k n d σ)]
      simp only [Category.assoc, ← F_src, IsIso.inv_hom_id_assoc, condition_src])
    (by
      rw [← cancel_mono (latSpace.F p k n d σ)]
      simp only [Category.assoc, ← F_tgt, IsIso.inv_hom_id_assoc, condition_tgt])
  exact ⟨h, hom_ext (by simp [h]) (by simp [h]), hom_ext (by simp [h]) (by simp [h])⟩

variable (p k) in
lemma isPullback_F (u v : List (Step n E)) :
    IsPullback (F p k d σ u v) (fst ..) (fst ..) (chain.F p k d σ u) :=
  .of_horiz_isIso ⟨rfl⟩

end pair

namespace Corr

variable [BM (Space k)] [Biv (Space k)]

/-- Pull a correspondence back via Frobenius. -/
def baseF :
    Corr p k (u.map (Step.map σ)) (v.map (Step.map σ)) →ₗ[ℚ] Corr p k u v :=
  Op.baseₗ (pair.isPullback_F p k d σ u v)

lemma baseF_degree {α : Corr p k (u.map (Step.map σ)) (v.map (Step.map σ))}
    {i : ℤ} (ha : α.HasDegree i) :
    (baseF d σ α).HasDegree i :=
  ha.base (pair.isPullback_F p k d σ u v)

end OAI.NumberTheory.Langlands.LatticeModifications.Corr
