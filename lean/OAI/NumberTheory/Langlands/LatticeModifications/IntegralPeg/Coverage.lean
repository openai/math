module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Rule
public import OAI.NumberTheory.Langlands.LatticeModifications.Panorama
public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasOrientation
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong
import OAI.NumberTheory.Langlands.LatticeModifications.AtlasAction
import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws
import OAI.NumberTheory.Langlands.LatticeModifications.MatricesSwing
import OAI.NumberTheory.Langlands.AG.GD.Action.ActionTuple

/-! View coverage with proper auxiliary factors. -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [Finite E]
  [ChowBM k] [Biv (Space k)]

structure Coverage : Prop where
  projective (Y : Space k) [QP Y] : Proper Y.toPt → BProper (Y.perfection p).toPt
  covers {Y : Space k} : BProper Y.toPt →
    ∃ d : ℤ, ∀ (σ : Equiv.Perm E) (w : List (Step n E)),
      Framed (source p w Y) (wordDim w + d) ∧
      ∀ (l : ℕ), Framed (host p σ w l Y) ((wordDim w : ℤ) + jetDim n E l + d)

variable [CycleAPI k] [Good (pt k)] [RatBoundAPI k]

variable {k} in
private lemma above {Y : Space k} (py : BProper Y.toPt) :
    ∃ d : ℤ, RelBound DimLE Y.toPt d := by
  have := py.rep.source
  obtain ⟨d,hd⟩ := exists_dim_le_nat (CycleAPI.dim_finite Y)
  refine ⟨d, RatBoundAPI.bound py.rep ?_⟩
  intro U _ x i s
  have : IsIso x := by rw [Subsingleton.elim x (𝟙 _)]; infer_instance
  have := s.isIso_fst_of_isIso
  rw [DimLE, dim_of_homeo (ptHomeo (asIso i))]
  simpa using hd

variable [JetOrientation p k n E] [JetOrientationLaws p k n E]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
  [ChowModelAPI k] [QP (pt k)] [ChowPointAPI k] [OpDetectAPI k]

lemma coverage : Coverage p k n E where
  projective Y _ hy :=
    (ChowModelAPI.proj_equiv p Y).proper.comp hy.bproper
  covers {Y} py := by
    obtain ⟨d,hd⟩ := above py
    use d
    intro σ w
    constructor
    · have h := chain.orient_strong p k w
      have s := (prod.isPullback (chain p k w) Y).flip
      refine ⟨(py.rep.base s).comp h.rep, .precomp h.rep ?_ (hd.base s), fun u =>
        ⟨u+w.length+w.length,by omega,⟨(chain.jetAction p k ?_).rightConst Y⟩⟩⟩
      · simpa using h.rel
      · unfold JetReaches; norm_cast; omega
    · intro l
      have h := returnLeg.strong_orient w l (latSpace.F p k n 1 σ) (𝟙 _)
      have s := (prod.isPullback (uAtlas p k σ w l) Y).flip
      refine ⟨(py.rep.base s).comp h.rep, .precomp h.rep ?_ (hd.base s), fun u =>
        ⟨u+l+w.length+w.length,by omega,⟨(uAtlas.action p k σ ?_).rightConst Y⟩⟩⟩
      · simpa [add_comm] using h.rel
      · unfold uAtlas.Room; norm_cast; omega

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
