module

public import OAI.NumberTheory.Langlands.LatticeModifications.SingleTop
public import OAI.NumberTheory.Langlands.AG.CycleAPI
public import OAI.NumberTheory.Langlands.AG.ChowPoint
public import OAI.NumberTheory.Langlands.AG.TotalChern
public import OAI.NumberTheory.Langlands.AG.Grass
import OAI.NumberTheory.Langlands.LatticeModifications.PanelCanonical
import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws
import OAI.NumberTheory.Langlands.AG.ZeroDetect
import OAI.NumberTheory.Langlands.GrassDuality
import OAI.NumberTheory.Langlands.AG.Rep

/-! # Top detection by zero-cycles -/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {X : Space k}
  [ChowBM k] [Biv (Space k)] [Orientation k]
  [CycleAPI k] [ChernAPI k] [ProjChowAPI k]

private lemma line_zero {M : QC X} (h : M.HasRank n) :
    ZeroDetect (Grass.π M 1) := by
  apply (projLaw h).zeroDetect
  · exact chern_degree (Grass.hasRank_Q M 1).isBundle _
  · intro T _ i hi
    exact grade_eq_bot (fun x => (hi.trans_le (iDim_nonneg x)).ne')

private lemma plane_zero {M : QC X} (h : M.HasRank (n+1)) :
    ZeroDetect (Grass.π M n) := by
  let B : Bund X := ⟨M,h.isBundle⟩
  have hb : B.obj.HasRank (n+1) := h
  change ZeroDetect (Grass.π B.obj n)
  rw [← Grass.duality_hom_π B hb]
  exact (BEquiv.iso _).zeroDetect.comp (line_zero hb.dual)

open chain
variable (p k) [ChowModelAPI k] [Grass.API]

private lemma step_zero (s : Step n E) (h : s.rank = 1) :
    ZeroDetect (chain.src p k [s]) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by have := s.rank_le; omega⟩
  rw [← panel_π]
  apply (panel_bequiv ..).zeroDetect.comp
  rcases show s.grRank = 1 ∨ s.grRank = m from by unfold Step.grRank; split <;> omega with e|e
  · rw [e]; exact line_zero (latSpace.hasRank_red ..)
  · rw [e]; exact plane_zero (latSpace.hasRank_red ..)

private lemma chain_zero (w : List (Step n E)) (d : ∀ s ∈ w, s.rank = 1) :
    ZeroDetect (chain.src p k w) := by
  induction w with
  | nil => exact (BEquiv.iso _).zeroDetect
  | cons s w ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at d
    exact ((ih d.2).base (chain.isPullback p k [s] w).flip).comp (step_zero _ _ _ d.1)

variable (n E) [ChainOrientation p k n E] [ChainOrientationLaws p k n E]

public lemma singleTop [Good (pt k)] [ChowPointAPI k] : SingleTop p k n E where
  detect {w} d {X i x} s {α} ha e := by
    have z := chain_zero p k w d
    have p₀ := z.proper.base s
    have := p₀.rep.source
    have h := (pt_duality k).strong ((chain.orient_strong p k w).base s)
    apply h.ext
    simp only [Op.eval, Op.zero_act, LinearMap.zero_apply]
    refine z.detect s ?_ ?_
    · simpa using! ha.eval h.degree
    · have g := ((chain.orient p k w).base s).cap_integral p₀ (.id_horiz _) α (ptClass k)
      simpa [e] using! g.symm

end OAI.NumberTheory.Langlands.LatticeModifications
