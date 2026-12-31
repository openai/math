module

public import OAI.NumberTheory.Langlands.LatticeModifications.DirSpace.Contract
public import OAI.NumberTheory.Langlands.AG.TopDetect
public import OAI.NumberTheory.Langlands.AG.WP.Geometry
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.HasRank.Spanning

import OAI.NumberTheory.Langlands.AG.Spectral

/-! # Chow of contraction -/

public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands
namespace AG.WP

open Langlands
open Space
variable {k : Type} [Field k] {X : Space k} {I : Type} [Finite I]
  (w : Weights I) {E : I → QC X} {n : I → ℕ}

lemma fiberWide_off [API] (he : ∀ i, (E i).HasRank (n i)) (hn : ∀ i, 0 < n i) :
    FiberWide (π w E) (Set.range (ptMap (offι w E))) := by
  intro K _ _ u
  have pb := isPullback w u E
  refine ⟨_,_,_,pb,?_⟩
  have hs := geometry w (E := pulled u E) fun i => ((he i).pull u).isBundle
  let R := CommAlgCat.of k K
  have := hs.scheme
  have := hs.irreducible (by
    exact (ptSpec R).symm.surjective.irreducibleSpace (ptSpec R).symm.continuous)
  have := pt_quasiSober (space w (pulled u E))
  let x := u.app (𝟙 R)
  let b (i) : Module.Basis (Fin (n i)) R ((E i).obj x) :=
    Classical.choice <| HasRank.local_basis (by simpa using he i x)
  let v := fun i => (b i).coord (⟨0, hn i⟩)
  let y : (off E).space R := ⟨affMk x v, (mem_off _).mpr (fun i a =>
    ⟨a • b i ⟨0, hn i⟩, by change v i _ = _; simp [v]⟩)⟩
  obtain ⟨p,hp,_⟩ := pb.exists_app ((offι w E).app y) (𝟙 R) rfl
  intro z
  refine ⟨genericPoint _,genericPoint_specializes z,?_⟩
  have h := (genericPoint_specializes (point p ⊥)).map (continuous_ptMap (pullback w u E))
  exact h.mem_open (openImm_offι w E).isOpen ⟨point y ⊥, by rw [ptMap_point,ptMap_point,hp]⟩

end AG.WP

namespace LatticeModifications.DirSpace
open AG

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [FlatCyclesAPI k] [GrassChowAPI k] [WP.WPChowAPI k]

private lemma proper {X : Space k} {ι : Type} [Fintype ι]
    (w : WP.Weights ι) {E : ι → QC X} (h : ∀ i, (E i).IsBundle) :
    BProper (contract w E) :=
  .of_comp (by rw [contract_over]; exact peak_proper w h) (WP.bproper w h).rep

theorem resolutionProof [WP.API] : ResolutionAPI k where
  contract_bproper := proper k
  contract_post _ _ _ w {E} _ h hn := by
    refine post_flat_birational (a := inv (contractOff w E) ≫ WP.offι w (flares E)) _
      (WP.bflat w h) (peak_flat w h hn) (proper k w (fun i => (h i).isBundle))
      (WP.openImm_offι w E) (WP.fiberWide_off w h hn) ?_
    apply (off_pb w E).of_iso (asIso (contractOff w E)) (.refl _) (.refl _) (.refl _) <;> simp

end LatticeModifications.DirSpace
end OAI.NumberTheory.Langlands
