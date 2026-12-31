module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Projective
import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.ShrinkQuot

/-! # Projective hyperplane of a single panel -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG Space chain

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} (s : Step n E)

lemma single : Ribbon s.down s.rank (panel.input p k s) (arrival p k s) :=
  fun _ _ a => (edge_test.mp (edge_pp a)).1

open GhostSystem.Lat

section

variable {p k} {X : Space k} [PerfectLocal p X]
  {H L H' L' : (GhostSystem.trivial p (GD.discrete X) n).Lat} {r r' : ℕ}

private lemma same_gap (h : Down r H L) (h' : Down r' H' L') (e : H = H') (f : L = L') :
    Nonempty (h.bund.obj ≅ h'.bund.obj) := by
  subst H' L'; exact ⟨Iso.refl _⟩

private lemma shrink_gap (h : Down r H L) (h' : Down r' (H.shrink 1) (L.shrink 1)) :
    Nonempty (h.bund.obj ≅ h'.bund.obj) := by
  have := shrink_iso 1 h h'
  exact ⟨asIso (numberMap _ _ (H.shrink_number 1) (L.shrink_number 1)).hom⟩

end

variable [Finite E]
open chain.panel

private lemma panel_kernel :
    Nonempty (((panel.down p k s).reverse s.grRank_le).bund.obj ≅
      (QC.pull (panel p k s)).obj (Grass.K ..)) :=
  short_kernel (pshort (panel.down p k s) ((panel.down ..).reverse s.grRank_le)
    ((high ..).down_shrink))
    (f := src ..) (M := latSpace.red p k n s.factor)
    (lat.reductionIso (panel.input p k s)) (quotient_rank p k s)

/-- A panel of a single rank-one step, as a projective bundle. -/
lemma panel_pb (hs : s.rank = 1) :
    ∃ (V : QC (latSpace p k n E)) (_ : V.HasRank n)
      (e : Grass (latSpace.red p k n s.factor) s.grRank ≅ Grass V 1),
      e.hom ≫ Grass.π .. = Grass.π .. ∧
      Nonempty ((single p k s).sheet.obj ≅
        (QC.pull (panel p k s ≫ e.hom)).obj (Grass.Q ..)) := by
  rcases s with ⟨i, d, r, rp, le⟩
  change r = 1 at hs
  subst r
  cases d
  · -- Up: use the dual Grassmannian. The pre-dual gap
    -- is the kernel via scaling both lattices down by p.
    let s : Step n E := ⟨i, false, 1, rp, le⟩
    let V : Bund (latSpace p k n E) :=
      ⟨_, (latSpace.hasRank_red p k n i).isBundle⟩
    have hv : V.obj.HasRank n := latSpace.hasRank_red ..
    have hw : V.obj.HasRank (s.grRank + 1) := by
      rw [show s.grRank + 1 = n from Nat.sub_add_cancel le]
      exact hv
    refine ⟨QC.dual V, hv.dual, Grass.duality V hw, Grass.duality_hom_π V hw, ?_⟩
    have mid : Ribbon false 1 (panel.input p k s) (arrival p k s) := single ..
    obtain ⟨e⟩ := shrink_gap mid.rev.down ((panel.down p k s).reverse s.grRank_le)
    obtain ⟨e'⟩ := panel_kernel p k s
    exact ⟨QC.dualIso mid.rev.sheet ((Bund.pull (panel p k s)).obj
      (Grass.kernelBundle V s.grRank)) (e ≪≫ e') ≪≫
        (QC.pull (panel p k s)).mapIso (Grass.dualityQuotient V hw).symm⟩
  · let s : Step n E := ⟨i, true, 1, rp, le⟩
    refine ⟨_, latSpace.hasRank_red p k n i, Iso.refl _, Category.id_comp _, ?_⟩
    have mid : Ribbon true 1 (panel.input p k s) (arrival p k s) := single ..
    obtain ⟨e⟩ := same_gap mid.down (panel.down p k s) rfl (shrink_zero _).symm
    exact ⟨e ≪≫ (Grass.liftIso (src p k [s]) _ (quotient_rank ..)
      _ (surjective_project ..)).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
