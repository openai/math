module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CenterBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Marker
public import Mathlib.RingTheory.WittVector.Basic

/-!
# Markers on a wall shape
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

variable {R : Roster} {S : Shape R} (c : S.Center)

/-- Unary indexing of width letters by panels of the profile. -/
def idx : c.profile.Panel ≃ S.Panel :=
  Equiv.ofBijective (fun j => ⟨c.i,j⟩) (by
    refine ⟨fun x y h => ?_, ?_⟩
    · exact eq_of_heq (Sigma.mk.inj h).2
    · rintro ⟨i,j⟩
      obtain rfl := c.eq i
      exact ⟨j,rfl⟩)

lemma idx_apply (j) : c.idx j = ⟨c.i,j⟩ := rfl

/-- Marker pattern over the Witt base. -/
abbrev Quill := c.profile.Marker c.a (WittVector R.p R.k)

/-- Residual marker. -/
def trim (z : c.Quill) : c.profile.Marker c.a R.k :=
  z.baseChange WittVector.constantCoeff

lemma quill_castDim : c.profile.castDim c.a = c.tileDim := rfl

lemma tileDim_quill (z : c.Quill) : c.tileDim = z.m + z.gap := z.castDim

lemma dim_quill (z : c.Quill) : S.dim = 2 * z.m := by
  rw [c.dim_split,c.tileDim_quill z]
  have := z.add_gap
  omega

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
