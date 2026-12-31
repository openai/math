module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Cash
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Insertion
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare.Tour

/-!
# Bare flare
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle

variable {R : Roster} {S : Shape R} [S.NoAux]
  {c : S.Center} (k : c.Chronicle)

/-- No auxiliary panels; the bare center already has half dimension. -/
def flare : S.Flare where
  toBrocade := k.market
  base := c
  m := c.a.dim
  pos := c.pos
  dim := c.dim
  maker := c.ermine
  seer := c.ermine
  graphCoeff := 1
  scale := c.a.selfScalar

lemma graph : k.flare.graph = 1 := by
  let := c.bare
  change ∑ e ∈ Finset.Iic c.profile.dim, c.tensor 1 e = _
  rw [Finset.sum_eq_single_of_mem c.profile.dim (Finset.mem_Iic.mpr le_rfl)]
  · simp [tensor]
  · exact fun i _ h => (h (Subsingleton.elim ..)).elim

lemma tour
    (warp : c.ermine.Warp c.a.dim k.form c.a.selfScalar) : k.flare.Tour where
  makerH := c.ermine_homog
  makerM := c.ermine_monic
  warp := warp
  scale_ne := c.a.selfScalar_ne
  portable A _ v _ := ⟨(),k.portable A v⟩

lemma hard : k.flare.toBrocade.HardCurrency := by
  rintro A c n U X e ⟨_,_,q,v,f,_,rfl⟩
  exact AG.RealCoeff.rational_of _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle
