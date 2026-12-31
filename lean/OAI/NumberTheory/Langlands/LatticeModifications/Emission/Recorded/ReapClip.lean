module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Recorded
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Reap
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings.Valid.ClipFits

/-! # Reaping from recorded clips -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
    {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {x : Years K S} {c : Seal.Mode} {π : (W.bind Z).Reindex U}
    {F : Face} {m : S.Records}

theorem Recorded.reaped (h : Recorded c π x F m)
    (d : (x.scene U F m).Dense c ((x.clips π F m).forget F.plainHead.eff)) :
    x.Reaped c π F m :=
  ⟨_, _, (x.clips π F m).lift F.plainHead.eff, d,
    h.valid.total _, Lab.Catalog.Echoes.issues h.sampled, h.valid.fits _ F⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
