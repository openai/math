module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Siren
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ridge

/-!
# Surjectivity of naming
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Eon.Valid
variable {R : Roster} {S : Shape R} {a : ℕ} {q : Eon}
variable (h : q.Valid S a) (i : R.I)
variable [Subsingleton R.I]
variable [MarkerAPI R.p R.k R.n R.E] [PointMarkerAPI R.p R.k R.n R.E]

lemma named_home_surj (b : Badge S (baseAlg R.k)) (d : h.piece i (baseAlg R.k))
    (hb : b.low q.l = d.1.2) :
    ∃ j : R.JAll, h.Named i (j • b) d := by
  obtain ⟨d, rfl⟩ := h.spell_surj i d
  obtain ⟨n,r,f⟩ := h.sign_safe
  obtain ⟨c,e,x⟩ := Shape.ridgePoint r f h.fits d b.data hb
  obtain ⟨j, rfl⟩ := Badge.kin_base x.symm
  exact ⟨j, (h.named_spell ..).mpr e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid
