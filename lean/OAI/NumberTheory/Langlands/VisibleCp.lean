module

public import OAI.NumberTheory.Langlands.LFieldVisible
public import OAI.NumberTheory.Langlands.Cp.SenBasic

/-!
# Visible places into Cp

Helper for sight chambers.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime] (α : ClosureHom ℚ ℚ_[p])

namespace LField

variable (K : LField)

/-- Embedding into the completed algebraic closure. -/
@[expose]
def localCp : K →+* Cp p :=
  (algebraMap (QpBar p) (Cp p)).comp (K.localEmb α)

lemma norm_localCp (x : K) : ‖K.localCp α x‖ = (K.visible α).toPlace.abv x := by
  rw [localCp, RingHom.comp_apply, norm_algebraMap', norm_localEmb]

lemma localCp_incl (L : LField) (h : L ≤ K) (x : L) :
    K.localCp α (incl h x) = L.localCp α x := by
  simp only [localCp, localEmb, RingHom.comp_apply, emb_incl]

end LField

namespace GField

variable (K : GField)

lemma localCp_localProj (g : Gp p) (x : K) :
    K.localCp α (K.localProj α g x) = g • K.localCp α x := by
  simp only [LField.localCp, RingHom.comp_apply, localEmb_localProj]
  exact (Cp.smul_algebraMap ..).symm

lemma localCp_incl (L : GField) (h : L ≤ K) (x : L) :
    K.localCp α (incl h x) = L.localCp α x :=
  LField.localCp_incl α _ _ (toLField_le.mpr h) x

end GField

end OAI.NumberTheory.Langlands
