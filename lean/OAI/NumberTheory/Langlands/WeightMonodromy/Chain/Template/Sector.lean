module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Params

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Regions

/-!
# Chain template sectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square Set

namespace Template

variable {X : ℝ} {t : Template X}

lemma sector_zone {c w : ℝ} (h : t.zone c w ⊆ arcOpen) (hw : 0 ≤ w) :
    MT.Sector t.face (t.zone c w) := by
  have hi : c-w ≤ c+w := by linarith
  have l := h (a := (t.face,c-w)) ⟨rfl,le_rfl,hi⟩
  have r := h (a := (t.face,c+w)) ⟨rfl,hi,le_rfl⟩
  exact ⟨_,_,l.2.1.le,hi,r.2.2.le,rfl⟩

namespace Good

lemma sector_home (ht : t.Good) : MT.Sector t.face t.home :=
  sector_zone ht.home ht.big.rad_pos.le

lemma sector_drive (ht : t.Good) : MT.Sector t.face t.drive :=
  sector_zone ht.drive ht.big.rad_pos.le

lemma sector_strip (ht : t.Good) {m j : ℕ} (hm : (m : ℝ) ≤ X) (hj : j ≤ m) :
    MT.Sector t.face (t.strip m j) :=
  sector_zone (ht.strip hm hj) (ht.big.rad_pos.le.trans (ht.big.breadth_lower m j))

lemma sector_anchor (ht : t.Good) {m : ℕ} (hm : (m : ℝ) ≤ X) :
    MT.Sector t.face (t.anchor m) :=
  ht.sector_strip hm (Nat.zero_le m)

end Good
end Template
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
