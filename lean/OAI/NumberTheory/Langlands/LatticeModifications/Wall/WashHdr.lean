module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hdr.Seam.SeamHdr
import OAI.NumberTheory.Langlands.ZeroCycle

/-!
# A price seam criterion
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory

variable {R : Roster} {S : Shape R}

namespace Shape

/-- Line realizing the price at a panel: determinant of the low block
for a leg; determinant of the high block on an auxiliary panel. -/
def widthLine (S : Shape R) : S.Panel → ELine (S.gd 1)
  | ⟨i, .inl j⟩ =>
    (S.pane i (.inl j) (((S.profile i).step (.inl j)).factor)).low.line
  | ⟨i, .inr j⟩ => S.panelLine ⟨i,.inr j⟩

lemma widthPart_line (S : Shape R) (j : S.Panel) :
    S.widthPart j = EPicR.cls (S.widthLine j) := by
  rcases j with ⟨i,j|j⟩
  · exact (S.pane_low_clsR ..).symm
  · rfl

end Shape

lemma Special.hrz_line {O : Layer S} (X : Special O) (h : (1 : ℕ∞) ≤ O.level) (w) :
    X.hrz w = ∑ j, w j • EPicR.pull (X.lowMap h) (EPicR.cls (S.widthLine j)) := by
  rw [X.hrz_eq h,S.widthPrice_eq]
  simp only [Shape.widthPart_line,map_sum,map_smul]

namespace Shape.Rattle

variable {A : Ordnance S} {r : S.Rattle}

def Hdr.ofDyes (r : S.Rattle) (m : A.Heat)
    (d : S.Panel → VDivR m.M.param) : r.Hdr A where
  toHeat := m
  dye := show (S.Panel → ℝ) →ₗ[ℝ] VDivR m.M.param from {
    toFun := fun w => ∑ j, w j • d j
    map_add' _ _ := by simp [add_smul,Finset.sum_add_distrib]
    map_smul' _ _ := by simp [mul_smul,Finset.smul_sum]
  }

namespace Hdr

variable (m : A.Heat) (d : S.Panel → VDivR m.M.param)

lemma dye_ofDyes (w) : (ofDyes r m d).dye w = ∑ j, w j • d j := rfl

lemma quiet_ofDyes
    (hd : ∀ j, d j = 0 ∨
      ∃ i a, ∃ (h : (r.tip i).info = some a), j = r.left h ∨ j = r.right h)
    {w} (hw : r.Unheated w) : (ofDyes r m d).dye w = 0 := by
  change (∑ j, w j • d j) = 0
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases hd j with h|⟨i,a,h,rfl|rfl⟩
  · rw [h,smul_zero]
  · rw [(hw i h).1,zero_smul]
  · rw [(hw i h).2,zero_smul]


variable {O : Layer S} {M : Model O A.T}
variable {P : Layer r.dst} {T : Trait r.dst} {N : Model P T}
variable {U : Space R.k} {f : U ⟶ M.special.space} {g : U ⟶ N.special.space}

lemma seam_ofDyes
    (a : M.Map m.M)
    (G : GD.Map (M.special.gd.restrict f) N.special.gd g)
    (ho : (1:ℕ∞) ≤ O.level)
    (hp : (1 : ℕ∞) ≤ P.level)
    (e : ∀ j,
      EPicR.pull (M.special.gd.restrictMap f)
        (EPicR.pull a.special.gdMap (m.M.cl (d j))) =
      EPicR.pull G
          (EPicR.pull (N.special.lowMap hp) (EPicR.cls (r.dst.widthLine (r.perm j)))) -
        EPicR.pull (M.special.gd.restrictMap f)
          (EPicR.pull (M.special.lowMap ho) (EPicR.cls (S.widthLine j)))) :
    (ofDyes r m d).Seam a G := by
  intro w
  change EPicR.pull (M.special.gd.restrictMap f)
    (EPicR.pull a.special.gdMap
      (m.M.special.hrz w + m.M.cl (∑ j, w j • d j))) =
        EPicR.pull G (N.special.hrz (w ∘ r.perm.symm))
  rw [map_add,a.special.pull_hrz le_rfl,Special.hrz_line _ ho,
    Special.hrz_line _ hp,map_add]
  simp only [map_sum,map_smul,e,smul_sub,Finset.sum_sub_distrib]
  rw [add_sub_cancel]
  exact Fintype.sum_equiv r.perm _ _ (fun j => by simp)

end Hdr
end Shape.Rattle
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
