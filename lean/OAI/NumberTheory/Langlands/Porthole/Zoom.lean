module

public import OAI.NumberTheory.Langlands.WireSys.Pull
public import OAI.NumberTheory.Langlands.Porthole.Display.DisplayPull
public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Engrave
import OAI.NumberTheory.Langlands.BiAF.BiPre
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Zoomed active wires
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Porthole

open CategoryTheory.Langlands LatticeModifications

open scoped Ac

open Law Mor

variable {N D : Ac.{0}} [Tensor N] [Abel D] [Measured D] {q : AF N D} (p : Porthole q)
variable (z : p.active.Zoom p.rank)

private def zoomDisplay (cov : EpiGenerates q) : p.Display z.act.toBiAF where
  exact Y := (z.scales Y).exact
  into := z.zip.move
  nat := z.zip.natural
  image Y X s := by
    obtain ⟨Z,f,hf⟩ := cov s.obj
    let g := f ≫ₐ s.incl
    have eg : g.push ⊤ = s := by rw [push_top, show g = f ≫ₐ s.incl from rfl, hf.range_seq, Sb.range_incl]
    let F := z.act.right Y
    have e : (F.map g).range = F.sub s := by
      rw [show g = f ≫ₐ s.incl from rfl, F.map_seq,
        ((z.scales Y).exact.map_epic hf).range_seq]
      rfl
    change (z.zip.move X Y).hom.push (F.sub s) = p.ten.cylSb Y s
    erw [← e, ← range_seq, z.wr, (z.zip.move Z Y).hom_epic.range_seq]
    calc
      _ = (p.ten.active.wr g Y).push (p.ten.cylSb Y ⊤) := by
        rw [show p.ten.cylSb Y (⊤ : Sb (q Z)) = ⊤ from p.ten.cyl_top _, push_top]
      _ = _ := by rw [← p.ten.cyl_push, eg]

variable [PortCriterion] [ModelAPI] [RankGenerationAPI] [ZoomKit]
variable {M : Ac.{0}} [Tensor M] [Abel M] [Measured M] [TensorMeasured M]

theorem audible_of_rote (k : TFun M N) (h : p.active.Rote k)
    (cov : EpiGenerates q) (w : p.W = 1) : (p.sys.pull k).Audible := by
  obtain ⟨z⟩ := ZoomKit.exists_zoom p.active p.rank cov
    (fun X => div_nonneg ((len D).nonneg _) p.pos.le) p.rk_wr
  apply ((zoomDisplay p z cov).pull k).audible w
  refine Ocarina.engrave q (z.act.restrict k) ?_ cov ?_ ?_
  · show (z.act.toBiAF.pre (AF.id _) k.toAF).RightScaling
    intro Y
    rw [BiAF.pre_right]
    exact ⟨_, z.scales (k Y)⟩
  · exact fun X y => ⟨_, ⟨(z.zip.move X (k y)).symm⟩⟩
  · intro X n g
    have a := h n g
    simp only [Active.trial_rk k z] at a
    exact a

end OAI.NumberTheory.Langlands.Porthole
