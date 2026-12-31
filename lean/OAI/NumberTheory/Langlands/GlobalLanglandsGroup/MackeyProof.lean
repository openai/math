module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Genuine
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
public import OAI.NumberTheory.Langlands.MoveFinite
public import OAI.NumberTheory.Langlands.MoveArch
import OAI.NumberTheory.Langlands.MackeyWeil
import OAI.NumberTheory.Langlands.LocalArcExists

/-! Local Mackey input `loc:mackey` for functoriality, with arbitrary representatives. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [FullLocal K] [FullLocalBasic K] [GenuineWeil K]
  [FullLocalMoveFinite K] [FullLocalMoveArch K]

theorem locMackey : LocMackey K where
  fin {F E} _ _ _ _ {ι ι'} a v {I} w hi hs l hc h := by
    let P := Prolong.std K ι v
    let Q i := Prolong.std K ι' (w i)
    choose b hbs hbf hbg using show ∀ i, ∃ b : LocalArc P (Q i),
        b.StrictFinite ∧ b.a.f.base = a.f.base ∧ b.g = l i from by
      intro i
      obtain ⟨c, hf, hg⟩ := LocalArc.exists_base P (Q i) a.f.base (l i) (hc i) (h i)
      obtain ⟨b, hb, ef, eg, -⟩ := c.exists_strictFinite
      exact ⟨b, hb, by rw [ef, hf], eg.trans hg⟩
    obtain rfl : l = _ := funext (fun i ↦ (hbg i).symm)
    refine ⟨_, a.mackey_of_presentations P Q ?_ ?_ b hbf _ _ _
      P.range_genuineLocFin
      (fun i x ↦ (hbs i).genuine x)
      (fun i x ↦ ((b i).mem_range_weilFin x).mpr)⟩
    · exact fun _ _ e ↦ hi (Place.finite.inj e)
    · rintro (u | u) e
      · obtain ⟨i, rfl⟩ := (hs u).mp (Place.finite.inj e)
        exact ⟨i, rfl⟩
      · cases e
  inf {F E} _ _ _ _ {ι ι'} a v {I} w hi hs l hc h := by
    let P := Prolong.std K ι v
    let Q i := Prolong.std K ι' (w i)
    choose b hbs hbf hbg using show ∀ i, ∃ b : LocalArc P (Q i),
        b.StrictArch ∧ b.a.f.base = a.f.base ∧ b.g = l i from by
      intro i
      obtain ⟨c, hf, hg⟩ := LocalArc.exists_base P (Q i) a.f.base (l i) (hc i) (h i)
      obtain ⟨b, hb, ef, eg⟩ := c.exists_strictArch
      exact ⟨b, hb, by rw [ef, hf], eg.trans hg⟩
    obtain rfl : l = _ := funext (fun i ↦ (hbg i).symm)
    refine ⟨_, a.mackey_of_presentations P Q ?_ ?_ b hbf _ _ _
      P.range_locInf
      (fun i x ↦ (hbs i x).symm)
      (fun i x ↦ ((hbs i).mem_range x).mpr)⟩
    · exact fun _ _ e ↦ hi (Place.infinite.inj e)
    · rintro (u | u) e
      · cases e
      · obtain ⟨i, rfl⟩ := (hs u).mp (Place.infinite.inj e)
        exact ⟨i, rfl⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
