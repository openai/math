module

public import OAI.NumberTheory.Langlands.CutWindow
public import OAI.NumberTheory.Langlands.CutMapMore
public import OAI.NumberTheory.Langlands.RankPP.Window.WindowRestr
public import OAI.NumberTheory.Langlands.RankPP.Window.WindowRescale
import OAI.NumberTheory.Langlands.RankPP.Window.Compat.CompatBasic

/-! Transporting observations on cuts. -/

public section

namespace OAI.NumberTheory.Langlands.RankPP.Window
open ArithmeticIntersections.Packet

section
variable {G : Type} [Ring G] [PartialOrder G] {S T : RankPP Mat G}
    {U : S.Window} {V : T.Window} {f : S.Hom T}

theorem map_cut (F : U.dst.Hom V.dst)
    (h : ∀ {a} (p : S.pred a), F (U.sp p) = V.sp (f p)) (X : Cut S) :
    (U.cut X).map F = V.cut (X.map f) := by
  obtain ⟨_,_,_,rfl⟩ := X.exists_place
  simp [h]

theorem map_interval (F : U.dst.Hom V.dst)
    (h : ∀ {a} (p : S.pred a), F (U.sp p) = V.sp (f p)) (I : Ivl S) :
    (U.interval I).map F = V.interval (I.map f) :=
  Ivl.ext (map_cut F h _) (map_cut F h _)

namespace Compat
variable (h : U.Compat V f)
include h

theorem cuts : ∃ F : U.dst.Hom V.dst, F.Injective ∧
    (∀ X : Cut U.dst, (X.map F).rk = X.rk) ∧
    (∀ X : Cut S, (U.cut X).map F = V.cut (X.map f)) ∧
    (∀ I : Ivl S, (U.interval I).map F = V.interval (I.map f)) := by
  obtain ⟨F,L,H⟩ := h
  exact ⟨F, injective_of_rk_map L Function.injective_id,
    Cut.rk_map_of (φ := _root_.id) L, map_cut F H, map_interval F H⟩

theorem cut_le (X Y : Cut S) :
    V.cut (X.map f) ≤ V.cut (Y.map f) ↔ U.cut X ≤ U.cut Y := by
  obtain ⟨_,i,_,m,_⟩ := h.cuts
  rw [← m, ← m, i.cut_le_iff]

theorem regular_map (R : Cut S) :
    V.Regular (R.map f) ↔ U.Regular R := by
  obtain ⟨_,i,_,m,_⟩ := h.cuts
  rw [Obs.Regular, ← m, ← Cut.map_dom, ← Cut.map_dom, ← m, i.cut_inj.eq_iff]
  rfl

theorem cutGap (X Y : Cut S) :
    V.cutGap (X.map f) (Y.map f) = U.cutGap X Y := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := X.exists_joint Y
  simp [cutGap_place, h.gap]

theorem cutBonus (X Y : Cut S) :
    V.cutBonus (X.map f) (Y.map f) = U.cutBonus X Y := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := X.exists_joint Y
  simp [cutBonus_place, h.bonus]

end Compat

variable (V f) (hf : ∀ {a} (p : S.pred a), T.len (f p) = S.len p)

@[simp] theorem restr_cut (X : Cut S) :
    (V.restr f hf).cut X = V.cut (X.map f) := by
  obtain ⟨_,_,_,rfl⟩ := X.exists_place
  simp

@[simp] theorem restr_interval (I : Ivl S) :
    (V.restr f hf).interval I = V.interval (I.map f) :=
  Ivl.ext (restr_cut ..) (restr_cut ..)

@[simp] theorem restr_cutGap (X Y : Cut S) :
    (V.restr f hf).cutGap X Y = V.cutGap (X.map f) (Y.map f) :=
  ((V.restr_compat f hf).cutGap X Y).symm

@[simp] theorem restr_cutBonus (X Y : Cut S) :
    (V.restr f hf).cutBonus X Y = V.cutBonus (X.map f) (Y.map f) :=
  ((V.restr_compat f hf).cutBonus X Y).symm

end

variable {S : RankPP Mat ℝ} (W : S.Window) (r : ℝ) (hr : 0 < r)

@[simp] theorem rk_rescaleMap (X : Cut W.dst) :
    (X.map (W.rescaleMap r hr)).rk = r * X.rk :=
  Cut.rk_map_of (φ := (r * ·)) (W.len_rescaleMap r hr) X

theorem injective_rescaleMap : (W.rescaleMap r hr).Injective :=
  injective_of_rk_map (φ := (r * ·)) (W.len_rescaleMap r hr)
    (fun _ _ => mul_left_cancel₀ hr.ne')

theorem cut_rescale (X : Cut S) :
    (W.rescale r hr).cut X = (W.cut X).map (W.rescaleMap r hr) := by
  obtain ⟨_,_,_,rfl⟩ := X.exists_place
  simp [sp_rescale]

theorem interval_rescale (I : Ivl S) :
    (W.rescale r hr).interval I = (W.interval I).map (W.rescaleMap r hr) :=
  Ivl.ext (cut_rescale ..) (cut_rescale ..)

@[simp] theorem cut_rescale_le (X Y : Cut S) :
    (W.rescale r hr).cut X ≤ (W.rescale r hr).cut Y ↔ W.cut X ≤ W.cut Y := by
  rw [cut_rescale, cut_rescale, (W.injective_rescaleMap r hr).cut_le_iff]

@[simp] theorem regular_rescale (R : Cut S) :
    (W.rescale r hr).Regular R ↔ W.Regular R := by
  rw [Obs.Regular, cut_rescale, cut_rescale, ← Cut.map_dom,
    (W.injective_rescaleMap r hr).cut_inj.eq_iff]
  rfl

@[simp] theorem cutGap_rescale (X Y : Cut S) :
    (W.rescale r hr).cutGap X Y = r * W.cutGap X Y := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := X.exists_joint Y
  simp [cutGap_place]

@[simp] theorem cutBonus_rescale (X Y : Cut S) :
    (W.rescale r hr).cutBonus X Y = r * W.cutBonus X Y := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := X.exists_joint Y
  simp [cutBonus_place]

end OAI.NumberTheory.Langlands.RankPP.Window
