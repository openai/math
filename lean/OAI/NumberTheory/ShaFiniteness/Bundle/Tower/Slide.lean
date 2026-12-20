module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Window

/-! Window motion and suffix identification. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

theorem Reads.roll {X : H.Obj} {P} (h : T.Reads X P) (s) :
    T.Reads (M.twist (-s) X) (fun x z => P (T.roll s x) z) := by
  apply Reads.cofinal
  intro a
  obtain ⟨d,hd⟩ := (h (a+s)).exists
  obtain ⟨b,rfl⟩ : ∃ b, b+s=d := ⟨_,sub_add_cancel d s⟩
  obtain ⟨U,u⟩ := hd
  let Y := M.twist (-s) X
  have k : M.Semi s Y X (fun x => x) := by simpa using! M.pull (-s) X
  have g := ((T.semi_slide s a b).pre (IsHom.fst _ Y)).prod
    (k.pre (IsHom.snd _ _))
  have c : (T.bar a b ×ₒ Y).IsCut (fun p => (T.slide s a b p.1, p.2) ∈ U) :=
    Motion.twist_cut.mp (U.isCut.comp (Motion.as_src.mp g))
  refine ⟨a,le_rfl,b,c.cut, fun x z => ?_⟩
  change (_,z) ∈ U ↔ _
  rw [T.slide_see,u]

namespace Lat

theorem Pane.iso_ex {L K : T.Lat} (P : L.Pane K) :
    ∃ f : L.window K ≅ₒ P.obj, ∀ x, f (L.cls K x) = P.q x := by
  obtain ⟨f,h⟩ : ∃ f : L.window K ⟶ₒ P.obj, ∀ x, f (L.cls K x) = P.q x :=
    (L.pane K).map_ex P T.id (fun _ k => k) (fun _ k => k)

  refine ⟨⟨f, ?_, ?_⟩, h⟩
  · intro x y e
    obtain ⟨z,hz⟩ := L.cls_surj K (x-y)
    rw [← sub_eq_zero, ← hz, cls_eq_zero, ← P.ker, ← h, hz, map_sub, e, sub_self]
  · intro z
    obtain ⟨x,rfl⟩ := P.surj z
    exact ⟨_, h x⟩

def Pane.iso {L K : T.Lat} (P : L.Pane K) : L.window K ≅ₒ P.obj :=
  P.iso_ex.choose

@[simp] theorem Pane.iso_cls {L K : T.Lat} (P : L.Pane K) (x) :
    P.iso (L.cls K x) = P.q x := P.iso_ex.choose_spec x

def rollPane (L K : T.Lat) (s : ℝ) : L.Pane K where
  obj := M.twist (-s) ((L.down s).window (K.down s))
  q :=
    let r : L.sg →+ (L.down s).sg :=
      ((T.roll s).toAddMonoidHom.comp L.sg.subtype).codRestrict _
        (fun x => roll_mem_down.mpr x.property)
    ((L.down s).cls (K.down s)).comp r
  surj := by
    intro z
    obtain ⟨⟨x,hx⟩,e⟩ := (L.down s).cls_surj (K.down s) z
    obtain ⟨y,hy,rfl⟩ := mem_down.mp hx
    exact ⟨⟨y,hy⟩,e⟩
  ker x := ((L.down s).cls_eq_zero (K.down s) _).trans roll_mem_down
  reads := (((L.down s).reads_cls (K.down s)).roll s).congr fun _ _ =>
    ⟨fun ⟨h,e⟩ => ⟨roll_mem_down.mp h,e⟩, fun ⟨h,e⟩ => ⟨roll_mem_down.mpr h,e⟩⟩


def rollWin (L K : T.Lat) (s) :
    L.window K ≃+ (L.down s).window (K.down s) :=
  (L.rollPane K s).iso.toEquiv

@[simp] theorem rollWin_cls (L K : T.Lat) (s) (x) :
    L.rollWin K s (L.cls K x) =
      (L.down s).cls (K.down s) ⟨_,roll_mem_down.mpr x.property⟩ :=
  (L.rollPane K s).iso_cls x

theorem semi_rollWin (L K : T.Lat) (s) :
    M.Semi s (L.window K) ((L.down s).window (K.down s)) (L.rollWin K s) :=
  Motion.as_tgt.mpr (L.rollPane K s).iso.hom.isHom

@[simp] theorem vol_window_down (L K : T.Lat) (s) :
    ((L.down s).window (K.down s)).vol = (L.window K).vol :=
  ((L.semi_rollWin K s).vol_eq (L.rollWin K s).bijective).symm

end Lat

def tailPane (T : Tower M) (a b) : (T.tail a).Pane (T.tail b) :=
  ⟨T.bar a b, T.see a b, T.surj a b, fun x => T.see_eq_zero x, Reads.see a b⟩

def tailIso (T : Tower M) (a b) : (T.tail a).window (T.tail b) ≅ₒ T.bar a b :=
  (T.tailPane a b).iso

@[simp] theorem tailIso_cls (a b) (x) :
    T.tailIso a b ((T.tail a).cls (T.tail b) x) = T.see a b x :=
  (T.tailPane a b).iso_cls x

end OAI.NumberTheory.ShaFiniteness.Tower
