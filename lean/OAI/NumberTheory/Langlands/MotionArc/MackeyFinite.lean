module

public import OAI.NumberTheory.Langlands.MotionArc.Mackey
public import OAI.NumberTheory.Langlands.LocalArc.CorrectFinite
public import OAI.NumberTheory.Langlands.PlacesFiber

/-!
# Local Mackey at finite places
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace MotionArc

open RepresentationTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [FullLocalBasic K] [FullLocalMoveFinite K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  (a : MotionArc K ι ι')
  {v : FinPlace F} (P : Prolong K ι v)
  (Q : ∀ w : v.Fiber a.f.base, Prolong K ι' w.1)
  (b : ∀ w, LocalArc P (Q w)) (h : ∀ w, (b w).a.f.base = a.f.base)

theorem mackey_locFin_strict (hb : ∀ w, (b w).StrictFinite) :
    MackeyCondition a.map.toMonoidHom P.locFin.toMonoidHom
      (fun w => (Q w).locFin.toMonoidHom) (fun w => (b w).mapFin.toMonoidHom)
      (fun w => (b w).rep a (h w)) := by
  refine a.mackey_of_presentations P Q ?_ ?_ b h _ _ _ P.range_locFin
    (fun w => (hb w).locFin_mapFin) (fun w x => ((b w).mem_range_mapFin x).mpr)
  · exact fun _ _ e => Subtype.ext (Place.finite.inj e)
  · rintro (_|_) e
    · exact ⟨⟨_,Place.finite.inj e⟩,rfl⟩
    · cases e


include h in
theorem mackey_locFin :
    ∃ r, MackeyCondition a.map.toMonoidHom P.locFin.toMonoidHom
      (fun w => (Q w).locFin.toMonoidHom) (fun w => (b w).mapFin.toMonoidHom) r := by
  choose c hc hf hg hm using fun w => (b w).exists_strictFinite
  have he (w) : (c w).a.f.base = a.f.base := by rw [hf, h]
  have em (w) : (b w).mapFin = (c w).mapFin := by unfold LocalArc.mapFin; rw [hm]
  simp only [em]
  exact ⟨_, a.mackey_locFin_strict P Q c he hc⟩

theorem restrict_locFin {w : FinPlace E} (R : Prolong K ι' w) (c : LocalArc P R)
    (hc : c.a.f.base = a.f.base) :
    ∃ r, ∀ x, P.locFin (c.mapFin x) * r = r * a.map (R.locFin x) := by
  obtain ⟨d,hd,hf,-,hm⟩ := c.exists_strictFinite
  have he : d.a.f.base = a.f.base := by rw [hf, hc]
  have em : c.mapFin = d.mapFin := by unfold LocalArc.mapFin; rw [hm]
  exact ⟨d.rep a he, fun x => by rw [em, hd.locFin_mapFin, LocalArc.rep_mul_map]⟩
