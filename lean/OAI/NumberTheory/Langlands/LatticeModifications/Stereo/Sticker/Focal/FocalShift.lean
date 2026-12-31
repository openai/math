module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Focus
public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery

/-!
# Carrying a sticker through years
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Supply PIT Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {m : S.Records} {n : T.Records}

theorem Sticker.Focal.byTray {F : Face} {t : Sticker I}
    (l : t.Focal (m.station U F)) (r : V.Reindex U)
    (e : ∀ᶠ j in V.f, (m (r j)).tray = (n j).tray) :
    (t.reindex r).Focal (n.station V F) := by
  have k : ∀ᶠ j in V.f, (m.station U F).K (r j) = (n.station V F).K j :=
    e.mono fun _ h => congrArg Tray.kit h
  have sp : RoleSpare V (t.reindex r).bag := by
    obtain ⟨f, hf, h⟩ := l.roleSpare
    exact ⟨_, hf, r.tendsto.eventually h⟩
  refine {
    white := l.white
    width := {
      supports := l.width.supports
      current := r.tendsto.eventually l.width.current
      le := r.tendsto.eventually l.width.le
      upper := fun c ε h => r.tendsto.eventually (l.width.upper c ε h)
    }
    allowed := { valid := ?_, fits := r.tendsto.eventually l.allowed.fits }
    marked := ?_
    gate := r.tendsto.eventually l.gate
    trim := sp
    plain := r.tendsto.eventually l.plain
    forMark := r.tendsto.eventually l.forMark
    strip := r.tendsto.eventually l.strip
    roleSpare := sp
    same := r.tendsto.eventually l.same
  }
  · filter_upwards [k, r.tendsto.eventually l.allowed.valid] with j h a
    rw [← h]
    exact a
  · filter_upwards [k, r.tendsto.eventually l.marked] with j h a
    rw [← h]
    exact a

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
