module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Vision
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Boiler
import OAI.NumberTheory.Langlands.ProbWindow
import OAI.NumberTheory.Langlands.GradingGrades

/-!
# Firing via one path

Plain graphs are read through a single macro pole system.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Vision

open Langlands
open Langlands.EN Sight Langlands.BTProb Patchbay

variable [Env] [SortTheorem] [UltraResults] [CutRepAPI] [PatchTheorem] [PigmentTheorem]
  {r : Run} {b : Bay r} {A : r.Patrol}
  (v : b.Vision A) (s : b.Routing A.passive)

theorem furnace (api : BoilerAPI) : (v.story s).Furnace := by
  intro u
  let t := v.t u
  let H := v.head u
  let ρ := t.rails b.Mark v.path
  let P := s.L.plain
  have stripe (z) : t.scalarPath b.Mark v.path
      (((v.story s).vol u).binder.stripe z) = t.hue z :=
    t.scalarPath_stripe b.Mark v.path z
  apply api.firing (S := t.patchbay.S) (wire := t.Y.tgt)
  exact {
    axis := t.axis false
    incl := ρ.incl
    proj := ρ.proj
    total := ρ.total_projectors
    scalar := t.scalarPath b.Mark v.path
    watch := t.watch b.Mark v.path
    entry p i j := by rw [t.watch_eq]; exact ρ.actor_entry ..
    nil h := by rw [stripe]; exact t.pigment.nil h
    teich h hz u := by rw [stripe]; exact t.pigment.teich h hz u
    Y := H.Y
    screen := H.screen
    guard := H.guard
    sm := H.sm
    copy L f := P.copyFlag _ (H.L.winFlag L f)
    zero L := by rw [H.L.winFlag_zero]; exact P.copyFlag_zero _
    isometry L := (P.isometry_copyFlag _).comp (H.L.isometry_winFlag L)
    vertical L := by
      rw [H.L.winFlag_smth_zero H.sm]
      let w := (Spool.mk u L).width
      change P.copyFlag w (dilate L (A.passive.vertical w)) = _
      rw [(P.isometry_copyFlag _).dilate (P.copyFlag_zero _), P.copyFlag_vertical]
    read L θ p h _ := by
      apply Eq.trans _ (v.plain s ⟨u, L⟩ θ .pos p h).symm
      rw [sees, Head.book_pt]
      rfl
    norm L θ := (v.regular s ⟨u, L⟩).norm θ
    level L θ _ h := (v.sound s).level ⟨u, L⟩ θ h }

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Vision
