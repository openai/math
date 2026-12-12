module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchCompat
import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeCross

/-! # Naturality of archimedean realizations -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate
open Cell

theorem ArchTheory.assemblyStep [FrameMixed] [EmptyNatural] [ForgetToQ] :
    ArchTheory where
  hod_natural x := {
    along _ f h a b := (Frames.mhs_along f h a b).comm x
    shift _ h a b := (Frames.mhs_shift h a b).comm x
    cross _ h a b c := by
      have e := (Frames.mhs_cross h (fun hx hy => crossB_mem_F h hx hy) a b c).comm x
      rw [Groups.MHS.tens_action] at e
      exact e
  }

end OAI.NumberTheory.Transcendence.MumfordTate
