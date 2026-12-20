module
public import OAI.NumberTheory.ShaFiniteness.Rebuild.Bin
public import OAI.NumberTheory.ShaFiniteness.Tape.Supported
public import OAI.NumberTheory.ShaFiniteness.Op.Rename

/-!
# Surviving operator stabilization
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

variable {D : Script} {T : D.R} {e : Gate →* Gate}

theorem Tape.Sp.stable_rename {S : Square D} {t : Tape S} [t.Register] {X}
    (h : t.Sp X) (he : Function.Injective e) (hg : ∀ g, t.Stable (Op.gate (e g)) X)
    (hT : T.Rat D.n) : t.Stable (Op.rename e T) X := by
  obtain ⟨s,_,hs⟩ := hT.supp
  apply h.stable_of_supported (hT.rename he) (hs.rename e)
  rintro _ ⟨g,_,rfl⟩; exact hg g

namespace FS.Bin.Respects
variable [TapeTheory] {S : FS D} {b : S.Bin}

theorem stable_rename_lo (h : b.Respects e) (hT : T.Rat D.n) :
    S.tape.Stable (Op.rename e T) b.lo :=
  b.sp_lo.stable_rename h.inj h.stable_lo hT

theorem stable_rename_hi (h : b.Respects e) (hT : T.Rat D.n) :
    S.tape.Stable (Op.rename e T) b.hi :=
  b.sp_hi.stable_rename h.inj h.stable_hi hT

theorem stable_rename (h : b.Respects e) (hT : T.Rat D.n) :
    b.H.On (S.tape.Stable (Op.rename e T)) :=
  fun m hm => (b.sp m hm).stable_rename h.inj (fun g => h.stable g m hm) hT

end FS.Bin.Respects
end OAI.NumberTheory.ShaFiniteness
