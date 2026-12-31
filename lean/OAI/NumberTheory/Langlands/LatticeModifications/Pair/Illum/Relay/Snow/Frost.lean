module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Relay.Snow
import OAI.NumberTheory.Langlands.Reassemble

/-! On a snow day -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Emission Supply PIT
variable {I : Type} [Serre.Available.{0}] {f : Starlight} {U : UFrame I}

namespace Relay
variable (r : Relay f U)
variable [Db.Law] [BUP.Law] [U.CI]
variable [Forge.DialLaw] [DayLaw] [MovieLaw] [Gear.Gels]
    [TakeLaw] [CanvasLaw] [CastLaw] [PackLaw] [BareLaw]

namespace Snow
variable {r} (s : r.Snow)

lemma frozen (bf : f.Bright) (i : s.play.s.Eye) :
    Iceblink.Cured s.play.k s.play.l s.play.op s.curedPlay.fade.showtime
      r.accelerate rfl s.post i := by
  obtain ⟨h,k,v,⟨j⟩⟩ := s.depart bf i
  obtain ⟨p,x,w,g⟩ := TakeLaw.echo r.slow s.play.a s.left s.one
    s.play.e s.play.l i (s.play.white i) h
  refine ⟨k,p.splice s.fee j,v,?_,?_⟩
  · obtain ⟨rct⟩ := receipt _ _ _ _ v
    have w := PlayData.reassemble U _ (fun _ => s.play.a.ready.tails)
    exact rct.receives w
  · let a := s.curedPlay
    have good := raise s.play.e.toEcho f.regionSeed a.fade (s.play.setup.eye i)
      (k.ac.seq (f.vault U).H0) s.truss.E s.delta a.e.bank a.script a.sound
      (s.left.focus.Γ _) p.flash j.flash x w (fun u => g (fun t => u t.1 t.2))
    have t := (flash_splice s.fee p j)
    have done : Raised s.play.e.toEcho f.regionSeed a.fade (s.play.setup.eye i)
        (k.ac.seq (f.vault U).H0) (p.splice s.fee j).flash := by
      rw [t]
      exact good
    exact done

end Snow
end Relay

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
