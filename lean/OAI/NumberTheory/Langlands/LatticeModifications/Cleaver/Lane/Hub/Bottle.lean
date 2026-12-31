module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Cask
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Links
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Spark
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Hub.Axle
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.CrateRuns
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Verify
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-! # Bottle a unary payment for the joint base -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Wall.Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}


namespace Hub

open LongBridge
variable [Serre.Available.{0}]
variable {H : Hedge M} {g : Gear d} {o : Office M (active x y j).P.Yaw}
variable {A : Mint (till (baseClock x y j) o.lamp)} (h : Hub w x y c j H g (o.reader (baseClock x y j)) A)
variable {z : Cellar x y o.lamp} [CastLaw]
variable (m : Cask w x y c j d o z)

include h in
theorem valuable (pad : 0 ≤ (active x y j).edict.st.pad) (a : TripLog w x y c j d) :
    Valuable (active x y j).edict.st (active x y j).edict.head (localSheet a) := by
  obtain ⟨_,s⟩ := h.stock
  exact (s.lit (x := h.point a) (p := live a) (h.sunlit a)).valuable pad s.basic.heading

namespace Cask

include h m in
theorem rules (a : TripLog w x y c j d) :
    o.Rules (active x y j).edict.st (localSheet a) :=
  m.laws.rules (h.valuable m.pad a)

include h m in
theorem gleams (a : TripLog w x y c j d) :
    Gleams (cellarAt o a) (baseClock x y j) (localSheet a).box :=
  (m.rules h a).good

@[expose] def coin (a : TripLog w x y c j d) :
    (o.reader (baseClock x y j)).obj (localSheet a) ≅ (z.base (baseClock x y j)).obj (packet a) :=
  (m.flint a).coin (m.gleams h a) (m.glow a)
variable (a b : TripLog w x y c j d)

include m in
theorem local_earns (e : h.Move a b) {f}
    (v : (active x y j).edict.program.Go false (live a).val (live b).val f) :
    (cellarAt o a).Earns (cellarAt o b) (baseClock x y j) ((hops e f).tape o.mask) := by
  obtain ⟨_,s⟩ := h.stock
  exact ((m.rules h a).pass_false_iff (m.rules h b) _).mp
    (rides m.laws.valid.toAdmits (m.laws.reads m.pad s.basic.heading) e v)

theorem deposit (u : a ⟶ b) (σ : SeedRun a b) (f k) (e : h.Move a b)
    (v : (active x y j).edict.program.Go false (live a).val (live b).val f)
    (t : MX.Same H.st.U k (g.move u.s.x))
    (r : e.shoot = relay a.s b.s σ.shoot (g.move u.s.x)) :
    (z (packet a)).Earns (z (packet b)) (baseClock x y j) (invoice a b σ f k) ∧
    Links (m.coin h a) (m.coin h b)
      ((o.reader (baseClock x y j)).map (localSheet a) (localSheet b) (hops e f))
      ((z.base (baseClock x y j)).map (invoice a b σ f k)) := by
  refine spark (m.gleams h a) (m.gleams h b) (m.glow a) (m.glow b)
    (m.flint a) (m.flint b) (m.local_earns h a b e v) ?_
  obtain ⟨_,s⟩ := h.stock
  rw [← m.mask]
  change Tape.Same _ _ ((pick a b e.shoot f).seq _)
  rw [r, ← show H.st.U = (baseClock x y j) from congrArg Station.U s.station]
  exact crate_canonical _ _ _ _ _ _ t (h.charge.ok.uses _)

include m in
omit [CastLaw] in
theorem zero :
    (z.base (baseClock x y j)).map (x := packet a) (y := packet b) (fun _ => 0) = 0 :=
  flashes_zero (m.glow a) (m.glow b)

@[expose] def wheel : h.Wheel (z.base (baseClock x y j)) where
  zero := m.zero
  coin := m.coin h
  square a b u σ f k e v _ t r := (m.deposit h a b u σ f k e v.1 t r).2

end Hub.Cask
end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
