module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.FurnaceAPI.FurnaceAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Mechanics
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SlopeAPI.Slope
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Pressure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Matching

/-!
# Pressure and mismatch laws
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
open ArithmeticIntersections

public theorem laws [Seat.SlopeAPI]
    (M : ∀ {R : Arith} [R.Ambient] [R.Full] [R.Trimmed]
      {K : Sky} {k : Seat R K}, k.Valid → k.t.uses = Set.univ →
      ∀ C : R.Bundle, C.Neutral → C.rank = 1 → Mechanics k C) :
    FurnaceAPI where
  pressure {R} _ _ _ {K S k b F D} hk hu _ hs hl hi hd hg he := by
    have hdata : FurnaceData D :=
      ⟨fun A => M hk hu _ (b.r.neutral A) (b.r.rank_tile A),hd,hs,hi⟩
    have burn {L : Shape K} (ha : L.Active) {A}
        (x : (F.slot L).Cut A) (ε : ℝ) (hε : F.fuel x ≤ ε) :
        Burn D x ε := by
      refine ⟨hdata,he,?_,ha,hε⟩
      intro s X hr w hw v hv
      have hn : (b.r.tile A).Neutral := b.r.neutral A
      simpa only [Side.moment_form,b.r.rank_tile,mul_one] using
        Seat.SlopeAPI.bound hk hn ((s.mass_nonneg _).trans hw.le) (s.jordan_form _ hr.1) hv
    refine ⟨{ hi with pay_reply := ?_, matching := ?_ }, ⟨?_⟩⟩
    · intro L ha A x ε hε X hr ha'
      exact (burn ha x ε hε).pay_reply hr ha'
    · intro L ha A x ε hε ι _ d X Y hd hr ha' hr' ha'' u v hu hv huv
      exact (burn ha x ε hε).matching hl (hg _) hd hr ha' hr' ha'' hu hv huv
    · intro L ha A x ε hε X hf hr ha' hx ι _ d hd κ _ Y m hyr hy
      have h := burn ha x ε hε
      have t := h.trial hu hg hf hr ha' hx hd m hyr hy
      exact ⟨fun _ => h.pressure t, h.self t⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
