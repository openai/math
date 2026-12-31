module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.WeirAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.KiteAPI
public import OAI.NumberTheory.Langlands.Probe.Funding
public import OAI.NumberTheory.Langlands.Price.BrodyAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.RF
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Sonar.Checklist
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Tempo
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Clutch
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Spindle
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Undertone
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# Proving uniform toll extraction
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe Cache Lab

private lemma toll
    {C D : DGCat.{0}} [Stable C] [Stable D]
    {P : Price C.triCat} {Q : Price D.triCat} {c}
    {f g : C ⟶ D} (h : f.Toll P Q c)
    (e : ∀ v, Q.fare (f.obj v) = Q.fare (g.obj v)) :
    g.Toll P Q c := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p v hv
    rw [← Price.fare_ge, ← e, Price.fare_ge]
    exact h.sends.ge hv
  · intro p v hv
    rw [← Price.fare_low, ← e, Price.fare_low]
    exact h.sends.low hv
  · intro v
    exact (congrArg Fare.m (e v)).symm.trans_le (h.mass v)

variable [RoofLaw]
variable {M : Type} {X Y : Dial} {d : ℕ}

section
variable {ι : Type} {U : Test ι} {C : DGCat.{0}}
variable {t : Tuner X U C}

private def roll (b : U.Packet) (v) :
    (t.play b).obj v ≅ (U.atPacket C b).obj (t.glance.obj v) :=
  DMap.objComp .. ≪≫ (Strict.hArr _).app _


variable [PricingAPI] [Test.RFLaw] [Test.TariffLaw] [Stable C]

private lemma flank {P : Drum C} (r : t.Reads d P)
    {x : ℚ} {b : U.Packet} (h : t.Tuned b x) (q : t.Rod d) (v) :
    P.P.fare (((t.sonar P q).hear x).obj v) = P.P.fare ((t.play b).obj v) := by
  have e := t.tuned q x
  rw [t.hear]
  change P.P.fare ((t.play _).obj v) = _
  rw [P.P.fare_iso (roll ..),P.P.fare_iso (roll ..)]
  exact edge_fare P r.rich e.1 h.1 (e.2.trans h.2.symm) _
end

variable {k : Kite M X Y} {b : k.v.Packet} {y : ℚ}

private def first (h : k.Sync y b) (a : k.u.Packet) (v) :
    (k.x.play a).obj ((DMap.mk (k.rack.T b).src).obj v) ≅
      (k.y.play b).obj ((DMap.mk (k.rack.SAt a).src).obj v) := by
  refine (k.x.play a).h.mapIso (DMap.objMk ..) ≪≫ roll .. ≪≫
    (k.u.atPacket k.C a).h.mapIso (Row.srcIso (h.iso v)) ≪≫ ?_
  exact (k.y.play b).h.mapIso
    ((DMap.objMk (k.rack.SAt a).src v ≪≫
      Row.srcIso (postStrictEval k.rack.S v (k.u.atPacket Y.C a))).symm)


variable [PricingAPI] [KiteAPI] [Price.Brody] [Test.RFLaw] [Test.TariffLaw] [FundingAPI]

theorem WeirAPI.weir : WeirAPI where
  source d x lo := by
    obtain ⟨e,l⟩ := Sonar.toll d I x
    obtain ⟨L,m,h⟩ := Sonar.checklist d I lo
    refine ⟨L,m,fun c => ?_⟩
    obtain ⟨C,n⟩ := h (c+e)
    refine ⟨C,?_⟩
    intro M X Y k r f a g
    obtain ⟨p⟩ := r.x.rod
    obtain ⟨q⟩ := r.y.rod
    apply n (KiteAPI.wave_sound _ r.y q)
    intro y hy
    obtain ⟨b,h',t⟩ := f y hy
    apply toll (t.trans (l (KiteAPI.wave_sound _ r.x p)))
    intro v
    let P := k.drum.P
    exact (P.fare_iso (DMap.objComp ..)).trans <| (flank r.x g p _).trans <|
      (P.fare_iso (first h' a v)).trans <| (flank r.y h'.1 q _).symm.trans
        (P.fare_iso (DMap.objComp ..)).symm


  target d _ ok t x a _ h := by
    obtain ⟨C,n⟩ := Meter.uniform_toll ok (orbit d) I I (a+|(x:ℝ)-t|) h
    refine ⟨C,?_⟩
    intro M X Y k r g e f
    have sx := (KiteAPI.wave_sound _ g.x g.x.rod.some).spins
    have sy := (KiteAPI.wave_sound _ g.y g.y.rod.some).spins
    constructor
    · intro b hb
      apply n sx sy le_rfl e
      intro z w sm v
      exact (f.motion hb z w sm v).iso (Iso.refl _) (DMap.objMk (k.rack.SAt b).tgt v).symm
    · intro b hb
      apply n sx sx le_rfl e
      intro z w sm v
      exact (KiteAPI.steady g f hb z w sm v).iso (Iso.refl _) (DMap.objMk (k.rack.T b).tgt v).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
