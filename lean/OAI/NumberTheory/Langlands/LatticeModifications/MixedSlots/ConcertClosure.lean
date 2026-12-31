module

public import OAI.NumberTheory.Langlands.Wires.MatMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
public import OAI.NumberTheory.Langlands.LatticeModifications.StageAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore
import OAI.NumberTheory.Langlands.LatticeModifications.Spine
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Seats

/-!
# Concert availability like SessionClosure; also keep fleet Runs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F}

open ArithmeticIntersections Arith

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]

def Concert {B : Base} [B.R.Full] [SlopeTensor B.R]
    {K : LabelKit} {R : RateAtlas K} {P : PlaceTower} (f : Festival B P R) : Prop :=
  ∀ p : Nat.Primes, ∃ cen : (B.prime p).Central, letI := cen
    Nonempty (Encore (B.prime p)) ∧ (f.fleet p).SweepLaw.{0} ∧ (f.fleet p).Runs

private lemma at_gate (W : Vestibule S) [W.B.Valid] (h : W.f.Headliner) :
    Concert W.f := by
  obtain ⟨U, rfl, _⟩ := W.extend h
  let V := U.toAtrium
  intro p
  refine ⟨V.center p, seats V p, V.sweep p, ?_⟩
  intro C _ _ _ _ _ _ _ x hx
  obtain ⟨q, mk, eq, run⟩ := V.represented p hx
  exact ⟨q, eq, mk.toValid, run⟩

lemma concert {B : Base} [B.Valid] [SlopeTensor B.R]
    {K : LabelKit} {R : RateAtlas K} {P : PlaceTower} {f : Festival B P R}
    (h : f.Headliner) (S : FieldSetup F) : Concert f := by
  obtain ⟨_, _, _, a, _⟩ := h.tickets
  obtain ⟨V, rfl, _, _⟩ := Palace.exists_excellent S B P
  let W : Vestibule S := ⟨_, _, _, _, f, fun p => (a p).central⟩
  let : W.B.Valid := ‹V.B.Valid›
  exact at_gate W h

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
