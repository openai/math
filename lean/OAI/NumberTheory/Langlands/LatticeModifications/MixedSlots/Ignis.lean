module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Diopter
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Laws
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kollege
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.VoltageAPI.Vchg
import all OAI.NumberTheory.Langlands.LatticeModifications.Flicker
import OAI.NumberTheory.Langlands.LatticeModifications.RattleActual
import OAI.NumberTheory.Langlands.LatticeModifications.Incandescent
import OAI.NumberTheory.Langlands.LatticeModifications.Frac

/-!
# Paying for voltage in the mixed gallery

Pair the Hot tips with those in each block's Diadem. Reuse Crown.Flicker's
computation of voltage/toll (private implementation import).
Varying orientations are all covered with this same header,
by choosing the signed widths to price to account for each slot's turn.

Also establishes lens matching on every block (`tuned`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall FieldSetup.Scope.Quake

namespace Piece

variable (w)

/-- Panels to charge against hot tolls. -/
def fare (s : w.Face) : (w.shape w.base).Panel → ℝ :=
  w.panels w.base fun b => (w.rise b).width _ (w.counter s b)

lemma fare_base :
    w.fare w.base = w.right := by
  rfl

lemma tuned [VoltageAPI] : w.Tuned := by
  intro s b
  let G : (w.rise b).Guard (w.word b).shape (w.badges b).slots :=
    ⟨.refl _, fun _ => rfl⟩
  have eq : (w.rise b).split (G.fresco (w.word b).s (w.word b).x ⊤ (w.badges b)) =
      w.palette b := by
    refine congrArg (w.rise b).split (funext fun i => ?_)
    rw [Rise.Guard.fresco, Word.pigment, Schedule.dab]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (⊤ : Reserve) k = ⊤ from rfl, WorkerSet.width_top, mul_one]

  have h := G.matchedAt (w.word b).v (w.word b).s (w.word b).x ⊤ (w.badges b) (s b)
    (w.legal b) (w.volt s b)
  rw [eq] at h
  have rim : w.rim s b = (w.rise b).vote (s b) (w.palette b) := by
    funext ⟨i, j⟩; cases j <;> rfl
  rw [rim]
  exact h (w.volt_strings s b)

end Piece

namespace Stamp

variable (d : Stamp w)

private abbrev BlockHot (b) := ((d.diadem b).rattle (d.opens b)).Hot

private def hot : (Σ b, d.BlockHot b) ≃ d.rattle.Hot where
  toFun j := ⟨⟨j.1, j.2.i⟩, j.2.a, j.2.h⟩
  invFun j := ⟨j.i.1, j.i.2, j.a, j.h⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [VoltageAPI]

private lemma pay (x : w.Sites w.tags) (δ : d.rattle.Hot → S.ChangeSquare p)
    (sash : ∀ j : d.rattle.Hot,
      j.Sashed (w.strings w.base x) (w.strings w.rear x) (δ j))
    (s) :
    ∑ j : d.rattle.Hot, j.toll (w.sheet w.base) (δ j) (w.fare s) =
      (w.lens s).V (w.strings s x) := by
  rw [← Equiv.sum_comp d.hot, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Eq.trans ?_ (w.volt_strings s b (x b)).symm
  exact Crown.pay_all (x b) (fun j : d.BlockHot b => δ (d.hot ⟨b, j⟩))
    (fun j => sash (d.hot ⟨b, j⟩)) (fun i => VoltageAPI.spec (w.legal b i).orders _)
    (w.counter s b)

/-- Header vertical fee pays the slot voltages. -/
lemma ignis (fit : d.Fits w.tags) {H : d.Header} {Q : Kollege}
    (accept : Q.accept _ _ H) (sound : Q.Sound (l.roster w.Slot))
    (X : d.Rig) (hx : H.On X.cell)
    (cal : X.M.Calibrated X.r d.t (w.sheet w.base))
    (s b) (x : w.Sites w.tags) :
    X.M.read X.r d.t (w.strings w.base x) b (H.fee X.cell hx (w.fare s)) =
      (w.lens s).V (w.strings s x) := by
  have act := d.active w.base _ fit
  obtain ⟨y, δ, tie, sash, fee⟩ := sound.voltage accept X hx act (d.agrees _)
    ((w.sheet w.base).costume (w.strings w.base x)) b
  rw [Scene.costume_strings] at tie sash
  have eq := Shape.Rattle.tied_unique (d.agrees _) (sound.separated accept act) tie (d.tied x)
  rw [eq] at sash
  rw [← cal.reads _ _ _ (Scene.costume_strings ..), fee]
  exact d.pay x δ sash s

end Stamp
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
