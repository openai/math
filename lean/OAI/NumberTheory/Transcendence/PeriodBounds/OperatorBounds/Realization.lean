module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.MatrixPaths

/-!
# Action and displacement of operators

AdmissibleGate activity, volume preservation, balanced displacement are properties of matrices,
independent of the coefficient subfield (balanced tested by the displacement
of a tensor square). Thus to show these, we can enlarge the coefficient field and
use induction on gate syntax.

Adapts Schanuel.Presentation (including Act, Assemble, Balance);
for both places together using DisplacementTheory (whose archimedean primitive
assertions already have close analogs or instances in MatrixIso). See sources
for further credits.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel
open Presentation ShiftedLattice Circuit OAI.Analysis ThermalPrice

variable {ι : Type}

namespace AdmissibleGate

section
variable {m : ValuedScale ι}

private lemma top_induction (ht : m.K = ⊤)
    {P : ∀ {X Y : Safe m}, (X ⇝ Y) → Prop}
    (tight : ∀ {X Y : Safe m} (g : X ⇝ Y), Tight m g.mat → Tight m g.back → P g)
    (dial : ∀ (X : Safe m) z hz h k, P (AdmissibleGate.dial X z hz h k))
    (seq : ∀ {X Y Z : Safe m} (g : X ⇝ Y) (h : Y ⇝ Z), P g → P h → P (g ⨟ h))
    (par : ∀ {X Y Z V : Safe m} (g : X ⇝ Y) (h : Z ⇝ V), P g → P h → P (g ⨷ h))
    {X Y : Safe m} (g : X ⇝ Y) : P g := by
  let wrap : ∀ {A B M N}, OK m A B M N → AdmissibleGate (A.safe m) (B.safe m) :=
    fun {_ _ _ _} h => ⟨_,_,h, by rw [ht]; exact .top, by rw [ht]; exact .top⟩
  suffices ∀ {A B M N} (h : OK m A B M N), P (wrap h) from this g.ok
  intro A B M N h
  induction h with
  | tight _ _ u v => exact tight _ u v
  | @dial A z hz h => exact dial (A.safe m) z hz h (by rw [ht]; intros; trivial)
  | seq hok gok i j => exact seq (wrap hok) (wrap gok) i j
  | par hok gok i j => exact par (wrap hok) (wrap gok) i j
end

section
variable [HasFullValueGroup] {k : DenseValueField} {b : ChargeScale ι}

private lemma ok_full {A B M N} (h : OK (b.frost k) A B M N) : OK (b.frost .full) A B M N := by
  induction h with
  | tight f d u v => exact .tight f d u v
  | dial z hz h => exact .dial z hz h
  | seq _ _ i j => exact .seq i j
  | par _ _ i j => exact .par i j

private abbrev full {X Y : Safe (b.frost k)} (g : X ⇝ Y) :
    (X.toReg.safe (b.frost .full)) ⇝ (Y.toReg.safe (b.frost .full)) :=
  ⟨_,_,ok_full g.ok, .top, .top⟩
end

end AdmissibleGate

namespace OperatorBounds
variable [ClosureTheory] (C : PriceSystem ι) {X Y : Safe C.mood}

private def Bare (g : X ⇝ Y) :=
  g.twist.Active C ∧ vol (g.twist.move C (zeroPt C X)) = 0

private lemma Bare.vol_move {g : X ⇝ Y} (h : Bare C g) (x : Ground C X) :
    vol (g.twist.move C x) = vol x := by
  simpa only [h.2, IsOrigin.vol_origin, sub_zero] using g.twist.vol_sub_move C x (zeroPt C X)

private lemma Bare.vol_act {g : X ⇝ Y} (h : Bare C g) (x : Hall C X) :
    vol (g.twist.act C h.1 x) = vol x := by
  rw [← liftH_inj (H := OAI.Analysis.RealGerm C.ultra), Zone.liftH_vol, Zone.liftH_vol]
  exact h.vol_move C x.val

variable [DisplacementTheory]

private lemma bare_top (ht : C.K = ⊤) (g : X ⇝ Y) : Bare C g := by
  apply AdmissibleGate.top_induction (P := Bare C) ht _ _ _ _ g
  · intro A B d u v
    have h := (DisplacementTheory.ok C).fixes d.twist u v
    constructor
    · rw [Twist.Active, h]; exact .refl _
    · rw [h, IsOrigin.vol_origin]
  · intro A z hz h k
    have d := (DisplacementTheory.ok C).dial A z hz h k
    exact ⟨d.1,d.2.1⟩
  · intro A B V d e hd he
    refine ⟨hd.1.seq he.1, ?_⟩
    change vol ((d.twist.seq e.twist).move ..) = 0
    rw [Twist.move_seq, he.vol_move, hd.2]
  · intro A B D V d e hd he
    have ha := par_active _ _ hd.1 he.1
    refine ⟨ha, ?_⟩
    change vol (((d.twist.par e.twist).act C ha (hallO C (A ◇ D))).val) = 0
    rw [← Zone.liftH_vol, ← bond_hallO, par_bond _ _ hd.1 he.1, vol_bond, hd.vol_act, he.vol_act]
    simp

private lemma bare (g : X ⇝ Y) : Bare C g := by
  cases C using PriceSystem.split with
  | arch => exact bare_top _ rfl g
  | frost b k s p => exact bare_top (.frost b .full s p) rfl (AdmissibleGate.full g)

local instance operatorWires : Wires (Hall C) where
  vac := hallO C unitR
  run g := g.twist.act C (bare C g).1
  pack := bond
  run_id x := Zone.ext (Twist.move_ident C x.val)
  run_seq g h x := Zone.ext (g.twist.move_seq C h.twist x.val)
  run_inv g x := Zone.ext (g.twist.move_inv_move C x.val)
  run_inv' g x := Zone.ext (g.twist.move_move_inv C x.val)
  run_par g h := par_bond _ _ (bare C g).1 (bare C h).1
  run_swap x y := swap_bond x y _
  run_assoc x y z := assoc_bond x y z _
  run_left x := left_bond x _
  run_right x := right_bond x _

local instance : LatticeAction (Hall C) where
  vol_run g := (bare C g).vol_act C
  run_sup g x y := Zone.ext (g.twist.move_sup C x.val y.val)
  run_inf g x y := Zone.ext (g.twist.move_inf C x.val y.val)
  run_shift g x s := Zone.ext (g.twist.move_shift C x.val s)
  vol_pack := vol_bond
  sup_pack := sup_bond
  inf_pack := inf_bond
  shift_pack := shift_bond

local instance : IsometricGates (Hall C) := LatticeAction.rig

private lemma pair (X Y : Safe C.mood) :
    hallO C (X ◇ Y) = hallO C X ⊠ hallO C Y := (bond_hallO ..).symm

private lemma tests (g : X ⇝ Y) :
    Balanced (hallO C Y) (run g (hallO C X)) ↔ g.twist.ControlsDisplacement C := by
  constructor
  · intro h
    rw [Circuit.Balanced, ← pair, ← run_par, ← pair] at h
    exact ⟨(bare C g).1, (bare C g).2, fun _ _ => h.le⟩
  · intro h
    apply Balanced.of_sq_le
    rw [← pair, ← run_par, ← pair]
    exact h.2.2 h.1 (bare C (g ⨷ g)).1

private lemma damped_top (ht : C.K = ⊤) (g : X ⇝ Y) : g.twist.ControlsDisplacement C := by
  rw [← tests]
  apply AdmissibleGate.top_induction
    (P := fun {A B} d => Balanced (hallO C B) (run d (hallO C A))) ht _ _ _ _ g
  · intro A B d u v
    have e : run d (hallO C A) = hallO C B := Zone.ext ((DisplacementTheory.ok C).fixes d.twist u v)
    rw [e]
  · intro A z hz h k
    exact (tests ..).mpr ((DisplacementTheory.ok C).dial A z hz h k)
  · intro A B V d e hd he
    rw [run_seq]
    exact he.trans (hd.run e)
  · intro A B D V d e hd he
    rw [pair, pair, run_par]
    exact hd.pack he

private lemma damped (g : X ⇝ Y) : g.twist.ControlsDisplacement C := by
  cases C using PriceSystem.split with
  | arch => exact damped_top _ rfl g
  | frost b k s p => exact damped_top (.frost b .full s p) rfl (AdmissibleGate.full g)

private lemma finished : Done C where
  market := inferInstance
  vacuum := rfl
  pair := pair C
  pack_scroll _ _ _ _ hp hq e f :=
    ⟨_, hp.pack hq, fun _ => rfl, val_bond hp hq e.symm f.symm⟩
  run_val _ _ := rfl
  active_par := par_active _ _
  act_par := par_bond
  balanced g := (tests ..).mpr (damped C g)

end OperatorBounds

public theorem OperatorBounds.of_prerequisites [ClosureTheory] [DisplacementTheory] : OperatorBounds where
  launch C := ⟨_, finished C⟩

end OAI.NumberTheory.Transcendence.PeriodBounds
