module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ActualArrays
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.VariationBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.StageArrays
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ScheduleProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.LoopSyntaxProof
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.UniformCost
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.RepeatedOperations

/-!
# Actual entry and stack points

Finite list existence with budgets.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice Circuit TensorArrays Batch Filter

variable {ι : Type} {F : Pod ι}
variable {A X : Safe F.C.mood}

public lemma Brief.polyn {A : Reg ι} (h : Brief F A) :
    F.b.Polyn (fun i => Fintype.card (A i)) := by
  obtain ⟨M,k,_,h⟩ := h
  apply ChargeScale.Polyn.of_pow (C := M) (k := k)
  filter_upwards [F.b.step_grows.eventually (eventually_ge_atTop 1)] with i hi
  exact (max_eq_right hi ▸ h i)

public lemma Brief.cheap {A : Reg ι} (h : Brief F A) :
    Cheap F.W.toPace A :=
  cheap_polyn h.polyn

public lemma Loose.cheap {A : Reg ι} (h : Loose F A) :
    Cheap F.W.toPace A :=
  cheap_polyn h

lemma Notes.stackSmall (p : Notes A X) (h : SmallNotes p) (i) :
    (p.stack i).clay.Thin :=
  Clay.Thin.sigma (c := Tablet.bricks (p i)) (h i)

public lemma strip_pin {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
    (p : I → Tablet X) (f : ValuationType) (j : I) :
    (p j).Literal (strip p) (pin X j) f 1 ∧
    (strip p).Literal (p j) (eye X j) f 1 := by
  have h := Blend.parts (f := f) (fun _ => X) p (show (1:ℝ) ≤ 1 from le_rfl)
  constructor
  · apply Tablet.Literal.target
    convert h.input j using 1
    ext ⟨i,x⟩ y
    simp [pin,Matrix.one_apply,probe_apply,eq_comm]
  · apply Tablet.Literal.source
    convert h.output j using 1
    ext y ⟨i,x⟩
    simp [eye,Matrix.one_apply,probe_apply]

lemma admissible {p} (h : Fund X p) : Admissible X p :=
  h.tray fun _ => ⟨fun _ => InMat.top, InMat.top⟩

variable [OperatorBounds]

lemma Models.unique {p} {x x' : Hall F.C X} (h : Models p x) (k : Models p x') : x = x' := by
  obtain ⟨t,h⟩ := h
  obtain ⟨_,k⟩ := k
  ext; exact h.symm.trans k

public lemma dense_inked : DenseRange (OldUnits.x (X := X)) := by
  apply Zone.dense.mono
  intro x h
  have hc : Covers X.bulk X.toFrame := ⟨1,fun i => (one_mul _).ge⟩
  obtain ⟨p,t,f,s,k⟩ := (good_funded hc x.val).mp h
  exact ⟨⟨p,x,⟨t,k⟩,s,f⟩,rfl⟩

lemma Notes.array (p : Notes A X) (hp : SmallNotes p)
    (ht : Admissible (A ◇ X) p.stack)
    (x : Index A.toReg → Hall F.C X)
    (hx : ∀ j, Models (p.diagonal j) (x j))
    (hM : (∃ M, ∀ j, dist (hallO _ _) (x j) ≤ M) ∨ ∃ y, Models p.stack y)
    (hb : Loose F A) :
    ∃ y, Models p.stack y ∧ StageSpool A x y := by
  choose t h using hx
  obtain ⟨y,hy,s⟩ := stage_of_colors t ht hp (p.stackSmall hp)
    (fun _ _ => (strip_pin ..).1.colored zero_le_one)
    (fun _ _ => (strip_pin ..).2.colored zero_le_one)
    h (hM.imp_right (by rintro ⟨y,_,hy⟩; exact ⟨y,hy⟩)) hb.cheap
  exact ⟨y,⟨ht,hy⟩,s⟩

public lemma loose_laws (hb : Loose F A) : LooseArrayLaws A X where
  actual p hp ht x hx hM := p.array hp ht x hx hM hb
  stacksSmall := Notes.stackSmall
  unique := Models.unique
  admit := admissible
  dense := dense_inked
  tunes t := by
    obtain ⟨f,g⟩ := (tune_budget t).2
    have s : SmallNotes t.play := fun _ _ => (t.ink _).thin _
    have models j : Models (t.play.diagonal j) (t.note j) := by
      let m i := t.menu i (j i)
      let b := t.ink (F.b.U.map m).lim
      obtain ⟨q,k⟩ := b.models
      refine ⟨admissible (g j), (TensorArrays.Tray.lat_congr _ _ q ?_).trans k⟩
      have l : ∀ᶠ i in F.b.U, m i = (F.b.U.map m).lim :=
        (F.b.U.map m).le_nhds_lim ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))
      filter_upwards [l] with i hi
      exact congrArg (fun a => (t.ink a).p i) hi
    obtain ⟨M,hM⟩ := (Set.finite_range
      (fun a => dist (hallO _ _) (t.ink a).x)).bddAbove
    exact ⟨s,f hb,fun j => ⟨g j,models j⟩, t.play.array s (f hb)
      t.note models (.inl ⟨M,fun _ => hM ⟨_,rfl⟩⟩) hb⟩

public lemma actual_laws (hb : Brief F A) : ActualArrayLaws A X :=
  let w := loose_laws (A := A) (X := X) hb.polyn
  { w with
    tunes := fun t =>
      let z := w.tunes t
      ⟨z.1, (tune_funding t hb).1, z.2.2⟩ }

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
