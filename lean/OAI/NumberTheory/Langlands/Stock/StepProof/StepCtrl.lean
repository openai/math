module

public import OAI.NumberTheory.Langlands.Stock.StepProof.StepPort

/-! The controller at stepped passive wires. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Stock.StepProof

open scoped Ac

variable {I : Type} (U : UFrame I) {H : I → Ac.{0}} [∀ i, Abel (H i)]
  [∀ i, Tensor (H i)] [∀ i, Measured (H i)] [∀ i, TensorMeasured (H i)]
  {S : I → Store.{0}} (W : ∀ i, Stock (H i) (S i)) [∀ i, (W i).Sound]
  [Serre.Available.{0}] (h : ∀ i, (W i).F.Scales 1)

local notation "P" => U.ranked H
local notation "Q" => U.ranked fun i => C (W i)
local notation "G" => Step.functor U W h

local notation "B" => batch U W h
local notation "A" => TensorPP.active (ULPlan.Batch.echo B)
local notation "j" => seq U
local notation "D" => desk U W h

variable {X Y Z : (U.ranked H).cat}

local notation "T" => ten U W h

private theorem shift (m) (f : Mor X Y) :
    ((D).run m).mapWire (old U W h f) = old U W h f :=
  move_old U W h m f

def run (m : (U.store S).Move) : (G).pp.Hom (G).pp where
  app {X} := ((D).run m).wireSb (X := j X)
  app_top {X} := ((D).run m).wireSb_top (X := j X)
  app_bot {X} := ((D).run m).wireSb_bot (X := j X)
  app_sup {X} := ((D).run m).wireSb_sup (X := j X)
  app_inf {X} := ((D).run m).wireSb_inf (X := j X)
  app_map f p := by
    have e := ((D).run m).wireSb_push (old U W h f) p
    rw [shift] at e
    exact e
  app_pre f p := by
    have e := ((D).run m).wireSb_pull (old U W h f) p
    rw [shift] at e
    exact e

theorem move (m) (f : Mor (G X) (G Y)) :
    (run U W h m).mapWire f = (D).stored.move m (X := j X) (Y := j Y) f :=
  agree (run U W h m)
    (fun {X Y} => (D).stored.move m (X := j X) (Y := j Y))
    (fun {X Y Z} => (D).stored.move_seq m (X := j X) (Y := j Y) (Z := j Z))
    (fun {X Y} => (D).stored.move_sub m (X := j X) (Y := j Y))
    (fun f => move_old U W h m f)
    (fun {X Y} => ((D).run m).wireSb_pull (X := j X) (Y := j Y))
    f

def ctrl : (T).Controller (U.store S) where
  run := run U W h
  one {X} := (D).one (X := j X)
  mul m n {X} := (D).mul m n (X := j X)
  compat m Y X := (D).compat m (j Y) (X := j X)
  tiny {X} := (D).tiny (X := j X)
  disjoint hd X Y Z p g := by
    rw [wl, move]
    exact (D).disjoint hd (X := j X) (Y := j Y) (Y' := j Z) p g
  inner ht _ hm := by
    obtain ⟨u, hu, hi⟩ := (D).inner ht hm
    refine ⟨u, ?_, ?_⟩
    · intro _ _ he
      rw [move, move]
      exact hu he
    · intro X p
      rw [wl]
      exact hi (X := j X) p

end OAI.NumberTheory.Langlands.Stock.StepProof
