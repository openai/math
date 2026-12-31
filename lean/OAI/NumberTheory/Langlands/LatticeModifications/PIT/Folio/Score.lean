module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Orchestra
public import OAI.NumberTheory.Langlands.LatticeModifications.Sees
public import OAI.NumberTheory.Langlands.LatticeModifications.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio

/-! # Playing stamped sheets at any mask -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio

open Ocarina
open scoped Ac

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  (F : Folio M D ι) (z : ∀ i, M.Mask i)

def music : Orchestra F.seeds F.Token M.bench where
  wire x p := M.value (F.box x p)
  ray x {_ _} f i := (F.ray x f).fire i (z i)
  stroke e p i := (F.stroke e p).fire i (z i)

variable {F} [Rollout.Tools]
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {k : Bench.Cart M.bench N} (o : F.hedge.Open)
  {P : ∀ i, Lamp (M.bench i)} (g : ∀ i, Piper (P i) (k.take i))

local notation "r" => o.cart F.eff k
local notation "sig" => F.stamp.batch

def score : (F.music z).Score r g where
  turn x a p i := Rollout.step M i (sig i) (x.1.val.atom i) (k.take i a) (p.val.box i)
  ray x a {_ _} f i := Rollout.swap_ray' M i (sig i) (k.take i a) (x.1.val.atom i)
    ((F.edict.program.rep f).val i (z i))
  edge e a p i := by
    cases e with
    | horizontal e _ =>
      exact Rollout.swap_edge M i (sig i) (k.take i a) (e.shoot.val i) (p.val.box i)

    | vertical v _ =>
      exact Rollout.swap_id M i (sig i) (k.take i a) (v.val.atom i) (p.val.box i)
  push x {_ _} f p i := Rollout.step_push M i (sig i) (x.1.val.atom i) (p.val.box i) ((k.take i).map f)
  unit x := by
    refine ⟨o.static F.eff ((r).sit x (tUnit _)).1 x.1 rfl
      (fun i => (M.bench i).F.map ((g i).wire.unit (x.1.val.aux i)).hom)
      (.of_forall fun _ => Stored.supports_passive ..) x.2, fun p i => ?_⟩
    exact Rollout.step_unit M i (sig i) (x.1.val.atom i) (p.val.box i)
      (g i).law.promote.unit.inv
  join x a b := by
    refine ⟨o.static F.eff ((r).sit ((r).sit x a) b).1 ((r).sit x (a ⊗ₒ b)).1 rfl
      (fun i => (M.bench i).F.map ((g i).wire.assoc (x.1.val.aux i) a b).hom)
      (.of_forall fun _ => Stored.supports_passive ..) x.2, fun p i => ?_⟩
    exact Rollout.step_join M i (sig i) (x.1.val.atom i) (p.val.box i)
      ((g i).law.promote.mul a b).hom

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio
