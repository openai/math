module

public import OAI.NumberTheory.Langlands.LatticeModifications.WageCore
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
import OAI.NumberTheory.Langlands.LatticeModifications.RunCost
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost

/-!
# Striding pre-fee by a spun battery
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Pillar Palet
section
variable {B : Bench} {p : Lamp B}
    {X Y Z : B.N} (h : p.Full)

private lemma loss {T : p.C} (U V : Sb T) :
    len _ (U.defect V) = (len _).sb (U ⊔ V) - (len _).sb V := by
  rw [Lamp.len_defect p]
  linarith [(len _).modular U V]

include h

private lemma score (l : p.Lit) (x : Spigot Y)
    (A : p.Cut X) (f : Mor (X ⊗ₒ Y) Z) (V : p.Cut Z) :
    p.ν (((p.eval.map (plug x.val f)).push (p.wr A _)).defect (p.wr V _)) =
      p.factor * (l.palet.fee x A f V - l.palet.fee x ((p.τ.app _).push A) f V) := by
  have e (S T : p.C) (a : Mor S T) : a ≫ₐ p.τ.app _ = p.τ.app _ ≫ₐ a := p.τ.natural a
  erw [Lamp.ν_defect, ← Mor.seq_push,e,Mor.seq_push, h.wr, ← h.toGood.bright.wr_push,
    loss,loss]
  rfl

private lemma spun {α : Type} {W : α → B.N} {r : Mirror.Mixer W} {x : ∀ j, Spigot (W j)}
    (g : r.Runs B.rank x) (j) (A : p.Cut X) (f : Mor (X ⊗ₒ W j) Z) (V : p.Cut Z) :
    p.ν (((p.eval.map (plug (x j).val f)).push (p.wr A _)).defect (p.wr V _)) =
    p.ν (((p.eval.map (plug (r.send j) f)).push (p.wr A _)).defect (p.wr V _)) := by
  have l := Lamp.lit_power h.toGood.bright.rich h.runs.some
  refine (score h l (x j) A f V).trans (.trans ?_ (score h l ⟨_,r.send j⟩ A f V).symm)
  have t (S) : l.palet.fee (x j) S f V = l.palet.fee ⟨_,r.send j⟩ S f V :=
    (g.cost (G := l.palet) j S f V).symm
  erw [t,t]

end

variable {I : Type} {M : Machine I} {s : PIT.Station I} {p : Lamps M}
    {n : ℕ} {Y : Fin n → I → Tokens} {G : Battery M} {A B : I → Tokens}
    {m : I → Marker}

def Takes (R S : Plate p) {Z} (f : StepOp Z G) (s : PIT.Station I)
    (A B : I → Tokens) (m : I → Marker) : Prop :=
  Ble s p m (fun i => f.push R i (A i) (B i)) (fun i => S.wr i (B i) (G i))

def knob {Z} (x : Button M Z) : StepOp Z (fun i => (x i).carrier) := fun i => (x i).val

lemma spun_takes (full : ∀ i, (p i).Full) {R S : Plate p}
    {f : ∀ j, StepOp (Y j) G} {x : ∀ j, Button M (Y j)}
    (play : Plays s f x) {j}
    (take : Takes R S (knob (x j)) s A B m) :
    Takes R S (f j) s A B m := by
  unfold Takes Ble PIT.Small at take ⊢
  refine take.congr' ?_
  filter_upwards [play] with i g
  exact congrArg (· / _) (spun (full i) g j (R.cut i (A i))
    ((M.book i).mul (A i) _ (B i)) (S.cut i (B i)))
