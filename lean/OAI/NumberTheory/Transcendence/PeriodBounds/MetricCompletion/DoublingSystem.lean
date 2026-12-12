module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Reel: doubling systems of registers

Coherence adapts `Circuit.Core`. Gate sequences here total, for wiring.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.Schanuel.Circuit renaming seq_assoc → g_assoc

variable {R : Type 1} [GateSystem R]

/-- A reel presents a block, or list of blocks, whose number of copies doubles
at each step, by the gate `next`. Steps given from birth onwards only; the
initial segment will not affect the limiting space. -/
structure Reel (R : Type 1) [GateSystem R] where
  obj : ℕ → R
  birth : ℕ
  next {n : ℕ} : birth ≤ n → (obj n ◇ obj n ⇝ obj (n+1))

namespace Reel

variable {A B C : Reel R} {n : ℕ}

/-- Square for two doubling systems. -/
def Square {A B : Reel R} {n : ℕ}
    (f : A.obj n ⇝ B.obj n) (f' : A.obj (n+1) ⇝ B.obj (n+1)) :=
  ∀ (a : A.birth ≤ n) (b : B.birth ≤ n),
    A.next a ⨟ f' = f ⨷ f ⨟ B.next b

structure Arrow (A B : Reel R) where
  g : ∀ n, A.obj n ⇝ B.obj n
  eventual : ∀ᶠ n in atTop, Square (g n) (g (n+1))

@[ext] lemma Arrow.ext {f g : Arrow A B} (h : ∀ n, f.g n = g.g n) : f = g := by
  cases f; cases g; cases funext h; rfl

/-- Interleave lists of doubled registers. -/
abbrev join (A B : Reel R) : Reel R where
  obj n := A.obj n ◇ B.obj n
  birth := max A.birth B.birth
  next h := weaveG ⨟ A.next (le_of_max_le_left h) ⨷ B.next (le_of_max_le_right h)

abbrev nil : Reel R where
  obj _ := unitR
  birth := 0
  next _ := leftG

variable [Coherent R]

lemma Square.id : Square (idG : A.obj n ⇝ A.obj n) idG :=
  fun _ _ => by simp

variable {f : A.obj n ⇝ B.obj n} {f' : A.obj (n+1) ⇝ B.obj (n+1)}

lemma Square.inv (s : Square f f') : Square (invG f) (invG f') := by
  intro b a
  apply cancel_seq_right f'
  rw [g_assoc, inv_seq_self, seq_id, g_assoc, s a b,
    ← g_assoc, par_seq_par, inv_seq_self, par_id_id, id_seq]

lemma Square.seq {g : B.obj n ⇝ C.obj n} {g' : B.obj (n+1) ⇝ C.obj (n+1)}
    (s : Square f f') (t : Square g g') (b : B.birth ≤ n) : Square (f ⨟ g) (f' ⨟ g') := by
  intro a c
  rw [← g_assoc, s a b, g_assoc, t b c, ← g_assoc, par_seq_par]

lemma Square.par {D : Reel R} {g : C.obj n ⇝ D.obj n} {g' : C.obj (n+1) ⇝ D.obj (n+1)}
    (s : Square f f') (t : Square g g') :
    Square (A := join A C) (B := join B D) (f ⨷ g) (f' ⨷ g') := by
  intro ac bd
  dsimp +instances only [join]
  rw [g_assoc, par_seq_par, s _ (le_of_max_le_left bd), t _ (le_of_max_le_right bd)]
  unfold weaveG wakeG
  circuit

lemma Square.swap : Square (A := join A B) (B := join B A) (n := n) swapG swapG := by
  intro _ _
  dsimp +instances only [join, weaveG, wakeG]; circuit

lemma Square.assoc : Square (A := join (join A B) C) (B := join A (join B C)) (n := n)
    assocG assocG := by
  intro _ _
  dsimp +instances only [join, weaveG, wakeG]; circuit

lemma Square.left : Square (A := join nil A) (B := A) (n := n) leftG leftG := by
  intro _ _
  dsimp +instances only [join, nil, weaveG, wakeG]; circuit

lemma Square.right : Square (A := join A nil) (B := A) (n := n) rightG rightG := by
  intro _ _
  dsimp +instances only [join, nil, weaveG, wakeG]; circuit

@[reducible] instance : GateSystem (Reel R) where
  pair := join
  Gate := Arrow
  idG := ⟨fun _ => idG, Eventually.of_forall fun _ => Square.id⟩
  invG f := ⟨fun n => invG (f.g n), f.eventual.mono fun _ => Square.inv⟩
  seq {A B C} f g := ⟨fun n => f.g n ⨟ g.g n, by
    filter_upwards [f.eventual, g.eventual, eventually_ge_atTop B.birth]
      using fun _ => Square.seq⟩
  par f g := ⟨fun n => f.g n ⨷ g.g n, by
    filter_upwards [f.eventual, g.eventual] using fun _ => Square.par⟩
  swapG := ⟨fun _ => swapG, Eventually.of_forall fun _ => Square.swap⟩
  assocG := ⟨fun _ => assocG, Eventually.of_forall fun _ => Square.assoc⟩
  unitR := nil
  leftG := ⟨fun _ => leftG, Eventually.of_forall fun _ => Square.left⟩
  rightG := ⟨fun _ => rightG, Eventually.of_forall fun _ => Square.right⟩

instance : Coherent (Reel R) where
  ext H := by
    apply Arrow.ext
    intro i
    apply Coherent.ext
    intro Y _ t
    let XI (A : Reel R) := Y (A.obj i)
    let : Wires XI := {
      run := fun g => run (X:=Y) (g.g i)
      pack := pack (X:=Y)
      vac := vac (X:=Y)
      run_id := run_id (X:=Y)
      run_inv := fun g => run_inv (X:=Y) (g.g i)
      run_inv' := fun g => run_inv' (X:=Y) (g.g i)
      run_seq := fun g h => run_seq (X:=Y) (g.g i) (h.g i)
      run_par := fun g h => run_par (X:=Y) (g.g i) (h.g i)
      run_swap := run_swap (X:=Y)
      run_assoc := run_assoc (X:=Y)
      run_left := run_left (X:=Y)
      run_right := run_right (X:=Y)
    }
    exact H XI {
      ctx := t.ctx
      self := fun A => t.self (A.obj i)
      run_ctx := fun g => t.run_ctx (g.g i)
      pack_left := t.pack_left
      pack_right := t.pack_right
      by_pair := t.by_pair
      by_vac := t.by_vac
    }

end Reel

end OAI.NumberTheory.Transcendence.PeriodBounds
