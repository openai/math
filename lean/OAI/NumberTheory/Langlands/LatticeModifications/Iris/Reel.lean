module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Flicker
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Splice

/-!
# Fixed-season flares

Here `Reel` just means the batteries and pulse for each cell at
a fixed outer year (season-partition pair), viewed as arrays on
the wheel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open Supply PIT
open scoped Ac

variable {I J : Type} {M : Machine I} {L : Lamps M}

/-- Fixed outer year, static cells. -/
structure Reel (M : Machine I) (J : Type) (B : I → Tokens) where
  D : Battery M
  E : Battery M
  p : ∀ i, J → Mor (D i) (M.V i (B i) ⊗ₒ E i)

/-- Targets at a fixed word. -/
abbrev Frames (L : Lamps M) (J : Type) (X : I → Tokens) :=
  ∀ i, J → Bool → (L i).Cut (M.V i (X i))

abbrev Reel.movie {B} (r : Reel M J B) (A : I → Tokens)
    {X : I → Tokens} (T : Frames L J X) (i : I) : Movie (L i) J where
  X := M.V i (A i) ⊗ₒ r.D i
  Y := M.V i (X i) ⊗ₒ r.E i
  run j := act (r.p i j) (A i) (X i)
  target j b := (L i).wr (T i j b) (r.E i)

structure Addition (M : Machine I) (C : I → Tokens) where
  K : Battery M
  N : Battery M
  val (i) : Mor (K i) (M.V i (C i) ⊗ₒ N i)

namespace Addition

variable {C X H : I → Tokens} (a : Addition M C)

def Normal (U : UFrame I) := RankOne M U a.K ∧ RankOne M U a.N

abbrev action (X H : I → Tokens) (i : I) := act (a.val i) (X i) (H i)

/-- Action is sound on frame targets. -/
structure Pays (u : Ticket I) (T : Frames L J X) (S : Frames L J H) : Prop where
  sound : u.admits L (a.action X H)
  cost (j : J) (b : Bool) : u.carries L (a.action X H)
    (fun i => (L i).wr (T i j b) (a.K i))
    (fun i => (L i).wr (S i j b) (a.N i))

end Addition

abbrev Reel.join {B} (r : Reel M J B) {C} (a : Addition M C)
    (Y : I → Tokens) : Reel M J Y where
  D i := r.D i ⊗ₒ a.K i
  E i := r.E i ⊗ₒ a.N i
  p i j := forkTo (r.p i j) (a.val i) (Y i)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
