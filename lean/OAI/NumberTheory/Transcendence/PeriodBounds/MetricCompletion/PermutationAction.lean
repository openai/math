module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BlockPermutations
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Permutation action on replica spaces

`orbit` permutes blocks, `gyre` applies that on the first register
in a pair.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reel

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel

variable {R : Type 1} [GateSystem R] [Coherent R]
variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)]
variable {A B C D : Reel R} {m k : ℕ}

lemma put_array_const (a : A.birth ≤ m) (k : ℕ) (x : X (A.obj m)) :
    put (ahead a k) (array a (fun _ => x)) = put a x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (put_tick (ahead a k) _).trans ih

/-- Orbit of the full state. -/
def orbit (a : A.birth ≤ m) (σ : Equiv.Perm (Sun k)) : Rep X A → Rep X A :=
  perform (ahead a k) (ahead a k) (shuffle a σ)

lemma isometry_orbit (a : A.birth ≤ m) (σ : Equiv.Perm (Sun k)) :
    Isometry (orbit (X := X) a σ) :=
  Isometry.of_dist_eq fun _ _ => by
    rw [orbit, dist_perform, div_self (shrink_pos _).ne', one_mul]

lemma orbit_put (a : A.birth ≤ m) (σ : Equiv.Perm (Sun k)) (x : X (A.obj m)) :
    orbit a σ (put a x) = put a x := by
  rw [← put_array_const a k, orbit, perform_put, run_shuffle]
  rfl

variable (a : A.birth ≤ m) (b : B.birth ≤ m)

/-- Permute only the first register after cutoff m. -/
def gyre (σ : Equiv.Perm (Sun k)) : Rep X (A ◇ B) → Rep X (A ◇ B) :=
  perform (ahead (both a b) k) (ahead (both a b) k) (shuffle a σ ⨷ idG)

lemma isometry_gyre (σ : Equiv.Perm (Sun k)) :
    Isometry (gyre (X := X) a b σ) :=
  Isometry.of_dist_eq fun _ _ => by
    rw [gyre, dist_perform, div_self (shrink_pos _).ne', one_mul]

lemma wMap_gyre [∀ A, Space (X A)] [∀ A, WSpace (X A)] [PreservesInterpolation X]
    (σ : Equiv.Perm (Sun k)) :
    WMap (gyre (X := X) a b σ) := wMap_perform ..

variable (σ τ : Equiv.Perm (Sun k)) (x : Rep X (A ◇ B))

lemma gyre_pack (u : Rep X A) (v : Rep X B) :
    gyre a b σ (u ⊠ v) = orbit a σ u ⊠ v :=
  (perform_par (ahead a k) (ahead a k) (ahead b k) (ahead b k) _ _ _ _).trans
    (by rw [orbit, perform_id])

lemma gyre_one : gyre a b (k := k) 1 x = x := by
  rw [gyre, shuffle_one, par_id_id, perform_id]

lemma gyre_mul : gyre a b (σ * τ) x = gyre a b σ (gyre a b τ x) := by
  rw [gyre, gyre, gyre, ← perform_seq, par_seq_par, shuffle_mul, id_seq]

lemma gyre_sunset : gyre a b (sunset σ) x = gyre a b σ x := by
  unfold gyre
  rw [shuffle_sunset, ← perform_advance (ahead (both a b) k),
    advance_par (ahead a k) (ahead a k) (ahead b k) (ahead b k)]
  simp [advance]

lemma gyre_predawn (j : ℕ) :
    gyre a b (predawn j σ) x = gyre (ahead a j) (ahead b j) σ x := by
  unfold gyre
  rw [shuffle_predawn]
  exact go (Nat.add_assoc ..) _ _ _
where
  go {n l} (e : n=l) (p : (A ◇ B).birth ≤ n) (q : (A ◇ B).birth ≤ l) (f : A.obj n ⇝ A.obj n) :
      perform q q ((cast (by rw [←e]) f : A.obj l ⇝ A.obj l) ⨷ idG) x =
        perform p p (f ⨷ idG) x := by cases e; rfl

lemma gyre_sunflip : gyre a b (sunflip k) x = turn (ahead a k) (ahead b k) x := by
  rw [gyre, shuffle_sunflip, turn]

lemma gyre_weave (c : C.birth ≤ m) (d : D.birth ≤ m) (y : Rep X (C ◇ D)) :
    gyre (both a c) (both b d) σ (run weaveG (x ⊠ y)) =
      run weaveG (gyre a b σ x ⊠ gyre c d σ y) := by
  simp only [← perform_gate weaveG (ahead (both (both a b) (both c d)) k)
    (ahead (both (both a c) (both b d)) k) (fun _ _ => Square.weave), gyre]
  rw [shuffle_pair a c, ← perform_par, ← perform_seq, ← perform_seq]
  apply congrArg (perform _ _ · (x ⊠ y))
  change weaveG ⨟ (shuffle a σ ⨷ shuffle c σ) ⨷ idG =
    (shuffle a σ ⨷ idG) ⨷ (shuffle c σ ⨷ idG) ⨟ weaveG
  unfold weaveG wakeG
  circuit

end OAI.NumberTheory.Transcendence.PeriodBounds.Reel
