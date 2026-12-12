module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitInsertion

/-!
# Birth delays

A delayed reel, and the induced similarity via perform.
The delayed stage n corresponds definitionally to stage n-d.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reel

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter

variable {R : Type 1} [GateSystem R]
variable {A B : Reel R} {n d : ℕ}

/-- The doubling gate targeting stage k when k = m+1. -/
def nextTo {m k : ℕ} (a : A.birth ≤ m) (e : k = m+1) :
    A.obj m ◇ A.obj m ⇝ A.obj k :=
  e.symm ▸ A.next a

abbrev delay (A : Reel R) (d : ℕ) : Reel R where
  birth := d + A.birth
  obj n := A.obj (n-d)
  next h := nextTo (by omega) (by omega)

lemma back (h : (A.delay d).birth ≤ n) : A.birth ≤ n-d := by
  change d + _ ≤ n at h
  omega

lemma step_back (h : (A.delay d).birth ≤ n) : n+1-d = n-d+1 := by
  change d + _ ≤ n at h
  omega

lemma Square.flex {k : ℕ} (e : k = n+1)
    (f : ∀ n, A.obj n ⇝ B.obj n) (s : Square (f n) (f (n+1)))
    (a : A.birth ≤ n) (b : B.birth ≤ n) :
    nextTo a e ⨟ f k = f n ⨷ f n ⨟ nextTo b e := by
  subst k
  exact s a b

variable [Coherent R]

lemma Square.delay (f : A ⇝ B) (s : Square (f.g (n-d)) (f.g (n-d+1))) :
    Square (A := A.delay d) (B := B.delay d) (n := n) (f.g (n-d)) (f.g (n+1-d)) :=
  fun a b => Square.flex (step_back a) _ s (back a) (back b)

abbrev delayG (d : ℕ) (f : A ⇝ B) : A.delay d ⇝ B.delay d where
  g n := f.g (n-d)
  eventual := ((tendsto_sub_atTop_nat d).eventually f.eventual).mono
    (fun _ => Square.delay f)

-- The delayed pair is also canonically identifiable with the pair of delays.
lemma nextTo_pair {k : ℕ} (e : k = n+1) (a : A.birth ≤ n) (b : B.birth ≤ n) :
    nextTo (A := A ◇ B) (max_le a b) e =
      weaveG ⨟ nextTo a e ⨷ nextTo b e := by
  subst k
  rfl

lemma Square.delayZip :
    Square (A := A.delay d ◇ B.delay d) (B := (A ◇ B).delay d) (n := n) idG idG := by
  intro a b
  rw [seq_id, par_id_id, id_seq]
  exact (nextTo_pair (step_back b)
    (le_of_max_le_left (back b)) (le_of_max_le_right (back b))).symm

abbrev delayZip (d : ℕ) (A B : Reel R) :
    A.delay d ◇ B.delay d ⇝ (A ◇ B).delay d where
  g _ := idG
  eventual := .of_forall fun _ => Square.delayZip

variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)]

def pause (d : ℕ) : Rep X A ≃ Rep X (A.delay d) :=
  tour (back le_rfl) le_rfl idG

lemma perform_advanceTo {m k : ℕ} (e : k = m+1) (a : A.birth ≤ m) (b : B.birth ≤ n)
    (f : A.obj m ⇝ B.obj n) :
    perform (show A.birth ≤ k by omega) (ahead b 1)
      (invG (nextTo a e) ⨟ f ⨷ f ⨟ B.next b) =
      perform (X := X) a b f := by
  subst k
  exact perform_advance a b f

lemma pause_eq (a : (A.delay d).birth ≤ n) :
    ⇑(pause (X := X) d) = perform (back a) a idG := by
  induction n, a using Nat.le_induction with
  | base => rfl
  | succ n a ih =>
      rw [ih, ← perform_advanceTo (step_back a) (back a) a, par_id_id, id_seq]
      rw [show (A.delay d).next a = nextTo (back a) (step_back a) from rfl, inv_seq_self]

lemma pause_put (a : (A.delay d).birth ≤ n) (x : X (A.obj (n-d))) :
    pause d (put (back a) x) = put a x := by
  rw [pause_eq a, perform_put, run_id]

lemma wMap_pause [∀ A, Space (X A)] [∀ A, WSpace (X A)] [PreservesInterpolation X] (d : ℕ) :
    WMap (pause (X := X) (A := A) d) :=
  wMap_perform ..

lemma dist_pause (d : ℕ) (p q : Rep X A) :
    dist (pause d p) (pause d q) = shrink d * dist p q := by
  rw [pause_eq le_rfl, dist_perform]
  change shrink (d + A.birth) / shrink (d + A.birth - d) * _ = _
  rw [Nat.add_sub_cancel_left, shrink_add, mul_div_cancel_right₀ _ (shrink_pos _).ne']

lemma pause_pack (d : ℕ) (p : Rep X A) (q : Rep X B) :
    pause d (p ⊠ q) = run (delayZip d A B) (pause d p ⊠ pause d q) := by
  let n := d + max A.birth B.birth
  have a : (A.delay d).birth ≤ n := Nat.add_le_add_left (le_max_left ..) _
  have b : (B.delay d).birth ≤ n := Nat.add_le_add_left (le_max_right ..) _
  have t : ((A ◇ B).delay d).birth ≤ n := le_rfl
  rw [pause_eq t, pause_eq a, pause_eq b, ← perform_par,
    ← perform_gate _ (max_le a b) t (fun _ _ => Square.delayZip),
    ← perform_seq, par_id_id, id_seq]

lemma pause_perform {m s : ℕ} (a : (A.delay s).birth ≤ m) (b : (B.delay d).birth ≤ n)
    (g : A.obj (m-s) ⇝ B.obj (n-d)) (p : Rep X A) :
    pause d (perform (back a) (back b) g p) =
      perform a b g (pause s p) := by
  rw [pause_eq b, pause_eq a, ← perform_seq, ← perform_seq, seq_id, id_seq]

lemma pause_run (d : ℕ) (g : A ⇝ B) (p : Rep X A) :
    pause d (run g p) = run (delayG d g) (pause d p) := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 g.eventual
  let w := max A.birth B.birth
  let n := d + max w k

  have a : (A.delay d).birth ≤ n := by change d + _ ≤ _; omega
  have b : (B.delay d).birth ≤ n := by change d + _ ≤ _; omega
  rw [← perform_gate _ (back a) (back b) (fun i h => hk i (by omega)), pause_perform]
  exact perform_gate (delayG d g) a b (fun i h => Square.delay g (hk (i-d) (by omega))) _

lemma pause_emit (a : (A.delay d).birth ≤ n) (p : Rep X (A ◇ A)) :
    pause d (emit (back a) p) =
      emit a (run (invG (delayZip d A A)) (pause d p)) := by
  have b : ((A ◇ A).delay d).birth ≤ n := by
    change d + max _ _ ≤ n
    rwa [max_self]
  rw [pause_eq a, perform_emit, pause_eq b,
    ← perform_gate _ b (max_le a a) (fun _ _ => Square.delayZip.inv),
    ← perform_seq, par_id_id, id_seq]
  change _ = emit a (perform (back b) (max_le a a) (invG idG) p)
  rw [invG_id]

end OAI.NumberTheory.Transcendence.PeriodBounds.Reel
