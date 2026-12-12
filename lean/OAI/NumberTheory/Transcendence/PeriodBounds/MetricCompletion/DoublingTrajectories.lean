module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.DoublingSystem

/-!
# Exact doubling trajectories
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reel

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter

variable {R : Type 1} [GateSystem R] {X : R → Type 1} [Wires X]

variable {A B : Reel R} {m n : ℕ}

def shrink (n : ℕ) : ℝ := (√2 ^ n)⁻¹

lemma shrink_pos (n : ℕ) : 0 < shrink n := by unfold shrink; positivity

lemma shrink_zero : shrink 0 = 1 := by simp [shrink]

lemma shrink_add (m n : ℕ) : shrink (m+n) = shrink m * shrink n := by
  rw [shrink, pow_add, mul_inv]; rfl

lemma shrink_succ (n : ℕ) : shrink (n+1) = shrink n / √2 := by
  rw [shrink_add, div_eq_mul_inv]; simp [shrink]

lemma shrink_sq (n : ℕ) : shrink n ^ 2 = (2 ^ n)⁻¹ := by
  rw [shrink, inv_pow, pow_right_comm, Real.sq_sqrt (by norm_num)]

def tick (h : A.birth ≤ n) (x : X (A.obj n)) : X (A.obj (n+1)) :=
  run (A.next h) (x ⊠ x)

lemma Square.tick {g : A.obj n ⇝ B.obj n} {g' : A.obj (n+1) ⇝ B.obj (n+1)}
    (s : Square g g') (a : A.birth ≤ n) (b : B.birth ≤ n) (x : X (A.obj n)) :
    run g' (Reel.tick a x) = Reel.tick b (run g x) := by
  rw [Reel.tick, ← run_seq, s a b, run_seq, run_par]
  rfl

variable {x y : ∀ n, X (A.obj n)}

def SuccessiveCopies (x : ∀ n, X (A.obj n)) (n : ℕ) : Prop :=
  ∃ h, tick h (x n) = x (n+1)

/-- A trajectory doubling from stage `m` onwards. -/
def Grows (x : ∀ n, X (A.obj n)) (m : ℕ) : Prop :=
  ∀ ⦃n⦄, m ≤ n → SuccessiveCopies x n

def Seed (x : ∀ n, X (A.obj n)) : Prop :=
  ∀ᶠ n in atTop, SuccessiveCopies x n

lemma Grows.birth (h : Grows x m) : A.birth ≤ m :=
  (h le_rfl).elim fun a _ => a

lemma Grows.tick (h : Grows x m) : Reel.tick h.birth (x m) = x (m+1) :=
  (h le_rfl).elim fun _ e => e

lemma Grows.mono (h : Grows x m) (e : m ≤ n) : Grows x n :=
  fun _ f => h (le_trans e f)

lemma Grows.seed (h : Grows x m) : Seed x :=
  (eventually_ge_atTop m).mono fun _ e => h e

lemma Seed.eventually_grows (h : Seed x) : ∀ᶠ n in atTop, Grows x n := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 h
  exact (eventually_ge_atTop n).mono fun _ e _ f => hn _ (le_trans e f)

lemma seed_vac [Coherent R] : Seed (X := X) (A := unitR) (fun _ => vac (X:=X)) :=
  Eventually.of_forall fun n => ⟨Nat.zero_le n, run_left _⟩

lemma SuccessiveCopies.run (t : SuccessiveCopies x n) {g : ∀ n, A.obj n ⇝ B.obj n} (s : Square (g n) (g (n+1)))
    (b : B.birth ≤ n) : SuccessiveCopies (fun j => run (g j) (x j)) n := by
  obtain ⟨a,h⟩ := t
  exact ⟨b, by rw [← s.tick a b, h]⟩

section
variable [Coherent R]

lemma Grows.run (t : Grows x m) (g : A ⇝ B) (b : B.birth ≤ m)
    (s : ∀ n, m ≤ n → Square (g.g n) (g.g (n+1))) :
    Grows (fun n => run (g.g n) (x n)) m :=
  fun _ e => (t e).run (s _ e) (le_trans b e)

lemma Seed.run (t : Seed x) (g : A ⇝ B) : Seed (fun n => run (g.g n) (x n)) := by
  filter_upwards [t, g.eventual, eventually_ge_atTop B.birth] using fun _ => SuccessiveCopies.run (g := g.g)

lemma tick_pack (a : A.birth ≤ n) (b : B.birth ≤ n)
    (x : X (A.obj n)) (y : X (B.obj n)) :
    tick (A := A ◇ B) (max_le a b) (x ⊠ y) = tick a x ⊠ tick b y := by
  change run (weaveG ⨟ (A.next a ⨷ B.next b)) ((x ⊠ y) ⊠ (x ⊠ y)) = _
  simp [run_seq, weaveG, wakeG, tick]

variable {z : ∀ n, X (B.obj n)}

lemma SuccessiveCopies.pack (t : SuccessiveCopies x n) (u : SuccessiveCopies z n) :
    SuccessiveCopies (A := A ◇ B) (fun j => x j ⊠ z j) n := by
  obtain ⟨a,h⟩ := t
  obtain ⟨b,e⟩ := u
  exact ⟨max_le a b, by rw [tick_pack a b, h, e]⟩

lemma Grows.pack (t : Grows x m) (u : Grows z m) :
    Grows (A := A ◇ B) (fun n => x n ⊠ z n) m :=
  fun _ e => (t e).pack (u e)

lemma Seed.pack (t : Seed x) (u : Seed z) : Seed (A := A ◇ B) (fun n => x n ⊠ z n) := by
  filter_upwards [t, u] using fun _ => SuccessiveCopies.pack

end

section
variable [∀ A, Nonempty (X A)]

/-- Extend a state on a single stage to a seed. -/
def plant (a : A.birth ≤ m) (x : X (A.obj m)) (n : ℕ) : X (A.obj n) :=
  if h : m ≤ n then
    Nat.leRec (motive := fun n _ => X (A.obj n))
      x (fun _ e => tick (le_trans a e)) h
  else Classical.ofNonempty

lemma plant_self (a : A.birth ≤ m) (x : X (A.obj m)) : plant a x m = x := by
  rw [plant, dite_eq_left le_rfl, Nat.leRec_self]

lemma grows_plant (a : A.birth ≤ m) (x : X (A.obj m)) :
    Grows (plant a x) m := by
  intro n h
  refine ⟨le_trans a h,?_⟩
  simp only [plant, dite_eq_left h, dite_eq_left (Nat.le_succ_of_le h)]
  rw [Nat.leRec_succ _ _ h]

end

lemma Grows.eventuallyEq (t : Grows x m) (u : Grows y m) (e : x m = y m) :
    ∀ᶠ n in atTop, x n = y n := by
  apply (eventually_ge_atTop m).mono
  intro n mn
  induction n, mn using Nat.le_induction with
  | base => exact e
  | succ n mn ih => rw [← (t.mono mn).tick, ← (u.mono mn).tick, ih]

variable [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X]

lemma dist_tick (a : A.birth ≤ m) (x y : X (A.obj m)) :
    dist (tick a x) (tick a y) = √2 * dist x y := by
  rw [tick, tick, dist_run]
  have h : 0 ≤ √2 * dist x y := by positivity
  apply (sq_eq_sq₀ dist_nonneg h).mp
  rw [sq_pack, mul_pow, Real.sq_sqrt (by norm_num), two_mul]

lemma Grows.dist (t : Grows x m) (u : Grows y m) (mn : m ≤ n) :
    shrink n * dist (x n) (y n) = shrink m * dist (x m) (y m) := by
  induction n, mn using Nat.le_induction with
  | base => rfl
  | succ n mn ih =>
    rw [← (t.mono mn).tick, ← (u.mono mn).tick, dist_tick, shrink_succ,
      ← mul_assoc, div_mul_cancel₀ _ (by positivity), ih]

lemma Seed.dist (t : Seed x) (u : Seed y) :
    ∃ d : ℝ, ∀ᶠ n in atTop, shrink n * dist (x n) (y n) = d := by
  obtain ⟨m,h,k⟩ := (t.eventually_grows.and u.eventually_grows).exists
  exact ⟨_, (eventually_ge_atTop m).mono fun _ => h.dist k⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.Reel
