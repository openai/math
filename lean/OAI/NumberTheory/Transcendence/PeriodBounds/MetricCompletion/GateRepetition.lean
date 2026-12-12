module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.DiskInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.LipschitzExtension
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Repeating a gate at any offset

Perform a gate between two (possibly different) stages by doubling
the gate on every subsequent stage and extending continuously. All
identities reduce to gate identities at a single sufficiently late stage.
This covers e.g. changes in initial presentation before a chosen
base stage, shifting a birth, and refolding.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reel

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter

variable {R : Type 1} [GateSystem R] {X : R → Type 1} [Wires X]
variable {A B C D : Reel R} {m n k : ℕ}

section

def advance (a : A.birth ≤ m) (b : B.birth ≤ n)
    (g : A.obj m ⇝ B.obj n) : A.obj (m+1) ⇝ B.obj (n+1) :=
  invG (A.next a) ⨟ g ⨷ g ⨟ B.next b

def echo (a : A.birth ≤ m) (b : B.birth ≤ n)
    (g : A.obj m ⇝ B.obj n) : (i : ℕ) → (A.obj (m+i) ⇝ B.obj (n+i))
  | 0 => g
  | i+1 => advance (ahead a i) (ahead b i) (echo a b g i)

lemma advance_tick (a : A.birth ≤ m) (b : B.birth ≤ n)
    (g : A.obj m ⇝ B.obj n) (x : X (A.obj m)) :
    run (advance a b g) (tick a x) = tick b (run g x) := by
  simp [advance, tick, run_seq]

lemma echo_advance (a : A.birth ≤ m) (b : B.birth ≤ n)
    (g : A.obj m ⇝ B.obj n) (i : ℕ)
    (P : ∀ {m n}, A.birth ≤ m → B.birth ≤ n → (A.obj m ⇝ B.obj n) → Prop) :
    P (ahead a (i+1)) (ahead b (i+1)) (echo a b g (i+1)) →
    P (ahead (ahead a 1) i) (ahead (ahead b 1) i)
      (echo (ahead a 1) (ahead b 1) (advance a b g) i) := by
  induction i generalizing P with
  | zero => exact id
  | succ i ih =>
      exact ih (fun s t f => P (ahead s 1) (ahead t 1) (advance s t f))

end

variable [Coherent R]

lemma echo_id (a : A.birth ≤ m) (i : ℕ) : echo a a idG i = idG := by
  induction i with
  | zero => rfl
  | succ i ih => simp [echo, advance, ih]

lemma echo_seq (a : A.birth ≤ m) (b : B.birth ≤ n) (c : C.birth ≤ k)
    (f : A.obj m ⇝ B.obj n) (g : B.obj n ⇝ C.obj k) (i : ℕ) :
    echo a c (f ⨟ g) i = echo a b f i ⨟ echo b c g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      simp only [echo,ih]
      unfold advance
      circuit

lemma advance_par (a : A.birth ≤ m) (b : B.birth ≤ n)
    (c : C.birth ≤ m) (d : D.birth ≤ n)
    (f : A.obj m ⇝ B.obj n) (g : C.obj m ⇝ D.obj n) :
    advance (A := A ◇ C) (B := B ◇ D) (max_le a c) (max_le b d) (f ⨷ g) =
      advance a b f ⨷ advance c d g := by
  change advance (A := join A C) (B := join B D) _ _ _ = _
  dsimp +instances only [advance, join, weaveG, wakeG]
  circuit

lemma echo_par (a : A.birth ≤ m) (b : B.birth ≤ n)
    (c : C.birth ≤ m) (d : D.birth ≤ n)
    (f : A.obj m ⇝ B.obj n) (g : C.obj m ⇝ D.obj n) (i : ℕ) :
    echo (A := A ◇ C) (B := B ◇ D) (max_le a c) (max_le b d) (f ⨷ g) i =
      echo a b f i ⨷ echo c d g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      simp only [echo, ih]
      exact advance_par _ _ _ _ _ _

lemma Square.advance {f : A.obj m ⇝ B.obj m} {g : A.obj (m+1) ⇝ B.obj (m+1)}
    (s : Square f g) (a : A.birth ≤ m) (b : B.birth ≤ m) :
    Reel.advance a b f = g := by
  rw [Reel.advance, ← s a b, inv_seq_self_cancel]

lemma echo_gate (g : A ⇝ B) (a : A.birth ≤ m) (b : B.birth ≤ m)
    (s : ∀ n, m ≤ n → Square (g.g n) (g.g (n+1))) (i : ℕ) :
    echo a b (g.g m) i = g.g (m+i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [echo, ih]
      exact (s _ (Nat.le_add_right ..)).advance ..

open OAI.NumberTheory.Transcendence.Schanuel.CAT Topology
variable [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)]

lemma performing (a : A.birth ≤ m) (b : B.birth ≤ n) (g : A.obj m ⇝ B.obj n) :
    ∃ f : Rep X A → Rep X B, Continuous f ∧
      ∀ i x, f (put (ahead a i) x) = put (ahead b i) (run (echo a b g i) x) := by
  apply extend_ahead (C := shrink n / shrink m) (a := a)
  · intro i x
    rw [echo, advance_tick, put_tick]
  · exact div_nonneg (shrink_pos _).le (shrink_pos _).le
  · intro i x y
    rw [dist_put, dist_run, shrink_add, shrink_add, ← mul_assoc, ← mul_assoc,
      div_mul_cancel₀ _ (shrink_pos m).ne']

def perform (a : A.birth ≤ m) (b : B.birth ≤ n)
    (g : A.obj m ⇝ B.obj n) : Rep X A → Rep X B :=
  (performing a b g).choose

section
variable (a : A.birth ≤ m) (b : B.birth ≤ n) (g : A.obj m ⇝ B.obj n)

lemma continuous_perform : Continuous (perform (X := X) a b g) :=
  (performing a b g).choose_spec.1

lemma perform_ahead (i : ℕ) (x : X (A.obj (m+i))) :
    perform a b g (put (ahead a i) x) = put (ahead b i) (run (echo a b g i) x) :=
  (performing a b g).choose_spec.2 ..

lemma perform_put (x : X (A.obj m)) :
    perform a b g (put a x) = put b (run g x) :=
  perform_ahead a b g 0 x

lemma wMap_perform [∀ A, Space (X A)] [∀ A, WSpace (X A)] [PreservesInterpolation X] :
    WMap (perform (X := X) a b g) := by
  apply wMap_of_put (continuous_perform ..)
  apply (eventually_ge_atTop m).mono
  intro k mk h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le mk
  have e : perform (X := X) a b g ∘ put h = put (ahead b i) ∘ run (echo a b g i) :=
    funext fun _ => perform_ahead ..
  rw [e]
  exact (wMap_put _).comp (PreservesInterpolation.wMap_run _)

lemma perform_lim (p : Rep X A) :
    Tendsto (fun i => put (ahead b i) (run (echo a b g i) (render p (m+i)))) atTop
      (𝓝 (perform a b g p)) :=
  (((continuous_perform a b g).tendsto p).comp ((model_render p).ahead a)).congr
    (fun _ => perform_ahead ..)

lemma dist_perform (p q : Rep X A) :
    dist (perform a b g p) (perform a b g q) = shrink n / shrink m * dist p q := by
  refine tendsto_nhds_unique ((perform_lim a b g p).dist (perform_lim a b g q))
    (((((model_render p).ahead a).dist ((model_render q).ahead a)).const_mul _).congr ?_)
  intro i
  rw [dist_put, dist_put, dist_run, shrink_add, shrink_add, ← mul_assoc, ← mul_assoc,
    div_mul_cancel₀ _ (shrink_pos m).ne']

lemma perform_advance :
    perform (ahead a 1) (ahead b 1) (advance a b g) = perform (X := X) a b g := by
  funext p
  refine test_ahead (ahead a 1) (continuous_perform ..) (continuous_perform ..) ?_ p
  intro i x
  rw [perform_ahead]
  symm
  exact echo_advance a b g i
    (fun r s f => ∀ y, perform (X := X) a b g (put r y) = put s (run f y))
    (perform_ahead a b g (i+1)) x

lemma perform_echo (i : ℕ) :
    perform (ahead a i) (ahead b i) (echo a b g i) = perform (X := X) a b g := by
  induction i with
  | zero => rfl
  | succ i ih => rw [echo]; exact (perform_advance ..).trans ih

lemma perform_id (p : Rep X A) : perform a a idG p = p :=
  test_ahead a (continuous_perform ..) continuous_id'
    (fun i x => by rw [perform_ahead, echo_id, run_id]) p

end

lemma perform_seq (a : A.birth ≤ m) (b : B.birth ≤ n) (c : C.birth ≤ k)
    (f : A.obj m ⇝ B.obj n) (g : B.obj n ⇝ C.obj k) (p : Rep X A) :
    perform a c (f ⨟ g) p = perform b c g (perform a b f p) := by
  refine test_ahead a (continuous_perform ..)
    ((continuous_perform ..).comp (continuous_perform ..)) ?_ p
  intro i x
  rw [Function.comp_apply, perform_ahead, perform_ahead, perform_ahead, echo_seq a b c, run_seq]

lemma perform_gate (g : A ⇝ B) (a : A.birth ≤ m) (b : B.birth ≤ m)
    (s : ∀ n, m ≤ n → Square (g.g n) (g.g (n+1))) (p : Rep X A) :
    perform a b (g.g m) p = run g p := by
  refine test_ahead a (continuous_perform ..) (continuous_run _) ?_ p
  intro i x
  rw [perform_ahead, echo_gate g a b s]
  exact put_run g _ _ (fun _ e => s _ ((Nat.le_add_right ..).trans e)) _

def tour (a : A.birth ≤ m) (b : B.birth ≤ n) (g : A.obj m ⇝ B.obj n) :
    Rep X A ≃ Rep X B where
  toFun := perform a b g
  invFun := perform b a (invG g)
  left_inv _ := by rw [← perform_seq, self_seq_inv, perform_id]
  right_inv _ := by rw [← perform_seq, inv_seq_self, perform_id]

lemma perform_par (a : A.birth ≤ m) (b : B.birth ≤ n)
    (c : C.birth ≤ m) (d : D.birth ≤ n)
    (f : A.obj m ⇝ B.obj n) (g : C.obj m ⇝ D.obj n) (p : Rep X A) (q : Rep X C) :
    perform (A := A ◇ C) (B := B ◇ D) (max_le a c) (max_le b d) (f ⨷ g) (p ⊠ q) =
      perform a b f p ⊠ perform c d g q := by
  apply tendsto_nhds_unique _ ((continuous_pack.tendsto _).comp
    ((perform_lim a b f p).prodMk_nhds (perform_lim c d g q)))
  apply Tendsto.congr _
    (((continuous_perform ..).tendsto _).comp
      (((model_render p).pack (model_render q)).ahead (max_le a c)))
  intro i
  simp only [Function.comp_apply]
  rw [perform_ahead, echo_par a b c d, run_par, put_pack (ahead b i) (ahead d i)]

end OAI.NumberTheory.Transcendence.PeriodBounds.Reel
