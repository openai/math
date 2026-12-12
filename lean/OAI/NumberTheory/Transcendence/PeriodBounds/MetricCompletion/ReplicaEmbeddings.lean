module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.IsometricEmbeddings
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitInsertion

/-!
# Action of isometric embeddings on replicas

Another application of extend_ahead (cf. Perform).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.WireEmbedding

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel

variable {R : Type 1} [GateSystem R] [Coherent R]
variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)]
variable {Y : R → Type 1} [Wires Y] [∀ A, MetricSpace (Y A)] [IsometricGates Y] [Nice Y] [∀ A, Nonempty (Y A)]
variable {A B : Reel R} {m n : ℕ} (f : WireEmbedding X Y)

lemma moving (A : Reel R) :
    ∃ F : Rep X A → Rep Y A, Continuous F ∧
      ∀ {n} (h : A.birth ≤ n) x, F (put h x) = put h (f.send x) := by
  have a := le_refl A.birth
  obtain ⟨F,c,e⟩ := extend_ahead a (fun i x => put (ahead a i) (f.send x))
    (by
      intro i x
      have l : f.send (tick (ahead a i) x) = tick (ahead a i) (f.send x) := by simp [tick]
      rw [l, put_tick])
    zero_le_one (by intros; rw [dist_put, dist_send, one_mul])
  refine ⟨F,c,?_⟩
  intro n h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  exact e i

def move : Rep X A → Rep Y A := (f.moving A).choose

lemma continuous_move : Continuous (f.move (A := A)) := (f.moving A).choose_spec.1

lemma move_put (a : A.birth ≤ m) (x : X (A.obj m)) :
    f.move (put a x) = put a (f.send x) := (f.moving A).choose_spec.2 ..

lemma model_move {p : Rep X A} {x : ∀ n, X (A.obj n)} (h : Model x p) :
    Model (fun n => f.send (x n)) (f.move p) := by
  apply ((f.continuous_move.tendsto _).comp h.tendsto).congr'
  filter_upwards [eventually_ge_atTop A.birth] with n a
  rw [Function.comp_apply, place_of_le a, place_of_le a, move_put]

def reel : WireEmbedding (Rep X) (Rep Y) where
  send := f.move
  send_vac :=
    (f.model_move model_vac).unique (model_vac.congr (.of_forall fun _ => f.send_vac.symm))
  send_run g p :=
    (f.model_move ((model_render p).run g)).unique
      (((f.model_move (model_render p)).run g).congr
        (.of_forall fun _ => (f.send_run ..).symm))
  send_pack p q :=
    (f.model_move ((model_render p).pack (model_render q))).unique
      (((f.model_move (model_render p)).pack (f.model_move (model_render q))).congr
        (.of_forall fun _ => (f.send_pack ..).symm))
  dist_send p q := tendsto_nhds_unique
    (by simpa only [f.dist_send] using
      (f.model_move (model_render p)).dist (f.model_move (model_render q)))
    ((model_render p).dist (model_render q))

lemma model_reel_send {p : Rep X A} {x : ∀ n, X (A.obj n)} (h : Model x p) :
    Model (fun n => f.send (x n)) (f.reel.send p) :=
  f.model_move h

@[simp] lemma reel_send_put (a : A.birth ≤ m) (x : X (A.obj m)) :
    f.reel.send (put a x) = put a (f.send x) :=
  f.move_put ..

lemma reel_send_perform (a : A.birth ≤ m) (b : B.birth ≤ n) (g : A.obj m ⇝ B.obj n) :
    ∀ p, f.reel.send (perform a b g p) = perform a b g (f.reel.send p) :=
  test_ahead a (f.reel.continuous_send.comp (continuous_perform ..))
    ((continuous_perform ..).comp f.reel.continuous_send) (by
      intros
      rw [perform_ahead, reel_send_put, reel_send_put, perform_ahead, send_run])

lemma reel_send_emit (a : A.birth ≤ m) (p : Rep X (A ◇ A)) :
    f.reel.send (emit a p) = emit a (f.reel.send p) :=
  f.reel_send_perform ..

variable [∀ A, Space (X A)] [∀ A, WSpace (X A)] [PreservesInterpolation X]
variable [∀ A, Space (Y A)] [∀ A, WSpace (Y A)] [PreservesInterpolation Y]

lemma drip_reel (h : f.PreservesMeans) : f.reel.PreservesMeans := by
  intro A
  apply wMap_of_put f.reel.continuous_send
  apply Eventually.of_forall
  intro n a
  rw [show f.reel.send ∘ put a = put a ∘ f.send from funext fun _ => reel_send_put ..]
  exact (wMap_put a).comp h

end OAI.NumberTheory.Transcendence.PeriodBounds.WireEmbedding
