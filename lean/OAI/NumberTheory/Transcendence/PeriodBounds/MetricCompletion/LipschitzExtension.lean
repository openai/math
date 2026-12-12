module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Model

/-!
# Extending Lipschitz maps out of replica completion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reel

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology

variable {R : Type 1} [GateSystem R] [Coherent R]
variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)]
variable {A B : Reel R}
variable {m : ℕ}

/-- Inequality after advancing. -/
lemma ahead {a : ℕ} (h : a ≤ m) (i : ℕ) : a ≤ m+i := h.trans (Nat.le_add_right ..)

lemma Model.ahead (a : A.birth ≤ m) {x : ∀ n, X (A.obj n)} {p : Rep X A}
    (h : Model x p) :
    Tendsto (fun i => put (ahead a i) (x (m+i))) atTop (𝓝 p) :=
  (h.tendsto.comp (tendsto_add_atTop_nat m)).congr
    (fun i => by rw [Function.comp_apply, Nat.add_comm, place_of_le (Reel.ahead a i)])

/-- Agreement of continuous functions can be tested stagewise. -/
lemma test_ahead {Y : Type*} [TopologicalSpace Y] [T2Space Y] (a : A.birth ≤ m)
    {f g : Rep X A → Y} (cf : Continuous f) (cg : Continuous g)
    (h : ∀ i x, f (put (ahead a i) x) = g (put (ahead a i) x))
    (p : Rep X A) : f p = g p := by
  have t := (model_render p).ahead a
  exact tendsto_nhds_unique (((cf.tendsto p).comp t).congr fun i => h i _) ((cg.tendsto p).comp t)

/-- Extend a stagewise compatible uniformly Lipschitz family. -/
lemma extend_ahead {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (a : A.birth ≤ m) (f : ∀ i, X (A.obj (m+i)) → Y)
    (comm : ∀ i x, f (i+1) (tick (ahead a i) x) = f i x)
    {C : ℝ} (hC : 0 ≤ C)
    (lip : ∀ i x y, dist (f i x) (f i y) ≤ C * (shrink (m+i) * dist x y)) :
    ∃ F : Rep X A → Y, Continuous F ∧ ∀ i x, F (put (ahead a i) x) = f i x := by
  let D := Σ i, X (A.obj (m+i))
  let p (d : D) := put (ahead a d.1) d.2
  let g (d : D) := f d.1 d.2
  have dp : DenseRange p := by
    intro z
    apply isClosed_closure.mem_of_tendsto ((model_render z).ahead a)
    exact Eventually.of_forall fun i => subset_closure ⟨⟨_, _⟩, rfl⟩
  let : PseudoMetricSpace D := .induced p inferInstance
  have ui : IsUniformInducing p :=
    (Isometry.of_dist_eq (f := p) fun _ _ => rfl).isUniformInducing
  have bound (i j) (ij : i ≤ j) (x y) : dist (f i x) (f j y) ≤
      C * dist (put (ahead a i) x) (put (ahead a j) y) := by
    induction ij using Nat.decreasingInduction with
    | self => rw [dist_put]; exact lip ..
    | @of_succ i _ ih =>
      have e := ih (tick (ahead a i) x)
      rw [comm, put_tick] at e
      exact e
  have uc : UniformContinuous g := by
    apply LipschitzWith.uniformContinuous (K := ⟨C,hC⟩)
    apply LipschitzWith.of_dist_le_mul
    rintro ⟨i,x⟩ ⟨j,y⟩
    rcases le_total i j with h|h
    · exact bound i j h x y
    · rw [dist_comm, dist_comm (α := D)]
      exact bound j i h y x
  exact ⟨_, (uniformContinuous_uniformly_extend ui dp uc).continuous,
    fun i x => uniformly_extend_of_ind ui dp uc (⟨i,x⟩ : D)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.Reel
