module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Metric

/-!
# Density after padding

A condition on morphisms of rigs. A point of the target can be
approximated from the source, not necessarily on the original register
but on some tensor product with an auxiliary register — a spectator in
the approximation.

This density extends to finite configurations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

universe u v w

variable {R : Type u} [GateSystem R]
variable (X : R → Type v) (Y : R → Type w)
variable [Wires X] [∀ A, MetricSpace (X A)] [Wires Y] [∀ A, MetricSpace (Y A)]

structure Enlargement where
  send {A} : X A → Y A
  send_vac : send vac = vac
  send_run {A B} (g : A ⇝ B) (x) : send (run g x) = run g (send x)
  send_pack {A B} (x : X A) (y : X B) : send (x ⊠ y) = send x ⊠ send y
  dist_send {A} (x y : X A) : dist (send x) (send y) = dist x y
  dense {A} (y : Y A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B) (x : X (A ◇ B)), dist (y ⊠ send b) (send x) < ε

namespace Enlargement

attribute [simp] send_vac send_run send_pack dist_send

variable {X Y} (e : Enlargement X Y) {A B : R}

theorem isometry_send : Isometry (e.send : X A → Y A) :=
  Isometry.of_dist_eq e.dist_send

theorem send_inj {x y : X A} : e.send x = e.send y ↔ x = y :=
  e.isometry_send.injective.eq_iff

variable [IsometricGates Y]

/-- An approximation keeps its precision in any enlarged context. -/
theorem extend {C D : R} (y : Y A) (b : X B) (x : X (A ◇ B))
    (c : X C) (g : B ◇ C ⇝ D) :
    dist (y ⊠ e.send (run g (b ⊠ c)))
        (e.send (run (assocG ⨟ idG ⨷ g) (x ⊠ c))) =
      dist (y ⊠ e.send b) (e.send x) := by
  rw [send_run, send_pack, send_run, send_pack]
  have he : y ⊠ run g (e.send b ⊠ e.send c) =
      run (assocG ⨟ idG ⨷ g) ((y ⊠ e.send b) ⊠ e.send c) := by simp [run_seq]
  rw [he, dist_run, dist_pack_right]

theorem dense_finset {ι : Type*} {A : ι → R} (y : ∀ i, Y (A i))
    (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B), ∀ i ∈ s, ∃ x : X (A i ◇ B),
      dist (y i ⊠ e.send b) (e.send x) < ε := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨unitR, vac, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨B, b, hb⟩ := ih
    obtain ⟨C, c, x, hx⟩ := e.dense (y i) hε
    refine ⟨B ◇ C, b ⊠ c, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hs
    · rw [← run_swap c b]
      exact ⟨_, (e.extend _ c x b swapG).trans_lt hx⟩
    · obtain ⟨z, hz⟩ := hb j hs
      rw [← run_id (b ⊠ c)]
      exact ⟨_, (e.extend _ b z c idG).trans_lt hz⟩

theorem dense_many {ι : Type*} [Finite ι] {A : ι → R} (y : ∀ i, Y (A i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B) (x : ∀ i, X (A i ◇ B)),
      ∀ i, dist (y i ⊠ e.send b) (e.send (x i)) < ε := by
  let := Fintype.ofFinite ι
  obtain ⟨B,b,h⟩ := e.dense_finset y Finset.univ hε
  choose x hx using fun i => h i (Finset.mem_univ i)
  exact ⟨_, b, x, hx⟩

theorem dense_two {A C : R} (y : Y A) (z : Y C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B) (x : X (A ◇ B)) (w : X (C ◇ B)),
      dist (y ⊠ e.send b) (e.send x) < ε ∧ dist (z ⊠ e.send b) (e.send w) < ε := by
  let a : Bool → R := fun i => cond i A C
  let u (i : Bool) : Y (a i) := by cases i; exact z; exact y
  obtain ⟨B,b,f,h⟩ := e.dense_many u hε
  exact ⟨B, b, f true, f false, h true, h false⟩

include e in
theorem run_congr {g h : A ⇝ B}
    (heq : ∀ (C : R) (x : X (A ◇ C)), run (g ⨷ idG) x = run (h ⨷ idG) x)
    (y : Y A) :
    run g y = run h y := by
  apply dist_le_zero.mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨C,c,x,hx⟩ := e.dense y (half_pos hε)
  have he (k : A ⇝ B) :
      dist (run k y ⊠ e.send c) (e.send (run (k ⨷ idG) x)) < ε / 2 := by
    have hk : run k y ⊠ e.send c = run (k ⨷ idG) (y ⊠ e.send c) := by simp
    rw [hk, send_run, dist_run]
    exact hx
  have hg := he g
  rw [heq] at hg
  rw [← dist_pack_right _ _ (e.send c)]
  exact (dist_triangle_right ..).trans ((add_le_add hg.le (he h).le).trans_eq (add_halves _))

end Enlargement

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
