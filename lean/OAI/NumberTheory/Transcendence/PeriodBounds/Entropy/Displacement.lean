module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Base

/-!
Thermal permutation tests (§D4). Helpers and the commutator trick.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Hush

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Equiv

variable {A : Type → Type*} [Wires A] [∀ X, MetricSpace (A X)] [IsometricGates A]
variable {X Y Z W : Type}

-- tactic adapted from Schanuel.StateSpace.Defect as well
/-- Synthesizes a gate in goals of the form `run ?gate s = t` with assignable
metavariable `?gate` and states `s,t` made of the same atomic states (matches
occurrences greedily in case of repeats; see `state_circuit`). -/
scoped macro "route_wires" : tactic =>
  `(tactic| (state_circuit; first | exact self_seq_inv_cancel _ _ | rfl))

/-! ## Helpers: displacement and stability of gates -/

def toll (x : A X) (g : Perm X) : ℝ := dist (run g x) x

def Free (x : A X) (g : Perm X) : Prop := run g x = x

omit [∀ X, MetricSpace (A X)] [IsometricGates A] in
lemma run_trans (e : X ≃ Y) (d : Y ≃ Z) (x : A X) :
    run (e.trans d) x = run d (run e x) := run_seq e d x

omit [∀ X, MetricSpace (A X)] [IsometricGates A] in
lemma undo (e : X ≃ Y) (x : A X) :
    run e.symm (run e x) = x := run_inv e x

omit [∀ X, MetricSpace (A X)] [IsometricGates A] in
lemma undo' (e : X ≃ Y) (y : A Y) :
    run e (run e.symm y) = y := run_inv' e y

omit [∀ X, MetricSpace (A X)] [IsometricGates A] in
lemma free {x : A X} {g : Perm X} (h : run g x = x) : Free x g := h

omit [∀ X, MetricSpace (A X)] [IsometricGates A] in
lemma Free.eq {x : A X} {g : Perm X} (h : Free x g) : run g x = x := h

omit [IsometricGates A] in
lemma free_toll (x : A X) (g : Perm X) : Free x g ↔ toll x g = 0 :=
  dist_eq_zero.symm

omit [IsometricGates A] in
lemma free_of_le {x : A X} {g : Perm X} (h : toll x g ≤ 0) : Free x g :=
  (free_toll _ _).mpr (le_antisymm h dist_nonneg)

lemma toll_symm (x : A X) (g : Perm X) : toll x g.symm = toll x g := by
  unfold toll
  rw [← dist_run g (run _ _) x, undo', dist_comm]

lemma toll_trans (x : A X) (g h : Perm X) :
    toll x (g.trans h) ≤ toll x g + toll x h := by
  unfold toll
  rw [run_trans, ← dist_run h (run g _) x]
  exact dist_triangle ..

omit [∀ X, MetricSpace (A X)] [IsometricGates A] in
lemma run_target {x : A X} {y : A Y} {e : X ≃ Y} (he : run e x = y)
    (g : X ≃ Z) (h : Y ≃ Z) (k : ∀ p, g p = h (e p)) : run g x = run h y := by
  have : g = e.trans h := Equiv.ext k
  rw [this, run_trans, he]

omit [∀ X, MetricSpace (A X)] [IsometricGates A] in
lemma run_conjugate {x : A X} {y : A Y} {e : X ≃ Y} {g : X ≃ Z} {h : Y ≃ W}
    {d : Z ≃ W} (he : run e x = y) (k : ∀ p, d (g p) = h (e p)) :
    run d (run g x) = run h y := by
  rw [← run_trans]
  exact run_target he (g.trans d) h k

lemma toll_via {x : A X} {y : A Y} {g : Perm X} {h : Perm Y} {e : X ≃ Y}
    (he : run e x = y) (k : ∀ p, e (g p) = h (e p)) : toll x g = toll y h := by
  unfold toll
  rw [← dist_run e (run g _) x, run_conjugate he k, he]

lemma toll_pad (x : A X) (g : Perm X) (y : A Y) :
    toll (x ⊠ y) (prodCongr g (Equiv.refl Y)) = toll x g := by
  have : run (prodCongr g (Equiv.refl Y)) (x ⊠ y) = run g x ⊠ y := by
    state_circuit
    exact Equiv.ext fun _ => rfl
  unfold toll
  rw [this, dist_pack_right]

omit [∀ X, MetricSpace (A X)] [IsometricGates A] in
lemma run_prod (e : X ≃ Z) (d : Y ≃ W) (x : A X) (y : A Y) :
    run (prodCongr e d) (x ⊠ y) = run e x ⊠ run d y := by
  state_circuit
  exact Equiv.ext fun _ => rfl

namespace Free

variable {x : A X} {g : Perm X}

lemma inv (h : Free x g) : Free x g.symm := by
  rw [free_toll, toll_symm, ← free_toll]
  exact h

omit [∀ X, MetricSpace (A X)] [IsometricGates A] in
lemma trans (h : Free x g) {f : Perm X} (hf : Free x f) : Free x (g.trans f) := by
  rw [Free, run_trans, h.eq, hf.eq]

lemma via {y : A Y} {d : Perm Y} (hy : Free y d)
    {e : X ≃ Y} (he : run e x = y) (k : ∀ p, e (g p) = d (e p)) : Free x g := by
  rw [free_toll, toll_via he k, ← free_toll]
  exact hy

omit [∀ X, MetricSpace (A X)] [IsometricGates A] in
lemma same {f : Perm X} (hf : Free x f) (k : ∀ p, g p = f p) : Free x g := by
  rw [Equiv.ext k]
  exact hf

lemma pad (h : Free x g) (y : A Y) : Free (x ⊠ y) (prodCongr g (Equiv.refl Y)) := by
  rw [free_toll, toll_pad, ← free_toll]
  exact h

lemma unpad (y : A Y) (h : Free (x ⊠ y) (prodCongr g (Equiv.refl Y))) : Free x g := by
  rw [free_toll, toll_pad, ← free_toll] at h
  exact h

omit [∀ X, MetricSpace (A X)] [IsometricGates A] in
lemma pack (h : Free x g) {y : A Y} {d : Perm Y} (hy : Free y d) :
    Free (x ⊠ y) (prodCongr g d) :=
  (run_prod g d x y).trans (by rw [h.eq, hy.eq])

end Free

/-! ## The commutator trick -/

/-- The auxiliary label $Y$ (on state $y$) allows an echo:
if the original state $x$ can translate $Y$ by a function $f$ of its label,
and $Y$ controls an action $b$ preserving $f$, then we can apply the action
with parameter $f$. -/
lemma echo [AddCommGroup Y] {x : A X} (y : A Y) (f : X → Y) (b : Y → Perm X)
    (hf : Free (x ⊠ y) (shear f)) (hb : Free (y ⊠ x) (byKey b))
    (add : ∀ u v p, b (u+v) p = b u (b v p))
    (stable : ∀ u p, f (b u p) = f p)
    {g : Perm X} (k : ∀ p, g p = b (f p) p) :
    Free x g := by
  let d := prodComm X Y
  have h : Free (x ⊠ y) (d.trans ((byKey b).trans d.symm)) := by
    apply hb.via
    · route_wires
    · intro; rfl
  apply Free.unpad y
  apply (hf.inv.trans (h.trans (hf.trans h.inv))).same
  rintro ⟨p,q⟩
  simp [d, stable, k, add]

lemma relay [AddCommGroup Y] {x : A X} {y : A Y} (z : A Y) (f : X → Y)
    (send : Free (x ⊠ z) (shear f))
    (receive : Free (z ⊠ y) (shear id)) :
    Free (x ⊠ y) (shear f) := by
  apply echo z (fun p => f p.1) (fun u => prodCongr (Equiv.refl _) (Equiv.subRight u))
  · apply (send.pad y).via
    · route_wires
    · intro; rfl
  · apply (receive.pad x).via
    · route_wires
    · intro; rfl
  · simp [sub_sub, add_comm]
  · intros; rfl
  · intro; rfl
