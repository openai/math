module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CappedStates

/-!
# Expressions for residue preparation

For *Arithmetic estimates* Proposition K2prepare. Strictly positive temperature
isn't required: `tile X t` uses bottom zero and top `max t 0`.
`src`: recentered source; `seg`: interpolation; `perm`: run
a relabeling; `tensor`: wire product.

* `Pot` is many-sorted (wire alphabet); `ResidueForm` remembers the exact
  operations, temperatures and fractions, forgetting only the alphabets
  and actual label bijections.
* `SeedExpr` is for auxiliaries: known templates (or tensors/permutations
  of known templates). Again exact form.
* Syntax finite, though operation counts can get huge!

Cf. `VolumeComparison.Skip.Syntax`; related idioms. That is the arithmetic
expression syntax at cloud level with gates;
here we're directly in recentered geometry, registers not through-cloud,
no modes yet, input port.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval Alphabet

inductive ResidueForm
  | src
  | tile (t : ℝ)
  | tensor (a b : ResidueForm)
  | perm (a : ResidueForm)
  | seg (u : I) (a b : ResidueForm)

namespace ResidueForm

/-- Leaf occurrences, including `src`. -/
@[simp] def leaves : ResidueForm → ℕ
  | .src | .tile _ => 1
  | .perm p => p.leaves
  | .tensor p q | .seg _ p q => p.leaves + q.leaves

theorem leaves_pos (p : ResidueForm) : 0 < p.leaves := by
  induction p <;> simp only [leaves] <;> omega

@[simp] def temp : ResidueForm → ℝ
  | .src => 0
  | .tile t => max t 0
  | .perm p => p.temp
  | .tensor p q | .seg _ p q => max p.temp q.temp

theorem temp_nonneg (p : ResidueForm) : 0 ≤ p.temp := by
  induction p <;> simp [*]

/-- Substitute second form for `src` in first. -/
@[simp] def feed : ResidueForm → ResidueForm → ResidueForm
  | .src, x => x
  | .tile t, _ => .tile t
  | .perm p, x => .perm (p.feed x)
  | .tensor p q, x => .tensor (p.feed x) (q.feed x)
  | .seg u p q, x => .seg u (p.feed x) (q.feed x)

end ResidueForm

variable [Digit]

inductive Pot (Z : Type) [Alphabet Z] : (X : Type) → [Alphabet X] → Type 1
  | src : Pot Z Z
  | tile (X : Type) [Alphabet X] (t : ℝ) : Pot Z X
  | tensor {X Y : Type} [Alphabet X] [Alphabet Y] (p : Pot Z X) (q : Pot Z Y) : Pot Z (X × Y)
  | perm {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) (p : Pot Z X) : Pot Z Y
  | seg {X : Type} [Alphabet X] (u : I) (p q : Pot Z X) : Pot Z X

variable {Z : Type} [Alphabet Z]

namespace Pot

@[simp] def form : {X : Type} → [Alphabet X] → Pot Z X → ResidueForm
  | _, _, .src => .src
  | _, _, @tile (_) _ (_) _ (_) t => .tile t
  | _, _, @tensor (_) _ (_) _ _ (_) (_) p q => .tensor p.form q.form
  | _, _, @perm (_) _ (_) _ _ (_) (_) _ p => .perm p.form
  | _, _, @seg (_) _ (_) _ (_) u p q => .seg u p.form q.form

@[simp] def eval {A : Arena} (G : Glow A) (z : G Z) :
    {X : Type} → [Alphabet X] → Pot Z X → G X
  | _, _, .src => z
  | _, _, @tile (_) _ (_) _ (_) t => G.tile _ (max t 0)
  | _, _, @tensor (_) _ (_) _ _ (_) (_) p q => p.eval G z ⊠ q.eval G z
  | _, _, @perm (_) _ (_) _ _ (_) (_) e p => run e (p.eval G z)
  | _, _, @seg (_) _ (_) _ (_) u p q => chord (p.eval G z) (q.eval G z) u

@[simp] def feed {U : Type} [Alphabet U] :
    {X : Type} → [Alphabet X] → Pot Z X → Pot U Z → Pot U X
  | _, _, .src, u => u
  | _, _, @tile (_) _ (_) _ (_) t, _ => .tile _ t
  | _, _, @tensor (_) _ (_) _ _ (_) (_) p q, u => .tensor (p.feed u) (q.feed u)
  | _, _, @perm (_) _ (_) _ _ (_) (_) e p, u => .perm e (p.feed u)
  | _, _, @seg (_) _ (_) _ (_) t p q, u => .seg t (p.feed u) (q.feed u)

variable {U X : Type} [Alphabet U] [Alphabet X]

@[simp] theorem form_feed (p : Pot Z X) (a : Pot U Z) :
    (p.feed a).form = p.form.feed a.form := by
  induction p <;> simp [*]

@[simp] theorem eval_feed {A : Arena} (G : Glow A) (u : G U) (p : Pot Z X) (a : Pot U Z) :
    (p.feed a).eval G u = p.eval G (a.eval G u) := by
  induction p <;> simp [*]

theorem dist_eval {A : Arena} (G : Glow A) (z z' : G Z) (p : Pot Z X) :
    dist (p.eval G z) (p.eval G z') ≤ p.form.leaves * dist z z' := by
  induction p with
  | src => simp
  | tile => simp
  | tensor p q h k =>
    rw [eval, eval, form, ResidueForm.leaves, Nat.cast_add, add_mul]
    exact (dist_pack_le ..).trans (add_le_add h k)
  | perm e p h => simpa using h
  | seg u p q h k =>
    rw [eval, eval, form, ResidueForm.leaves, Nat.cast_add, add_mul]
    apply (dist_chord_le ..).trans
    exact add_le_add
      ((mul_le_of_le_one_left dist_nonneg <| sub_le_self _ u.2.1).trans h)
      ((mul_le_of_le_one_left dist_nonneg u.2.2).trans k)

/-- Width bound for all subexpressions (including root). -/
def Narrow (w : ℝ) : {Y : Type} → [Alphabet Y] → Pot Z Y → Prop
  | _, _, .src => width Z ≤ w
  | _, _, @tile (_) _ (_) Y (_) _ => width Y ≤ w
  | _, _, @tensor (_) _ (_) X Y (_) (_) p q =>
      width (X × Y) ≤ w ∧ Narrow w p ∧ Narrow w q
  | _, _, @perm (_) _ (_) _ Y (_) (_) _ p => width Y ≤ w ∧ Narrow w p
  | _, _, @seg (_) _ (_) X (_) _ p q => width X ≤ w ∧ Narrow w p ∧ Narrow w q

theorem narrow (p : Pot Z X) {w : ℝ} (h : width X ≤ w) : p.Narrow w := by
  induction p with
  | src => exact h
  | tile => exact h
  | tensor p q ih ik =>
    rw [Narrow]; refine ⟨h, ih ?_, ik ?_⟩
    · rw [width_prod] at h
      exact (le_add_of_nonneg_right (width_nonneg _)).trans h
    · rw [width_prod] at h
      exact (le_add_of_nonneg_left (width_nonneg _)).trans h
  | perm e p ih => rw [Narrow]; exact ⟨h, ih ((width_congr e).trans_le h)⟩
  | seg u p q ih ik => rw [Narrow]; exact ⟨h, ih h, ik h⟩

end Pot

/-- Expressions without inputs or segments. -/
inductive SeedExpr : (X : Type) → [Alphabet X] → Type 1
  | tile (X : Type) [Alphabet X] (t : ℝ) : SeedExpr X
  | tensor {X Y : Type} [Alphabet X] [Alphabet Y]
      (a : SeedExpr X) (b : SeedExpr Y) : SeedExpr (X × Y)
  | perm {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) (a : SeedExpr X) : SeedExpr Y

namespace SeedExpr

@[simp] def form : {X : Type} → [Alphabet X] → SeedExpr X → ResidueForm
  | _, _, @tile (_) _ (_) t => .tile t
  | _, _, @tensor (_) _ _ (_) (_) a b => .tensor a.form b.form
  | _, _, @perm (_) _ _ (_) (_) _ a => .perm a.form

@[simp] def eval {A : Arena} (G : Glow A) : {X : Type} → [Alphabet X] → SeedExpr X → G X
  | _, _, @tile (_) _ (_) t => G.tile _ (max t 0)
  | _, _, @tensor (_) _ _ (_) (_) a b => a.eval G ⊠ b.eval G
  | _, _, @perm (_) _ _ (_) (_) e a => run e (a.eval G)

variable (Z) {X : Type} [Alphabet X]

@[simp] def pot : {Y : Type} → [Alphabet Y] → SeedExpr Y → Pot Z Y
  | _, _, @tile (_) _ (_) t => .tile _ t
  | _, _, @tensor (_) _ _ (_) (_) a b => .tensor (a.pot) (b.pot)
  | _, _, @perm (_) _ _ (_) (_) e a => .perm e (a.pot)

@[simp] theorem form_pot (a : SeedExpr X) : (a.pot Z).form = a.form := by
  induction a <;> simp [*]

variable {Z}

@[simp] theorem eval_pot {A : Arena} (G : Glow A) (z : G Z) (a : SeedExpr X) :
    (a.pot Z).eval G z = a.eval G := by
  induction a <;> simp [*]

end SeedExpr

/-! ## Making room for known auxiliary states

When a source is available only along with a known auxiliary, any Pot can
still be run. New output has a known auxiliary too. The resulting syntax
and new auxiliary have forms depending only on old forms. No dilution.
-/

@[simp] def ResidueForm.spill : ResidueForm → ResidueForm → ResidueForm
  | .src, a | .tile _, a => a
  | .perm p, a => p.spill a
  | .tensor p q, a | .seg _ p q, a => .tensor (p.spill a) (q.spill a)

@[simp] def ResidueForm.pad : ResidueForm → ResidueForm → ResidueForm
  | .src, _ => .src
  | .tile t, a => .tensor (.tile t) a
  | .perm p, a => .perm (p.pad a)
  | .tensor p q, a => .perm (.tensor (p.pad a) (q.pad a))
  | .seg u p q, a => .seg u (.perm (.tensor (p.pad a) (q.spill a)))
      (.perm (.tensor (q.pad a) (p.spill a)))

theorem Pot.pad {X U : Type} [Alphabet X] [Alphabet U]
    (p : Pot Z X) (a : SeedExpr U) :
    ∃ (V : Type) (_ : Alphabet V) (b : SeedExpr V) (q : Pot (Z × U) (X × V)),
      width V = p.form.leaves * width U ∧
      b.form = p.form.spill a.form ∧ q.form = p.form.pad a.form ∧
      ∀ {A : Arena} (G : Glow A) (z : G Z),
        q.eval G (z ⊠ a.eval G) = p.eval G z ⊠ b.eval G := by
  induction p with
  | src => exact ⟨U, inferInstance, a, .src, by simp⟩
  | tile X t =>
    exact ⟨U, inferInstance, a, .tensor (.tile X t) (a.pot _), by simp⟩
  | @tensor X Y _ _ p₁ p₂ ih ik =>
    obtain ⟨V, _, b, q, v, vb, vq, h⟩ := ih
    obtain ⟨W, _, c, r, w, wc, wr, k⟩ := ik
    -- weaveG as in OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle
    let gate : (X ◇ V) ◇ Y ◇ W ⇝ (X ◇ Y) ◇ V ◇ W :=
      invG assocG ⨟ (assocG ⨟ idG ⨷ swapG ⨟ invG assocG) ⨷ idG ⨟ assocG
    refine ⟨V × W, inferInstance, .tensor b c, .perm gate (.tensor q r),
      by simp [v, w, add_mul], by simp [vb, wc], by simp [vq, wr], ?_⟩
    intro A G z
    simp [h, k, gate]
    erw [run_seq, run_seq, run_inv_assoc, run_par, run_seq, run_seq, run_id, run_assoc,
      run_par, run_id, run_swap, run_inv_assoc, run_assoc]
  | @perm X Y _ _ e p ih =>
    obtain ⟨V, _, b, q, v, vb, vq, h⟩ := ih
    let g : X ◇ V ⇝ Y ◇ V := (e : X ⇝ Y) ⨷ idG
    refine ⟨V, inferInstance, b, .perm g q, v, vb, by simp [vq], ?_⟩
    intro A G z
    simp [h, g]
    erw [run_par, run_id]
  | @seg X _ u p₁ p₂ ih ik =>
    obtain ⟨V, _, b, q, v, vb, vq, h⟩ := ih
    obtain ⟨W, _, c, r, w, wc, wr, k⟩ := ik
    let g : (X ◇ V) ◇ W ⇝ X ◇ V ◇ W := assocG
    let f : (X ◇ W) ◇ V ⇝ X ◇ V ◇ W := assocG ⨟ idG ⨷ swapG
    refine ⟨V × W, inferInstance, .tensor b c, .seg u (.perm g (.tensor q (c.pot _)))
      (.perm f (.tensor r (b.pot _))),
      by simp [v, w, add_mul], by simp [vb, wc], by simp [vb, wc, vq, wr], ?_⟩
    intro A G z
    simp [h, k, f, g]
    erw [run_assoc, run_seq, run_assoc, run_par, run_swap, run_id]
    exact ((isometry_pack_right (b.eval G ⊠ c.eval G)).map_chord
      (p₁.eval G z) (p₂.eval G z) u).symm

end OAI.NumberTheory.Transcendence.PeriodBounds
