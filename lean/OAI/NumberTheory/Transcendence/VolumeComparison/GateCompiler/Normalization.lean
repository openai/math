module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Primed
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Eval
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.GateEvaluation

/-!
# Normalization for seed expressions

Credits as in `Primed`. In particular:
* Rope/read_* method, and evaluation of the tree, based on
  Skip (Rope, Play);
* Rope/relabel lemmas: the tensor case similar to menu_tensor
  in Tail.SeedTree.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel CAT Presentation Circuit PeriodBounds

namespace Rope

variable {ι κ α β γ α' β' γ' : Type*}

lemma All.bi {x : Rope ι α} {y : Rope ι β} {f : α → β → γ}
    {P : α → Prop} {Q : β → Prop} {R : γ → Prop} (h : x.All P) (k : y.All Q)
    (j : ∀ a b, P a → Q b → R (f a b)) :
    (x.bi f y).All R :=
  (all_bi ..).mpr (h.imp fun a ha => k.imp fun b => j a b ha)

lemma All.map {x : Rope ι α} {f : α → β}
    {P : α → Prop} {Q : β → Prop} (h : x.All P)
    (j : ∀ a, P a → Q (f a)) :
    (x.map f).All Q :=
  (all_map ..).mpr (h.imp j)

variable {ρ : κ → ι}

/-- Relabel leaves and change index. -/
@[expose] def relabel (ρ : κ → ι) (f : α → α') : Rope ι α → Rope κ α'
  | .leaf a => .leaf (f a)
  | .seg u x y => .seg (u ∘ ρ) (x.relabel ρ f) (y.relabel ρ f)

variable {f : α → α'} {g : β → β'} {r : γ → γ'} {x : Rope ι α} {y : Rope ι β}

lemma map_relabel {p : α → β} {q : α' → β'}
    (h : ∀ a, q (f a) = g (p a)) :
    (x.relabel ρ f).map q = (x.map p).relabel ρ g := by
  induction x with
  | leaf => rw [relabel, map, map, relabel, h]
  | seg _ _ _ i j => rw [relabel, map, i, j, map, relabel]

lemma bi_relabel {p : α → β → γ} {q : α' → β' → γ'}
    (h : ∀ a b, q (f a) (g b) = r (p a b)) :
    (x.relabel ρ f).bi q (y.relabel ρ g) = (x.bi p y).relabel ρ r := by
  unfold bi
  induction x with
  | leaf a =>
    rw [relabel, bind, bind]
    exact map_relabel (h a)
  | seg _ _ _ i j => rw [relabel, bind, i, j, bind, relabel]

end Rope

namespace Seed

open PrimeAux

variable {ι : Type} {G : Reg ι → Type*} {X : Reg ι} {x : Seed G X}

lemma tree_stock (x : Seed G X) :
    (tree x).All (fun a => a.seed.Stock) := by
  induction x with
  | O => exact Stock.O _
  | ghz => exact Stock.ghz ..
  | flag => exact Stock.flag ..
  | seg _ _ _ i j => exact ⟨i, j⟩
  | tensor _ _ i j => rw [tree]; exact i.bi j fun _ _ => Stock.tensor
  | perm e _ i => rw [tree]; exact i.map fun _ => Stock.perm e
  | gate _ _ i => rw [tree]; exact i.map fun _ h => h

lemma normalize_primed (x : Seed G X) : x.normalize.Primed := by
  have h := tree_stock x
  unfold normalize
  generalize tree x = t at h ⊢
  induction t with
  | leaf => exact .gate _ h
  | seg _ _ _ i j => exact .seg _ (i h.1) (j h.2)

lemma tree_all {P : ∀ X, G X → Prop} (hx : x.All P) :
    (tree x).All (fun a => a.All P P) := by
  induction x with
  | O | ghz | flag => exact ⟨hx, Script.all_ident⟩
  | seg _ _ _ i j => exact ⟨i hx.1, j hx.2⟩
  | tensor _ _ i j =>
    rw [tree]
    exact (i hx.1).bi (j hx.2) fun _ _ ha hb => ⟨⟨ha.1, hb.1⟩, ha.2, hb.2⟩
  | perm _ _ i => rw [tree]; exact (i hx).map fun _ ha => ha
  | gate _ _ i => rw [tree]; exact (i hx.2).map fun _ ha => ⟨ha.1, ha.2, hx.1⟩

lemma All.normalize {P : ∀ X, G X → Prop} (hx : x.All P) :
    x.normalize.All P := by
  have h := tree_all hx
  unfold Seed.normalize
  generalize tree x = t at h ⊢
  induction t with
  | leaf => exact ⟨h.2, h.1⟩
  | seg _ _ _ i j => exact ⟨i h.1, j h.2⟩

lemma tree_fits {L} {P : (ι → ℝ) → Prop} (hx : x.Fits L P) :
    (tree x).All (fun a => a.seed.Fits L P) := by
  induction x with
  | O | ghz | flag => exact hx
  | seg _ _ _ i j => exact ⟨i hx.1, j hx.2⟩
  | tensor _ _ i j =>
    rw [tree]; exact (i hx.1).bi (j hx.2) fun _ _ ha hb => ⟨ha, hb⟩
  | perm _ _ i | gate _ _ i =>
    rw [tree]; exact (i hx).map fun _ ha => ha

lemma Fits.normalize {L} {P : (ι → ℝ) → Prop} (hx : x.Fits L P) :
    x.normalize.Fits L P := by
  have h := tree_fits hx
  unfold Seed.normalize
  generalize tree x = t at h ⊢
  induction t with
  | leaf => exact h
  | seg _ _ _ i j => exact ⟨i h.1, j h.2⟩

lemma Format.normalize {L B} (h : x.Format L B) :
    x.normalize.Format L B := Fits.normalize h

lemma Tepid.normalize {l L B} (h : x.Tepid l L B) :
    x.normalize.Tepid l L B := Fits.normalize h

lemma depth_tree {n : ℕ} (h : x.depth ≤ n) :
    (tree x).depth < 2 ^ n := by
  induction x generalizing n with
  | O | ghz | flag => exact Nat.two_pow_pos _
  | seg _ _ _ i j | tensor _ _ i j =>
    rw [depth] at h
    cases n with
    | zero => omega
    | succ n =>
      have ⟨hx, hy⟩ := max_le_iff.mp (Nat.le_of_succ_le_succ h)
      simp only [tree, Rope.depth_bi, Rope.depth, pow_succ]
      specialize i hx
      specialize j hy
      omega
  | perm _ _ i | gate _ _ i => rw [tree, Rope.depth_map]; exact i (by rw [depth] at h; omega)

lemma tree_depths (x : Seed G X) :
    (tree x).All (fun a => a.depth ≤ x.depth) := by
  induction x with
  | O | ghz | flag => exact Nat.le_refl 0
  | seg _ _ _ i j =>
    rw [depth]
    exact ⟨i.imp fun _ _ => by omega, j.imp fun _ _ => by omega⟩
  | tensor _ _ i j =>
    rw [tree, depth]
    exact i.bi j fun _ _ _ _ => by rw [Operand.depth_tensor]; omega
  | perm _ _ i =>
    rw [tree, depth]
    exact i.map fun _ _ => by rw [Operand.depth_perm]; omega
  | gate _ _ i =>
    rw [tree, depth]
    refine i.map fun a h => ?_
    simp only [append, Operand.depth, Script.depth] at h ⊢
    omega

lemma depth_normalize_le {n : ℕ} (h : x.depth ≤ n) :
    x.normalize.depth ≤ primeBound n := by
  have h' : (spell (tree x)).depth ≤ (tree x).depth + x.depth + 1 := by
    have k := tree_depths x
    generalize tree x = t at k ⊢
    induction t with
    | leaf a =>
      change max a.seed.depth a.finalGate.depth ≤ _ at k
      rw [spell, depth, Rope.depth]
      omega
    | seg _ _ _ i j =>
      specialize i k.1
      specialize j k.2
      rw [spell, depth, Rope.depth]
      omega
  exact h'.trans (Nat.succ_le_succ (Nat.add_le_add (depth_tree h).le h))

lemma normalize_map {F : Reg ι → Type*} (f : ∀ X, G X → F X) (x : Seed G X) :
    (x.map f).normalize = x.normalize.map f := by
  have h : tree (x.map f) = (tree x).relabel id (Operand.map f f) := by
    induction x with
    | O | ghz | flag => rfl
    | seg _ _ _ i j => rw [map, tree, tree, Rope.relabel, i, j]; rfl
    | tensor _ _ i j =>
      rw [map, tree, tree, i, j]
      exact Rope.bi_relabel (fun _ _ => rfl)
    | perm _ _ i | gate _ _ i =>
      rw [map, tree, tree, i]
      exact Rope.map_relabel (fun _ => rfl)
  rw [normalize, normalize, h]
  induction tree x with
  | leaf => rfl
  | seg _ _ _ i j => rw [Rope.relabel, spell, spell, map, i, j]; rfl

lemma shape_one_normalize (k : ℝ) (i : ι) (x : Seed G X) :
    x.normalize.shape_one k i = (x.shape_one k i).normalize := by
  have h : Shape.PrimeAux.tree (x.shape_one k i) =
      (tree x).relabel (fun _ => i) (fun a => (a.seed.shape_one k i, a.finalGate.shape)) := by
    induction x with
    | O | ghz | flag => rfl
    | seg _ _ _ l r =>
      rw [shape_one, Shape.PrimeAux.tree, tree, Rope.relabel, l, r]
      rfl
    | tensor _ _ l r =>
      rw [shape_one, Shape.PrimeAux.tree, tree, l, r]
      exact Rope.bi_relabel (fun _ _ => rfl)
    | perm _ _ l | gate _ _ l =>
      rw [shape_one, Shape.PrimeAux.tree, tree, l]
      exact Rope.map_relabel (fun _ => rfl)
  rw [normalize, Shape.normalize, h]
  induction tree x with
  | leaf => rfl
  | seg _ _ _ l r =>
    rw [spell, shape_one, Rope.relabel, Shape.PrimeAux.spell, l, r]
    rfl

lemma HasShape.normalize {k a} (h : x.HasShape k a) :
    x.normalize.HasShape k a.normalize :=
  fun i => by rw [shape_one_normalize, h i]

end Seed

namespace Seed.Shape

open Shape.PrimeAux

lemma Grounded.normalize {a : Shape} (ha : a.Grounded) :
    a.normalize.Grounded := by
  have h : (tree a).All (fun b => b.1.Grounded) := by
    induction a with
    | O | ghz | flag => exact ha
    | seg _ _ _ i j => exact ⟨i ha.1, j ha.2⟩
    | tensor _ _ i j =>
      rw [tree]
      exact (i ha.1).bi (j ha.2) fun _ _ l r => ⟨l, r⟩
    | perm _ i | gate _ _ i => rw [tree]; exact (i ha).map fun _ h => h
  unfold Shape.normalize
  generalize tree a = t at h ⊢
  induction t with
  | leaf => exact h
  | seg _ _ _ i j => exact ⟨i h.1, j h.2⟩

lemma bound_normalize_le (a : Shape) : a.normalize.bound ≤ a.bound := by
  have h : (tree a).All (fun b => b.1.bound ≤ a.bound) := by
    induction a with
    | O | ghz | flag => exact le_rfl
    | seg _ _ _ i j =>
      rw [bound]
      exact ⟨i.imp fun _ => le_max_of_le_left, j.imp fun _ => le_max_of_le_right⟩
    | tensor _ _ i j =>
      rw [tree, bound]
      exact i.bi j fun _ _ => max_le_max
    | perm _ i | gate _ _ i => rw [tree]; exact i.map fun _ h => h
  unfold Shape.normalize
  generalize tree a = t at h ⊢
  induction t with
  | leaf => exact h
  | seg _ _ _ i j => exact max_le (i h.1) (j h.2)

end Seed.Shape

namespace Seed

open PrimeAux

variable [OperatorBounds] {ι : Type} {G : Reg ι → Type*} {X : Reg ι}
    (C : PriceSystem ι) (σ : Program C.mood G)

private lemma read_tree (x : Seed G X) :
    (tree x).read C.U (Operand.eval C σ σ) = x.eval C σ := by
  induction x with
  | O | ghz | flag =>
    rw [tree, Rope.read]
    exact Script.play_ident ..
  | seg _ _ _ i j => rw [tree, Rope.read, i, j, eval]
  | tensor _ _ i j =>
    rw [tree, eval, ← i, ← j]
    apply Rope.read_bi
    · exact fun _ _ _ _ => pack_chord_right ..
    · exact pack_chord_left
    · exact .of_true fun _ => .of_true fun _ => Operand.eval_tensor ..
  | perm _ _ i =>
    rw [tree, eval, ← i, Rope.read_map]
    apply Rope.read_eq
    · exact (isometry_run _).map_chord
    · exact .of_true fun _ => Operand.eval_perm ..
  | gate _ _ i =>
    rw [tree, eval, ← i, Rope.read_map]
    apply Rope.read_eq
    · exact fun _ _ _ => Script.play_chord ..
    · exact .of_true fun _ => Script.play_seq ..

/-- Correctness of normalization, at all prices/gate realizations. -/
theorem eval_normalize (x : Seed G X) :
    x.normalize.eval C σ = x.eval C σ := by
  rw [normalize, ← read_tree C σ x]
  induction tree x with
  | leaf => rfl
  | seg _ _ _ i j => rw [spell, eval, Rope.read, i, j]

end Seed
end OAI.NumberTheory.Transcendence.VolumeComparison
