module

public import OAI.NumberTheory.Langlands.Shape.ShapeColumn
public import OAI.NumberTheory.Langlands.Shape.ColumnTensor
public import OAI.NumberTheory.Langlands.Shape.ShapeBoxBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Kernel presentations on a tree shape
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Shape

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] {s t : Shape} {X Y : s.pos → C}

variable {J : Type*} [Finite J]

/-- A presentation at position `i`: a family of arrows defining the predicate on that
position. On the spectators we extend it by arbitrary monomorphisms constant in `J`. -/
structure Presents (i : s.pos) (p : Sb (copies J (X i))) (f : J → ∀ k, Mor (X k) (Y k)) :
    Prop where
  active : p = (bipro.desc (fun j => f j i)).ker
  spectators (k : s.pos) (hne : k ≠ i) : ∃ g : Mor (X k) (Y k), g.Monic ∧ ∀ j, f j k = g

omit [Tensor C] in
theorem exists_presents (i : s.pos) (p : Sb (copies J (X i))) :
    ∃ (Y : s.pos → C) (f : J → ∀ k, Mor (X k) (Y k)), Presents i p f := by
  classical
  let data (k : s.pos) := Σ Z, J → Mor (X k) Z
  obtain ⟨Y, f, hf⟩ := p.exists_ker_desc
  let a : ∀ k, data k := fun k => ⟨X k, fun _ => aid _⟩
  let b := Function.update a i (show data i from ⟨Y, f⟩)
  refine ⟨fun k => (b k).1, fun j k => (b k).2 j, ?_, ?_⟩
  · have e : b i = ⟨Y,f⟩ := Function.update_self ..
    change p = (bipro.desc (b i).2).ker
    rw [e]; exact hf
  · intro k hk
    have e : b k = a k := Function.update_of_ne hk _ _
    rw [e]
    exact ⟨aid (X k), by intro a b e; simpa using e, fun _ => rfl⟩

variable [TensorExact C]

omit [Finite J] in
private theorem spectators_map (f : J → ∀ k, Mor (X k) (Y k))
    (h : ∀ k, ∃ g : Mor (X k) (Y k), g.Monic ∧ ∀ j, f j k = g) :
    ∃ g : Mor (s.eval X) (s.eval Y), g.Monic ∧ ∀ j, s.map (f j) = g := by
  choose g hg hfg using h
  exact ⟨s.map g, monic_map hg, fun j => congrArg s.map (funext fun k => hfg k j)⟩

theorem Presents.column {i : s.pos} {p : Sb (copies J (X i))}
    {f : J → ∀ k, Mor (X k) (Y k)} (h : Presents i p f) :
    s.column X i p = (bipro.desc (fun j => s.map (f j))).ker := by
  induction s with
  | one => exact Empty.elim i
  | leaf => exact h.active
  | pair s t l r =>
    cases i with
    | inl i =>
      have hl : Presents (s := s) (X := fun k => X (.inl k)) i p (fun j k => f j (.inl k)) :=
        ⟨h.active, fun k hk => h.spectators _ (fun e => hk (Sum.inl.inj e))⟩
      obtain ⟨g, hg, eg⟩ := spectators_map (s := t) (fun j k => f j (.inr k))
        (fun k => h.spectators _ Sum.inr_ne_inl)
      rw [column_pair_inl, l hl, tRight_columns_ker_desc _ hg]
      simp only [map_pair, eg]
    | inr i =>
      have hr : Presents (s := t) (X := fun k => X (.inr k)) i p (fun j k => f j (.inr k)) :=
        ⟨h.active, fun k hk => h.spectators _ (fun e => hk (Sum.inr.inj e))⟩
      obtain ⟨g, hg, eg⟩ := spectators_map (s := s) (fun j k => f j (.inl k))
        (fun k => h.spectators _ Sum.inl_ne_inr)
      rw [column_pair_inr, r hr, tLeft_columns_ker_desc hg]
      simp only [map_pair, eg]

theorem column_pull (f : ∀ k, Mor (X k) (Y k)) (i : s.pos)
    (hf : ∀ k, k ≠ i → (f k).Monic) (p : Sb (copies J (Y i))) :
    s.column X i ((bipro.map (fun _ : J => f i)).pull p) =
      (bipro.map (fun _ : J => s.map f)).pull (s.column Y i p) := by
  obtain ⟨Z, g, pg⟩ := exists_presents i p
  rw [pg.column, Sb.pull_ker_desc]
  simp only [← map_seq]
  apply Presents.column
  constructor
  · exact (congrArg _ pg.active).trans (Sb.pull_ker_desc _ _)
  · intro k hk
    obtain ⟨a, ha, ea⟩ := pg.spectators _ hk
    exact ⟨f k ≫ₐ a, (hf k hk).seq ha, fun j => congrArg _ (ea j)⟩

end OAI.NumberTheory.Langlands.Shape
