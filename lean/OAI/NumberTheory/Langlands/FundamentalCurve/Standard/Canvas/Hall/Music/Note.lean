module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Hall.Music.Performance

/-!
# Ordinary matching at bare nodes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open CategoryTheory TimeGroup Shadow Via Forms Global Shape
open scoped InnerProductSpace

variable {k : Type} [Field k] [Points k]

namespace Hall.Music
variable {C : Canvas k} {D : C.Hall}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : D.Music H) {i j : Shape}

/-- Definite representative in a bare-node chart. -/
def Note (hi : Bare i) (x : H) (γ : (D.d i).O) : Prop :=
  ∃ p, (D.X i).raw ⟨(M.v hi).adjoint x,p⟩ = γ

variable {M} {hi : Bare i} {hj : Bare j} {x y : H} {γ δ : (D.d i).O}

namespace Note

theorem unique (h : M.Note hi x γ) (g : M.Note hi x δ) : γ = δ :=
  h.choose_spec.symm.trans g.choose_spec

theorem zero : M.Note hi 0 0 := by
  unfold Note
  rw [map_zero]
  exact ⟨(D.X i).D.zero_mem, map_zero _⟩

theorem add (h : M.Note hi x γ) (g : M.Note hi y δ) : M.Note hi (x+y) (γ+δ) := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨n,rfl⟩ := g
  unfold Note
  rw [map_add]
  exact ⟨(D.X i).D.add_mem m n, map_add (D.X i).raw ⟨_,m⟩ ⟨_,n⟩⟩

theorem smul (h : M.Note hi x γ) (c : ℂ) : M.Note hi (c • x) (c • γ) := by
  obtain ⟨m,rfl⟩ := h
  unfold Note
  rw [map_smul]
  exact ⟨(D.X i).D.smul_mem _ m, map_smul (D.X i).raw _ ⟨_,m⟩⟩

theorem sum {ι : Type*} {f : ι → H} {g : ι → (D.d i).O}
    (h : ∀ k, M.Note hi (f k) (g k)) (s : Finset ι) :
    M.Note hi (∑ k ∈ s, f k) (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (M := M) (hi := hi))
  | insert k s m e => rw [Finset.sum_insert m, Finset.sum_insert m]; exact (h k).add e

theorem mix {ι κ : Type*} [Fintype ι]
    {f : Col ι H} {g : Col ι (D.d i).O}
    (h : ∀ k, M.Note hi (f k) (g k)) (u : Matrix κ ι ℂ) (l) :
    M.Note hi (mix u f l) (mix u g l) := sum (fun k => (h k).smul _) _

end Note

namespace Performance
variable {b : C.Baton} (h : M.Performance b) [Recovery]
include h

theorem note_exists (hi : Bare i) (x) : ∃ γ, M.Note hi x γ :=
  ⟨_, (h.scalar hi).mem x, rfl⟩

theorem note_row (k : M.Note hi x γ) (r) :
    (D.row r).good.omap γ = γ := by
  rw [← k.choose_spec]
  exact (h.scalar hi).saves ..

theorem note_lift (hi : Bare i) (k : ∀ r, (D.row r).good.omap γ = γ) :
    ∃! x, M.Note hi x γ := by
  obtain ⟨x,g,m⟩ := (h.scalar hi).lift γ k
  exact ⟨x,⟨_,g⟩,fun y l => m y (show M.Note hi y γ from l).choose_spec⟩

theorem note_injective (k : M.Note hi x γ) (l : M.Note hi y γ) : x = y :=
  (h.note_lift hi (h.note_row k)).unique k l

open Filter Topology in
theorem note_small {x : ℕ → H} {γ} (k : ∀ n, M.Note hi (x n) (γ n)) :
    Tendsto x atTop (𝓝 0) ↔ (D.d i).Small γ := by
  rw [← funext (fun n => (k n).choose_spec)]
  exact (h.scalar hi).small x

theorem adjoint_bare (hi : Bare i) (hj : Bare j)
    (f : C.Arrow i j) (p : C.Plan f) (x) :
    (D.jump f p).travel ((M.v hj).adjoint x) =
      (M.v hi).adjoint (M.pull (C.label f) x) := by
  apply adjoint_eq_of_norm (M.v hi) (h.scalar hi).inverse
  · rw [h.sound.natural hi hj, (h.scalar hj).inverse]
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h.active.norm, h.sound.norm,
      norm_adjoint_iso _ _ ((h.scalar hj).inverse x)]

theorem note_jump (hi : Bare i) (f : C.Arrow i j) (p : C.Plan f)
    {e} (k : M.Note hj x e) :
    M.Note hi (M.pull (C.label f) x) ((D.jump f p).good.omap e) := by
  unfold Note
  rw [← h.adjoint_bare hi hj f p x, ← k.choose_spec]
  exact ⟨(D.jump f p).mem ⟨_,k.choose⟩, (D.jump f p).raw ⟨_,k.choose⟩⟩

end Performance
end Hall.Music
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
