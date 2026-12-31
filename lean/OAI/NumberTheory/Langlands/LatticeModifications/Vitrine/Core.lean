module

public import OAI.NumberTheory.Langlands.MatricesDab
public import OAI.NumberTheory.Langlands.AG.Orientation
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Two-step vitrines (Intro). -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Vitrine

abbrev x : Step 2 Unit := ⟨(), true, 1, by decide, by decide⟩
abbrev y := x.rev
abbrev σ : Equiv.Perm Unit := 1

noncomputable section
open _root_.CategoryTheory AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]

def Returns (d : QC.Line (chain p k [y, x])) : Prop :=
  ∃ s : d.sheaf.Sec, ∀ {R : CommAlgCat k} [PerfectRing R p] (c : chain p k [y, x] R),
    s.eval c = 0 → c.src = c.tgt

abbrev ink : QC.Line (pair p k [x, y] [y, x]) :=
  ⟨_, pair.bottle_rank p k x y false rfl⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k]

def Delta : Prop :=
  ∃ d, Returns p k d ∧ ∀ {T} (g : T ⟶ pair p k [x, y] [y, x]),
    (∃ pt, g ≫ pair.fst .. = T.toPt ≫ pt) →
    c1 (d.pull (g ≫ pair.snd ..)) = (2 : ℚ) • c1 ((ink p k).pull g)

end
end OAI.NumberTheory.Langlands.LatticeModifications.Vitrine
