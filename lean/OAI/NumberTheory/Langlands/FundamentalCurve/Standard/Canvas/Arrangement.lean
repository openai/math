module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Hall

/-!
# Inputs for harmonic comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open CategoryTheory TimeGroup Shadow Via Forms Global Shape
open scoped InnerProductSpace

variable {k : Type} [Field k] [Points k]

variable {C : Canvas k}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Bare : Shape → Prop
  | left | mid _ => True
  | right _ => False

namespace Hall
variable (D : C.Hall)

/-- Height maps at ordinary and middle stages to a common target. -/
structure Music (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  pull : C.G.Z → H →L[ℂ] H
  v {i} : Bare i → (D.X i).P →L[ℂ] H

/-- Raw availability, supplied by pinching. -/
structure Supply : Prop where
  observer (i) : ∃ o : (D.X i).Observer, Room.Fresh D.row o ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Room.Pinches ι D.row o
  merge (i) (w : Finset C.pool.I) (J) :
    (∀ r : C.Rows i, (∀ x ∈ w, r x = x) → r ∈ J) → Room.Merges D.row J

namespace Music
variable {D : C.Hall} (M : D.Music H)

def action (u : C.K) := M.pull (1,u)

structure Sound : Prop where
  norm (z x) : ‖M.pull z x‖ ^ 2 = scale z * ‖x‖ ^ 2
  one (x) : M.pull 1 x = x
  mul (z z' x) : M.pull (z * z') x = M.pull z' (M.pull z x)
  natural {i j} (hi : Bare i) (hj : Bare j)
    (f : C.Arrow i j) (q x) :
    M.v hi ((D.jump f q).travel x) = M.pull (C.label f) (M.v hj x)
  independent {i} (hi : Bare i) (r s : C.Rows i)
    (disj : ∀ x y, r x ≠ s y) (x y) :
    ⟪(D.row r).travel x, (D.row s).travel y⟫_ℂ = ⟪M.v hi x, M.v hi y⟫_ℂ
  dense {i} (hi : Bare i) : Dense (M.v hi '' ((D.X i).D : Set _))

variable (b : C.Baton)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {S : Cof}

/-- Invariant tensors. -/
abbrev target (ρ : C.Role (right S) ι) :=
  knot M.action fun u => (ρ (C.proj S u)).val

/-- Candidate extraction from physical space with coefficients, via gauge and middle values. -/
def extract (ρ : C.Role (right S) ι) (p : C.Plan (C.lane S)) :=
  (lines (M.v (i := mid S) trivial)).comp (D.cross b ρ _ p)

/-- Density criterion. -/
def Repertoire : Prop :=
  ∀ (S : Cof) (ι : Type) [Fintype ι] [DecidableEq ι]
    (ρ : C.Role (right S) ι) (p : C.Plan (C.lane S)), Ramp p →
      (M.target ρ : Set (Col ι H)) ⊆
        closure (M.extract b ρ p '' {x | ∀ j, x j ∈ (D.X (right S)).D})

variable {M} {i j : Shape}

theorem Sound.row (a : D.Active) (t : M.Sound) (hi : Bare i) (r : C.Rows i) (x) :
    M.v hi ((D.row r).travel x) = M.v hi x := by
  have h := t.natural hi hi (𝟙 _) (C.now r) x
  rw [a.now] at h
  have e : C.label (i := i) (𝟙 _) = 1 := by cases i <;> rfl
  rw [e,t.one] at h
  exact h

theorem Sound.scalar_criterion (a : D.Active) (t : M.Sound) (s : D.Supply) (hi : Bare i) :
    ScalarCriterion D.row (M.v hi) where
  natural := t.row a hi
  dense := t.dense hi
  independent := by
    obtain ⟨c,h⟩ := (C.stage i).nat_columns
    exact ⟨c, fun _ _ n => t.independent hi _ _ (h n)⟩
  merge := s.merge i ∅ Set.univ (fun _ _ => trivial)
  pinch := by
    obtain ⟨o,fr,p⟩ := s.observer i
    exact ⟨o,p Unit,fr⟩

end Music

namespace Supply
variable {D} (s : D.Supply) (b : C.Baton)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Cof}

include s

theorem merge_right (ρ : C.Role (right S) ι) :
    Room.Merges D.row {r | b.wear ρ (𝟙 _) (C.now r) = 1} :=
  s.merge _ {(b.anchor S).i} _ fun _ h =>
    b.wear_one ρ (b.val_id _ (h _ (Finset.mem_singleton_self _)))

end Supply
end Hall
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
