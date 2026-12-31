module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Play

/-!
# Frame rule for circuit derivations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Digit
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
local notation "R" => AinfC p
variable {V : Type*} [AddCommGroup V] [Module (AinfC p) V]
local notation "Lat" => Submodule R V
variable {ι : Type*}

variable [Module ℚ V] [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [Fintype ι] [Fintype κ] [DecidableEq κ] in
private theorem outside1 {α : Type*} {e : ι ↪ κ} {X Y : κ → α}
    {x y : ι → α}
    (start : ∀ i, X (e i) = x i)
    (finish : ∀ i, Y (e i) = y i)
    (outside : ∀ k, k ∉ Set.range e → X k = Y k)
    {k : κ} (inside : ∀ i, e i = k → x i = y i) :
    X k = Y k := by
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hk
    rw [start, finish]
    exact inside i rfl
  exact outside k hk

/-- Extend a play along an embedding, leaving unrelated tiles unchanged. -/
theorem Play.extend {s : ℝ} {U : ι → Lat} {x y P c}
    (h : Play s U x y P c) (e : ι ↪ κ)
    {B : κ → Lat} {X Y : κ → Tile p V}
    (upper : ∀ i, B (e i) = U i)
    (start : ∀ i, X (e i) = x i)
    (finish : ∀ i, Y (e i) = y i)
    (outside : ∀ k, k ∉ Set.range e → X k = Y k) :
    Play s B X Y (extendRows e P) c := by
  induction h generalizing X Y with
  | weaken g =>
      rw [extendRows_one]
      apply Play.weaken
      intro k
      by_cases hk : k ∈ Set.range e
      · obtain ⟨i,rfl⟩ := hk
        simpa only [upper, start, finish] using g i
      rw [outside k hk]
      exact .refl ..
  | heat i g same =>
      rw [extendRows_one]
      apply Play.heat (e i)
      · simpa only [upper, start, finish] using g
      · intro k hk
        apply outside1 start finish outside
        rintro j rfl
        exact same j (ne_of_apply_ne _ hk)
  | move ne g same =>
      rw [extendRows_transvection]
      apply Play.move (e.injective.ne ne)
      · simpa only [upper, start, finish] using g
      · intro k hk hk'
        apply outside1 start finish outside
        rintro j rfl
        exact same j (ne_of_apply_ne _ hk) (ne_of_apply_ne _ hk')
  | drop ne g same =>
      rw [extendRows_transvection]
      apply Play.drop (e.injective.ne ne)
      · simpa only [upper, start, finish] using g
      · intro k hk hk'
        apply outside1 start finish outside
        rintro j rfl
        exact same j (ne_of_apply_ne _ hk) (ne_of_apply_ne _ hk')
  | @trans x y z _ _ _ _ _ _ ih jh =>
      let Z := Function.extend e y X
      have within : ∀ i, Z (e i) = y i := e.injective.extend_apply _ _
      have out k (hk : k ∉ Set.range e) : Z k = X k := Function.extend_apply' _ _ _ hk
      rw [extendRows_mul]
      exact (ih start within (fun k hk ↦ (out k hk).symm)).trans
        (jh within finish (fun k hk ↦ (out k hk).trans (outside k hk)))

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
