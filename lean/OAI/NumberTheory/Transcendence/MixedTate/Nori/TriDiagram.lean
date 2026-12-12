module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.ThreeStep

/-! # Three-step diagram, linear algebra

Think n relative, m absolute, k pure. The maps are
`inc : m → n`, `bd : n → Unit`, `cap : m → k`.
`bd` accounts for weight 0.
`ker cap` accounts for weight −2, `cap` for weight −1.

This file constructs the weight filtration on n, and checks the
compatibilities for automorphisms coming from a simultaneous action
(`Lift`). This prepares to apply `ThreeStep.threeStep` to such diagrams.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.ThreeStep
open Matrix

structure TriDiagram (n m k : Type) [Fintype n] [Fintype m] where
  inc : Matrix n m ℂ
  bd : Matrix Unit n ℂ
  cap : Matrix k m ℂ
  exact_inc : Function.Exact inc.mulVec bd.mulVec

namespace TriDiagram

variable {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq k] [Fintype k] (D : TriDiagram n m k)


def wt (i : ℤ) : Submodule ℂ (n → ℂ) :=
  if 0 ≤ i then ⊤
  else if -1 ≤ i then LinearMap.range D.inc.mulVecLin
  else if -2 ≤ i then (LinearMap.ker D.cap.mulVecLin).map D.inc.mulVecLin
  else ⊥

omit [DecidableEq n] [DecidableEq m] [DecidableEq k] [Fintype k] in
lemma wt_mono : Monotone D.wt := by
  intro i j hij
  unfold wt
  split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega | skip
  rintro _ ⟨x, -, rfl⟩
  exact ⟨x, rfl⟩

omit [DecidableEq n] [DecidableEq m] [DecidableEq k] [Fintype k] in
lemma mem_one (x : n → ℂ) : x ∈ D.wt (-1) ↔ ∃ y, D.inc *ᵥ y = x := .rfl

omit [DecidableEq n] [DecidableEq m] [DecidableEq k] [Fintype k] in
lemma mem_two (x : n → ℂ) :
    x ∈ D.wt (-2) ↔ ∃ y, D.cap *ᵥ y = 0 ∧ D.inc *ᵥ y = x := .rfl

/-- Graded-type constraint, by a lift to the whole diagram. -/
structure Lift (g : GL n ℂ) (u : GL m ℂ) (q : GL k ℂ) (χ : ℂ) : Prop where
  inc : g.val * D.inc = D.inc * u.val
  cap : q.val * D.cap = D.cap * u.val
  bd : D.bd * g.val = D.bd
  ker : ∀ y, D.cap *ᵥ y = 0 → u.val *ᵥ y = χ • y

variable {D} {g : GL n ℂ} {u : GL m ℂ} {q : GL k ℂ} {χ : ℂ}

lemma Lift.ends (L : D.Lift g u q χ) : ScalarEnds D.wt g χ where
  top x := (D.exact_inc _).mp (by rw [mulVec_sub, mulVec_mulVec, L.bd, sub_self])
  bot x hx := by
    obtain ⟨y, hy, rfl⟩ := (D.mem_two x).mp hx
    rw [mulVec_mulVec, L.inc, ← mulVec_mulVec, L.ker y hy, mulVec_smul]

omit [DecidableEq n] [DecidableEq m] [DecidableEq k] [Fintype k] in
lemma wt_outside (D : TriDiagram n m k) (i : ℤ) :
    D.wt i = ⊥ ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ D.wt (i - 1) = ⊤ := by
  by_cases h : i < -2
  · left
    unfold wt
    split_ifs <;> first | rfl | omega
  by_cases h' : 0 < i
  · right; right; right; right
    exact ite_eq_left (by omega)
  omega

lemma Lift.lowers (L : D.Lift g u q χ) : Lowers D.wt 0 g.val := by
  intro i x hx
  rw [sub_zero]
  rcases D.wt_outside i with h|rfl|rfl|rfl|h
  · rw [h, Submodule.mem_bot] at hx
    simp [hx]
  · rw [L.ends.bot x hx]
    exact Submodule.smul_mem _ _ hx
  · simpa only [sub_add_cancel] using Submodule.add_mem _ (L.ends.top x) hx
  · trivial
  · exact D.wt_mono (show i - 1 ≤ i by omega) (by rw [h]; trivial)

lemma Lift.approx {g' : GL n ℂ} {u' : GL m ℂ} (L : D.Lift g u q χ)
    (L' : D.Lift g' u' q χ) : Lowers D.wt 1 (g.val - g'.val) := by
  intro i x hx
  rw [sub_mulVec]
  rcases D.wt_outside i with h|rfl|rfl|rfl|h
  · rw [h, Submodule.mem_bot] at hx
    simp [hx]
  · rw [L.ends.bot x hx, L'.ends.bot x hx, sub_self]
    exact zero_mem _
  · obtain ⟨y, rfl⟩ := (D.mem_one x).mp hx
    refine (D.mem_two _).mpr ⟨u.val *ᵥ y - u'.val *ᵥ y, ?_, ?_⟩
    · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← L.cap, ← L'.cap, sub_self]
    · simp only [mulVec_sub, mulVec_mulVec, L.inc, L'.inc]
  · rw [← sub_sub_sub_cancel_right _ _ x]
    exact Submodule.sub_mem _ (L.ends.top x) (L'.ends.top x)
  · rw [h]; trivial

lemma Lift.onGr (t : ℂˣ) (L : D.Lift g u q ((t : ℂ)^(-2 : ℤ)))
    (hq : q.val = (t : ℂ)^(-1 : ℤ) • (1 : Matrix k k ℂ)) (i : ℤ)
    (x : n → ℂ) (hx : x ∈ D.wt i) :
    g.val *ᵥ x - (t : ℂ)^i • x ∈ D.wt (i - 1) := by
  rcases D.wt_outside i with h|rfl|rfl|rfl|h
  · rw [h, Submodule.mem_bot] at hx
    simp [hx]
  · simp [L.ends.bot x hx]
  · obtain ⟨y, rfl⟩ := (D.mem_one x).mp hx
    refine (D.mem_two _).mpr ⟨u.val *ᵥ y - (t : ℂ)^(-1 : ℤ) • y, ?_, ?_⟩
    · rw [mulVec_sub, mulVec_mulVec, ← L.cap, hq, ← mulVec_mulVec, smul_mulVec, one_mulVec,
        mulVec_smul, sub_self]
    · simp only [mulVec_sub, mulVec_mulVec, mulVec_smul, L.inc]
  · rw [zpow_zero, one_smul]
    exact L.ends.top x
  · rw [h]; trivial

end TriDiagram
end OAI.NumberTheory.Transcendence.MixedTate.ThreeStep
