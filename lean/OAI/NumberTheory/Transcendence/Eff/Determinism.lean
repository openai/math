module

public import OAI.NumberTheory.Transcendence.Eff.Tactic

/-! # Determinism and countability for representations

A semidecision procedure for equality forces every code to have at
most one possible meaning.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v

variable {α : Type u} [ERep α]

lemma exists_EArg_out (r : Part ℕ) : ∃ z : EArg, z.out = r := by
  let e : EProg := ⟨fun _ => r, Partrec.const' _⟩
  exact ⟨e.arg envNil, rfl⟩

lemma deterministic (h : Can (semiEqE α)) {x y : α} {r : Part ℕ}
    (hx : Solves (getE x) r) (hy : Solves (getE y) r) :
    x = y := by
  obtain ⟨_, hf⟩ := h
  obtain ⟨z, rfl⟩ := exists_EArg_out r
  exact (hf x z hx y z hy).mp ((hf x z hx x z hx).mpr rfl)

/-- Uniform existential witness when only the specification varies. -/
lemma find_forall :
    Can (ALL (α : Type u) [ERep α] (β : Sort v) [Nonempty β] (p : β → α → Prop),
      semiEqE α ⟶ₑ (ALL b, FIND a, p b a) ⟶ₑ FIND a, ∀ b, p b a) := by
  eff_intro _ _ _ _ _ hEq alg
  eff_obtain a _ (ha) := alg Classical.ofNonempty
  eff_use a
  · eff
  · intro b
    obtain ⟨a', h, ha'⟩ := alg.unwrap b
    exact deterministic hEq.can ha' ha.unwrap ▸ h

lemma countable_of_eff (heq : Can (semiEqE α)) (h : ∀ a : α, Eff a) : Countable α := by
  choose r hr using h
  choose z hz using fun a => exists_EArg_out (r a)
  refine Function.Injective.countable (f := fun a => (z a).num) ?_
  intro a b e
  apply deterministic heq (hr a)
  dsimp only at e
  rw [← hz, ← (z a).spec, e, (z b).spec, hz]
  exact hr b

lemma countable_of_enumerate (heq : Can (semiEqE α))
    (henum : Can (enumerate α)) : Countable α := by
  apply countable_of_eff heq
  intro a
  obtain ⟨_, _, hp, _, hf⟩ := henum
  obtain ⟨n, ha⟩ := hp a
  exact ⟨_, hf n (natArg n) (natArg_out n) a ha⟩

end OAI.NumberTheory.Transcendence.Effective
