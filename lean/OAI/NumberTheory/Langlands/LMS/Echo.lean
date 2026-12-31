module

public import OAI.NumberTheory.Langlands.LMS.Family
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Two-distance experiments

Invariant under row isomorphisms.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {S T : LMS C}
variable {A B A' B' : Row C} {p : ℝ × ℝ}

/-- Readings on a point and a probe. -/
noncomputable def echo (S : LMS C) (x : S A) (z : S B) : ℝ × ℝ :=
  (dist z 0, dist (S.mul z 0) (S.mul 0 x))

theorem echo_embedding (e : S.Embedding T) (x : S A) (z : S B) :
    T.echo (e x) (e z) = S.echo x z := by
  unfold echo
  rw [← e.dist_map z, ← e.dist_map (S.mul ..), e.map_mul, e.map_mul,
    e.map_zero, e.map_zero]

theorem echo_act (i : A.Iso A') (j : B.Iso B') (x : S A) (z : S B) :
    S.echo (S.act i x) (S.act j z) = S.echo x z := by
  unfold echo
  rw [← S.dist_act j z, ← S.dist_act (j.mul i) (S.mul ..),
    S.act_mul, S.act_mul, S.act_zero, S.act_zero]

/-- Readings achievable probing with the unit row. -/
def Hears (S : LMS C) (x : S A) (p : ℝ × ℝ) : Prop :=
  ∃ z : S 1, S.echo x z = p

theorem Hears.map {x : S A} (h : S.Hears x p) (e : S.Embedding T) :
    T.Hears (e x) p := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨_, echo_embedding e x z⟩

theorem Hears.act {x : S A} (h : S.Hears x p) (i : A.Iso A') :
    S.Hears (S.act i x) p := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨_, echo_act i (.refl _) x z⟩

theorem hears_iff {x : S A} (j : Row.Iso 1 B) :
    S.Hears x p ↔ ∃ z : S B, S.echo x z = p := by
  rw [(S.act_surjective j).exists]
  refine exists_congr fun z => ?_
  rw [← echo_act (.refl A) j x z, S.act_refl]

end OAI.NumberTheory.Langlands.LMS
