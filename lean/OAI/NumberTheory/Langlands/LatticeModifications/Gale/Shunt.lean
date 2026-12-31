module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.SweepCanopy

/-!
# Meromorphic shunting

This relation composes through recuts and exchanges. The budget for
poles grows with cuts and exchanges while the *relative* costs of
the arcs grow only with the old relative costs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

set_option autoImplicit false

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {q q' q'' : l.Quake} {s s' s'' : Bool} {D : Type}

/-- A shunt on a given domain of strings. `t` sets a scale, usually
a bound on the cost of all exchanges. -/
def Shunt (x : D → q.String s) (y : D → q'.String s') (B : ℕ) (t : ℝ) : Prop :=
  ∀ ⦃P : ℝ⦄, 0 ≤ P → ∀ ⦃m : ℕ⦄ ⦃c : Canopy x⦄, c.Good P m →
    ∃ d : Canopy y, d.Good (B * max P t) (m+B) ∧
      ∀ (X : Sheet p) ⦃r : ℝ⦄, r ∈ Set.Icc 0 P → ∀ ⦃N f ξ⦄, c.Accent X P r N f ξ →
        ∃ η, d.Accent X (B * max P t) (B * r) N f η

/-- Stronger version keeping track of voltages. -/
def Relay (x : D → q.String s) (y : D → q'.String s') (B : ℕ) (t : ℝ)
    (v : D → S.clock.Panel → ℝ) : Prop :=
  ∀ ⦃P : ℝ⦄, 0 ≤ P → ∀ ⦃m : ℕ⦄ ⦃c : Canopy x⦄, c.Good P m →
    ∃ d : Canopy y, d.Good (B * max P t) (m+B) ∧ d.volt = c.volt + v ∧
      ∀ (X : Sheet p) ⦃r : ℝ⦄, r ∈ Set.Icc 0 P → ∀ ⦃N f ξ⦄, c.Accent X P r N f ξ →
        d.Accent X (B * max P t) (B * r) N f ξ

variable {x : D → q.String s} {y : D → q'.String s'} {z : D → q''.String s''}
  {B B' : ℕ} {t t' : ℝ} {v : D → S.clock.Panel → ℝ}

lemma Relay.shunt (h : Relay x y B t v) : Shunt x y B t := by
  intro P hp m c hc
  obtain ⟨d, hd, _, arc⟩ := h hp hc
  exact ⟨d, hd, by intro X r hr N f ξ a; exact ⟨_, arc X hr a⟩⟩

lemma Relay.refl (x : D → q.String s) (t : ℝ) : Relay x x 1 t 0 := by
  intro P hp m c hc
  simp only [Nat.cast_one, add_zero, one_mul]
  exact ⟨c, hc.mono (le_max_left ..) (Nat.le_add_right ..), rfl,
    by intro _ _ _ _ _ _ a; exact a.mono (le_max_left ..) le_rfl le_rfl⟩

lemma Shunt.refl (x : D → q.String s) (t : ℝ) : Shunt x x 1 t :=
  (Relay.refl x t).shunt

lemma Relay.mono (h : Relay x y B t v) (hb : B ≤ B') (ht : t ≤ t') :
    Relay x y B' t' v := by
  intro P hp m c hc
  have cost : B * max P t ≤ (B' : ℝ) * max P t' := by gcongr
  obtain ⟨d, hd, hvolt, arc⟩ := h hp hc
  refine ⟨d, hd.mono cost (by gcongr), hvolt, ?_⟩
  intro X r hr N f ξ a
  exact (arc X hr a).mono cost
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hr.1) le_rfl

lemma Shunt.mono (h : Shunt x y B t) (hb : B ≤ B') (ht : t ≤ t') :
    Shunt x y B' t' := by
  intro P hp m c hc
  have cost : B * max P t ≤ (B' : ℝ) * max P t' := by gcongr
  obtain ⟨d, hd, arc⟩ := h hp hc
  refine ⟨d, hd.mono cost (by gcongr), ?_⟩
  intro X r hr N f ξ a
  exact (arc X hr a).imp fun _ a' =>
    a'.mono cost (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hr.1) le_rfl

lemma Shunt.trans (h : Shunt x y B t) (h' : Shunt y z B' t) :
    Shunt x z (B*B'+B+B') t := by
  intro P hp m c hc
  let C := B*B'+B+B'
  have pnn : 0 ≤ max P t := hp.trans (le_max_left ..)
  have scale (r : ℝ) (hr : 0 ≤ r) : B' * (B * r) ≤ (C : ℝ) * r := by
    rw [← mul_assoc, mul_comm (B':ℝ), ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold C; omega)) hr
  have cost : B' * max (B * max P t) t ≤ (C : ℝ) * max P t := by
    rcases le_total t (B * max P t) with a | a
    · rw [max_eq_left a]
      exact scale _ pnn
    · rw [max_eq_right a]
      exact (mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg B')).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold C; omega)) pnn)
  obtain ⟨d, hd, ad⟩ := h hp hc
  obtain ⟨e, he, ae⟩ := h' (by positivity) hd
  refine ⟨e, he.mono cost (by omega), ?_⟩
  intro X r hr N f ξ a
  obtain ⟨_, a'⟩ := ad X hr a
  have r' : B * r ∈ Set.Icc (0:ℝ) (B * max P t) :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hr.1,
      mul_le_mul_of_nonneg_left (hr.2.trans (le_max_left ..)) (Nat.cast_nonneg _)⟩
  exact (ae X r' a').imp fun _ a'' => a''.mono cost (scale r hr.1) le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
