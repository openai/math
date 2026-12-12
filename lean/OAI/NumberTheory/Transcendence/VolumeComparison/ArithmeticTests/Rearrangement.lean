module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Literal
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost

/-!
# Rearrangement of variables

A TensorArrays helper for arithmetic pivots. For a correspondence of
typed variables (same generators on same types), literal transfer
is automatic at cost 1 provided solution transfer holds.
Use `Clay.Repaint` (even when the correspondence is many-to-one);
`Tablet.Repaint` for a reversible situation.

Credits `TensorArrays.Literal` (e.g. `literal_of_sol`, `lat_eq_of_sol`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Matrix Filter

namespace Clay

variable {X Y : Type}

/-- Heterogeneous assertion that the variables are the same
and the function is the identity. -/
inductive Mimics : {X Y : Type} → Gen X → Gen Y → (Y → X) → Prop
  | refl {X : Type} (g : Gen X) : Mimics g g id

/-- For each target variable there is a source variable playing its role. -/
def Repaint (a b : Clay) (f : b.Var → a.Var) : Prop :=
  ∀ j, ∃ i e, Mimics (a.g i) (b.g j) e ∧ ∀ y, f ⟨j, y⟩ = ⟨i, e y⟩

lemma Mimics.tint {g : Gen X} {g' : Gen Y} {e} (h : Mimics g g' e) {o : ValuationType} {L}
    (hl : 1 ≤ L) : Tint o L g g' (probe e) := by
  classical
  cases h
  simpa [probe] using (Tint.copy (f := o) g 1 (by rw [map_one]; exact hl))

variable {a b : Clay}

lemma Repaint.tinted {f} (h : Repaint a b f) (o : ValuationType) {L} (hl : 1 ≤ L) :
    a.Tinted b (probe f) o L := by
  classical
  intro i j
  obtain ⟨i', e, r, g⟩ := h j
  by_cases k : i' = i
  · subst i'
    convert r.tint hl using 1
    ext
    simp [probe_apply, g]
  · apply Eq.mpr _ (Tint.zero (f := o) (L := L) (a.g i) (b.g j))
    congr 1
    ext
    simp [probe_apply, g, k]

end Clay

namespace Tablet

variable {X Y : Type}

theorem literal_repaint [Fintype X] (p : Tablet X) (q : Tablet Y) (M : Matrix Y X ℂ)
    {f} (h : p.clay.Repaint q.clay f)
    (k : ∀ v x, p.Sol v x → q.Sol (v ∘ f) (M *ᵥ x)) (o : ValuationType) {L} (hl : 1 ≤ L) :
    p.Literal q M o L :=
  ⟨_, h.tinted o hl, fun v x r => (probe_mulVec f v).symm ▸ k v x r⟩

/-- Reversible transfer with matching solutions. -/
def Repaint (p q : Tablet X) : Prop :=
  ∃ e : p.clay.Var ≃ q.clay.Var, q.clay.Repaint p.clay e ∧ p.clay.Repaint q.clay e.symm ∧
    ∀ v x, q.Sol v x ↔ p.Sol (v ∘ e) x

variable {p q : Tablet X}

lemma Repaint.symm (h : p.Repaint q) : q.Repaint p := by
  obtain ⟨e, a, b, k⟩ := h
  refine ⟨e.symm, b, a, fun v x => ?_⟩
  rw [k, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

theorem Repaint.literal [Fintype X] [DecidableEq X] (h : p.Repaint q)
    (o : ValuationType) {L} (hl : 1 ≤ L) : p.Literal q 1 o L := by
  obtain ⟨_, a, -, k⟩ := h.symm
  exact literal_repaint p q 1 a (fun v x g => by rw [one_mulVec]; exact (k v x).mp g) o hl

end Tablet

variable {ι : Type} [Hot] (C : PriceSystem ι) {d : Bulk ι} {X : Frame ι} {p q : ∀ i, Tablet (X i)}

theorem Tray.lat_repaint (t : Tray C.mood d X p) (u : Tray C.mood d X q)
    (h : ∀ᶠ i in C.U, (p i).Repaint (q i)) :
    t.lat C = u.lat C := by
  apply le_antisymm
  · exact Tray.le_literal C t u fun _ hr => h.mono fun i hi =>
      hi.literal _ (Real.one_le_exp_iff.mpr (div_pos hr (C.t_pos i)).le)
  · exact Tray.le_literal C u t fun _ hr => h.mono fun i hi =>
      hi.symm.literal _ (Real.one_le_exp_iff.mpr (div_pos hr (C.t_pos i)).le)

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
