module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Salary
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Negligible directed gap

The asymptotic order in a family of ranked lattices at cash units over an ultrafilter.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Cash

open Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I}
variable {α : I → Type*} [∀ i, Lattice (α i)] [∀ i, Ranked (α i)]

/-- Asymptotic `A ≤ B` in cash units. -/
def Light (c : Cash U) (A B : ∀ i, α i) : Prop :=
  c.pays (fun i => gap (A i) (B i)) 0

variable {c : Cash U} {A B D : ∀ i, α i} {x y : I → ℝ}

theorem light_of_bound (h : c.pays x 0) (k : ∀ᶠ i in U.f, gap (A i) (B i) ≤ x i) :
    c.Light A B := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact c.pos.mono fun i hi => div_nonneg (gap_nonneg ..) hi.le
  · filter_upwards [c.pos, k] with i hi hk using div_le_div_of_nonneg_right hk hi.le

theorem light_of_le (h : ∀ᶠ i in U.f, A i ≤ B i) : c.Light A B := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with i hi
  simp [gap_eq_zero.mpr hi]

theorem light_of_two (h : c.pays x 0) (h' : c.pays y 0)
    (k : ∀ᶠ i in U.f, gap (A i) (B i) ≤ x i + y i) :
    c.Light A B := by
  refine light_of_bound (x := fun i => x i + y i) ?_ k
  unfold pays at *
  simp only [add_div]
  simpa using h.add h'

@[refl]
theorem Light.refl (A : ∀ i, α i) : c.Light A A := light_of_le (.of_forall fun _ => le_rfl)

theorem Light.trans (h : c.Light A B) (k : c.Light B D) : c.Light A D :=
  light_of_two h k (.of_forall fun _ => gap_triangle ..)

variable {E : ∀ i, α i}

theorem Light.sup (h : c.Light A B) (k : c.Light D E) :
    c.Light (fun i => A i ⊔ D i) (fun i => B i ⊔ E i) :=
  light_of_two h k (.of_forall fun _ =>
    (le_add_of_nonneg_right (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..))

theorem Light.inf (h : c.Light A B) (k : c.Light D E) :
    c.Light (fun i => A i ⊓ D i) (fun i => B i ⊓ E i) :=
  light_of_two h k (.of_forall fun _ =>
    (le_add_of_nonneg_left (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..))

theorem Light.sup_left (h : c.Light A D) (k : c.Light B D) :
    c.Light (fun i => A i ⊔ B i) D := by simpa using h.sup k

theorem Light.inf_right (h : c.Light D A) (k : c.Light D B) :
    c.Light D (fun i => A i ⊓ B i) := by simpa using h.inf k

variable {J : Type*} {f g : ∀ i : I, J → α i}

theorem light_sup [∀ i, OrderBot (α i)] {s : Finset J}
    (h : ∀ j ∈ s, c.Light (fun i => f i j) (fun i => g i j)) :
    c.Light (fun i => s.sup (f i)) (fun i => s.sup (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact .refl _
  | @insert j s _ ih =>
    simp only [Finset.sup_insert]
    exact (h j (by simp)).sup (ih fun _ hk => h _ (Finset.mem_insert_of_mem hk))

theorem light_inf [∀ i, OrderTop (α i)] {s : Finset J}
    (h : ∀ j ∈ s, c.Light (fun i => f i j) (fun i => g i j)) :
    c.Light (fun i => s.inf (f i)) (fun i => s.inf (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.inf_empty]; exact .refl _
  | @insert j s _ ih =>
    simp only [Finset.inf_insert]
    exact (h j (by simp)).inf (ih fun _ hk => h _ (Finset.mem_insert_of_mem hk))

section Cut
variable {C : I → Ac} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable {X Y : ∀ i, C i}

theorem Light.push {A B : ∀ i, Sb (X i)} (h : c.Light A B) (f : ∀ i, Mor (X i) (Y i)) :
    c.Light (fun i => (f i).push (A i)) (fun i => (f i).push (B i)) :=
  light_of_bound h (.of_forall fun _ => Mor.gap_push ..)

theorem Light.pull {A B : ∀ i, Sb (Y i)} (h : c.Light A B) (f : ∀ i, Mor (X i) (Y i)) :
    c.Light (fun i => (f i).pull (A i)) (fun i => (f i).pull (B i)) :=
  light_of_bound h (.of_forall fun _ => Mor.gap_pull ..)

theorem light_gc (f : ∀ i, Mor (X i) (Y i)) (A : ∀ i, Sb (X i)) (B : ∀ i, Sb (Y i)) :
    c.Light (fun i => (f i).push (A i)) B ↔ c.Light A (fun i => (f i).pull (B i)) := by
  simp only [Light, Mor.gap_gc]

end Cut

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Cash
