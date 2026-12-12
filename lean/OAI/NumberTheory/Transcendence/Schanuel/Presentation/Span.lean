module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Basic

/-!
# Tropical span and origin inequalities

Two elementary laws of the action of matrix isomorphisms; we will prove them on the thermal
model and its stabilization, and derive stronger formulae abstractly.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}
    (X : ThermalReg w → Type*) [Wiring X] [∀ a, Lattice (X a)] [∀ a, Book (X a)]

def SpanLaw : Prop :=
  ∀ {A B : ThermalReg w} (d g h k : A ⇝ B) (r s t : ℝ),
    (∀ᶠ i in w.U, ∃ α β γ : ℂ,
      ‖α‖ ≤ Real.exp (r / w.temp i) ∧
      ‖β‖ ≤ Real.exp (s / w.temp i) ∧
      ‖γ‖ ≤ Real.exp (t / w.temp i) ∧
      d.mat i = α • g.mat i + β • h.mat i + γ • k.mat i) →
    ∀ x : X A, run d x ≤ shift (run g x) r ⊔ shift (run h x) s ⊔ shift (run k x) t

def OriginLaw (o : ∀ a, X a) : Prop :=
  ∀ {A B : ThermalReg w} (d : A ⇝ B) (r : ℝ),
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in w.U, ‖d.mat i‖ ≤ Real.exp ((r + ε) / w.temp i)) →
    run d (o A) ≤ shift (o B) r

variable {X}

lemma SpanLaw.two (hX : SpanLaw X) (d g h : A ⇝ B) (r s : ℝ)
    (H : ∀ᶠ i in w.U, ∃ α β : ℂ,
      ‖α‖ ≤ Real.exp (r / w.temp i) ∧
      ‖β‖ ≤ Real.exp (s / w.temp i) ∧
      d.mat i = α • g.mat i + β • h.mat i)
    (x : X A) : run d x ≤ shift (run g x) r ⊔ shift (run h x) s := by
  refine (hX d g h h r s s ?_ x).trans (sup_le le_rfl le_sup_right)
  filter_upwards [H] with i h
  obtain ⟨a, b, ha, hb, he⟩ := h
  exact ⟨a, b, 0, ha, hb, by rw [norm_zero]; positivity, by simpa⟩

lemma SpanLaw.congr_le (hX : SpanLaw X) (d g : A ⇝ B)
    (H : ∀ᶠ i in w.U, d.mat i = g.mat i) (x : X A) :
    run d x ≤ run g x := by
  refine (hX.two d g g 0 0 ?_ x).trans (by simp)
  exact H.mono fun i hi => ⟨1, 0, by simp, by simp, by simpa⟩

lemma SpanLaw.congr (hX : SpanLaw X) (d g : A ⇝ B)
    (H : ∀ᶠ i in w.U, d.mat i = g.mat i) (x : X A) :
    run d x = run g x :=
  (hX.congr_le d g H x).antisymm (hX.congr_le _ _ (H.mono fun _ hi => hi.symm) x)

lemma OriginLaw.bound {o : ∀ a, X a} (hX : OriginLaw X o) (d : A ⇝ B) (r : ℝ)
    (H : ∀ᶠ i in w.U, ‖d.mat i‖ ≤ Real.exp (r / w.temp i)) :
    run d (o A) ≤ shift (o B) r := by
  refine hX d r fun ε he => H.mono fun i hi => hi.trans (Real.exp_le_exp.mpr ?_)
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right he.le) (w.temp_pos i).le

lemma OriginLaw.tight {o : ∀ a, X a} (hX : OriginLaw X o) (d : A ⇝ B)
    (H : Tight w.U w.temp d.mat) :
    run d (o A) ≤ o B := by
  simpa using (hX d 0 fun ε he => by simpa using H ε he)
