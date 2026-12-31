module
public import OAI.NumberTheory.Langlands.LatticeModifications.Patrol

/-!
# Plaque upgrade

We go past plaques of Jordan type to plaques stable under saturation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Plaques

open Filter Set Topology MulOpposite LatticeModifications

variable {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
variable {P Q : Plaques J D}

def windy (W : Subgroup J) (s : Set D) : Set D :=
  {x | ∃ j ∈ W, op j • x ∈ s}

/-- Saturation by any open subgroup preserves plaques. -/
def Windy (Q : Plaques J D) :=
  ∀ (W : Subgroup J), IsOpen (W : Set J) → ∀ s ∈ Q.large, windy W s ∈ Q.large

/-- Upgrade `P` to `Q`: preserve masses, with approximation. -/
structure Overcast (P Q : Plaques J D) : Prop where
  large : P.large ⊆ Q.large
  small : P.small ⊆ Q.small
  mass (s : Set D) : Q.μ s = P.μ s
  dense (r : PlaqueRoot Q) (ε : ℝ) : 0 < ε → ∃ s ∈ P.large,
    Fixed r.K s ∧ Q.μ (r.S \ s) + Q.μ (s \ r.S) < ε

def Probes (P : Plaques J D) := {T : Set (Set D) // T.Countable ∧ T ⊆ P.large}

def Shadows (T : P.Probes) (x : P.Stone) (y : Q.Stone) :=
  ∀ s ∈ T.1, ∀ j : J, op j • x ∈ P.extend s ↔ op j • y ∈ Q.extend s

/-- Countably many charges per upgraded root, at same level K.
Paying all these charges suffices to pay at a shadow. -/
structure Curtain {R : Type*} (T : P.Probes) (A : R → PlaqueRoot Q) (ε : R → ℝ) where
  bill : R → ℕ → Set D
  large (i : R) (n) : bill i n ∈ P.large
  fixed (i : R) (n) : Fixed (A i).K (bill i n)
  budget (i : R) (s : Finset ℕ) : ∑ n ∈ s, P.μ (bill i n) ≤ Q.μ (A i).S + ε i
  covers (x : P.Stone) : ∃ y : Q.Stone, Shadows T x y ∧
    ∀ (i : R) (g : J), op g • y ∈ Q.extend (A i).S →
      ∃ n, op g • x ∈ P.extend (bill i n)


namespace Overcast

protected theorem refl (P : Plaques J D) : P.Overcast P where
  large := subset_rfl
  small := subset_rfl
  mass _ := rfl
  dense r ε he := by
    have z := P.add P.alg.empty_mem P.alg.empty_mem (by simp)
    have : P.μ ∅ = 0 := by simpa using z.symm
    exact ⟨_,r.large,r.fixed,by simpa [this] using he⟩

variable (h : P.Overcast Q)

def drops (y : Q.Stone) (s : P.large) : Bool := Q.obs y ⟨s.1, h.large s.2⟩

lemma continuous_drops : Continuous h.drops :=
  continuous_pi (fun _ => (continuous_apply _).comp Q.inducing_obs.continuous)

def rain (y : Q.Stone) : P.Stone :=
  ⟨h.drops y, Q.denseRange_diagram.induction_on y
    (isClosed_closure.preimage h.continuous_drops)
    (fun d => show P.profile d ∈ _ from subset_closure (mem_range_self _))⟩

lemma rain_diagram (d : D) : h.rain (Q.diagram d) = P.diagram d := rfl

lemma continuous_rain : Continuous h.rain :=
  P.inducing_obs.continuous_iff.mpr h.continuous_drops

lemma rain_smul (j : Jᵐᵒᵖ) (y : Q.Stone) : h.rain (j • y) = j • h.rain y := rfl

lemma surjective_rain : Function.Surjective h.rain :=
  fun x => P.denseRange_diagram.induction_on x
    (isCompact_range h.continuous_rain).isClosed
    (fun d => ⟨Q.diagram d, rfl⟩)

lemma rain_mem {s} (hs : s ∈ P.large) {y} :
    h.rain y ∈ P.extend s ↔ y ∈ Q.extend s := by
  have hc : IsClopen (h.rain ⁻¹' P.extend s) :=
    (P.clopen_extend hs).preimage h.continuous_rain
  have hy := Q.extend_preimage_diagram hc
  change Q.extend (P.diagram ⁻¹' P.extend s) = _ at hy
  rw [P.diagram_preimage_extend hs] at hy
  exact Set.ext_iff.mp hy.symm y


lemma shadows_iff {T : P.Probes} {x : P.Stone} {y : Q.Stone} :
    Shadows T x y ↔ Shadows T x (h.rain y) := by
  unfold Shadows
  refine forall_congr' fun s => forall_congr' fun hs => forall_congr' fun j => ?_
  rw [← rain_smul, h.rain_mem (T.2.2 hs)]

lemma rain_shadows (T : P.Probes) (y : Q.Stone) : Shadows T (h.rain y) y :=
  h.shadows_iff.mpr fun _ _ _ => Iff.rfl

include h in
lemma colorable {U B} (c : P.Colorable U B) : Q.Colorable U B := by
  obtain ⟨k,s,hs,d,u⟩ := c
  exact ⟨k,s,fun i => ⟨h.large (hs i).1, (hs i).2⟩,d,u⟩

end Overcast

lemma Shadows.smul {T : P.Probes} {x : P.Stone} {y : Q.Stone} (h : Shadows T x y)
    (j : Jᵐᵒᵖ) : Shadows T (j • x) (j • y) := by
  intro s hs k
  rw [← mul_smul, ← mul_smul]
  exact h s hs (op k * j).unop

end OAI.NumberTheory.Langlands.Plaques
