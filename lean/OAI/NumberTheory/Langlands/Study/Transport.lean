module

public import OAI.AlgebraicGeometry.Langlands.Berk.ChartBasic
public import OAI.NumberTheory.Langlands.Study.StudyAlgebra

/-!
# Transport of approximations

For a map `ρ` between two domains, `FracOn.transport` reduces approximation
of a pulled-back fraction to approximation and boundedness of the pullbacks
of elements of the original algebra.
-/

@[expose] public section

noncomputable section
open Topology Filter Set

namespace OAI.NumberTheory.Langlands.Study

variable {X Y K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
  {A : Subalgebra K (X → K)} {D : Set X} {B : Subalgebra K (Y → K)} {E : Set Y}
  {f : X → K} {ρ : Y → X}


omit [IsAlgClosed K] in
theorem FracOn.transport (hf : FracOn A D f) (h : MapsTo ρ E D)
    (ha : ∀ g ∈ A, ApproxOn B E (g ∘ ρ))
    (hb : ∀ g ∈ A, ∃ c, ∀ y ∈ E, ‖g (ρ y)‖ ≤ c) :
    ApproxOn B E (f ∘ ρ) := by
  obtain ⟨p, hp, q, hq, c, hc, hf⟩ := hf
  have hq' := (ha q hq).inv hc (fun y hy => (hf _ (h hy)).2)
  refine ((ha p hp).mul hq' (hb p hp) ⟨c⁻¹, fun y hy => ?_⟩).congr ?_
  · simpa using one_div_le_one_div_of_le hc (hf _ (h hy)).2
  · intro y hy
    obtain ⟨he, hle⟩ := hf _ (h hy)
    change p _ * (q _)⁻¹ = _
    rw [← he, mul_inv_cancel_right₀ (norm_pos_iff.mp (hc.trans_le hle))]
    rfl

theorem PerfOn.transport (hf : PerfOn A D f) (h : MapsTo ρ E D)
    (ha : ∀ g ∈ A, ApproxOn B E (g ∘ ρ))
    (hb : ∀ g ∈ A, ∃ c, ∀ y ∈ E, ‖g (ρ y)‖ ≤ c) :
    ApproxOn B E (f ∘ ρ) := by
  obtain ⟨n, hf⟩ := hf
  have hh : ApproxOn B E ((f ∘ ρ) ^ (ringExpChar K ^ n)) :=
    hf.transport h ha hb
  clear hf
  induction n with
  | zero => simpa using hh
  | succ n ih =>
    rw [pow_succ, pow_mul] at hh
    exact ih hh.root

theorem ApproxOn.transport (hf : ApproxOn A D f) (h : MapsTo ρ E D)
    (ha : ∀ g ∈ A, ApproxOn B E (g ∘ ρ))
    (hb : ∀ g ∈ A, ∃ c, ∀ y ∈ E, ‖g (ρ y)‖ ≤ c) :
    ApproxOn B E (f ∘ ρ) := by
  intro ε hε
  obtain ⟨g, hg, hg'⟩ := hf _ (half_pos hε)
  obtain ⟨u, hu, hu'⟩ := hg.transport h ha hb _ (half_pos hε)
  exact ⟨u, hu, fun y hy => (dist_triangle ..).trans
    ((add_le_add (hg' _ (h hy)) (hu' y hy)).trans (add_halves _).le)⟩

theorem ApproxAt.transport {l : Filter X} {l' : Filter Y} (hf : ApproxAt A l f)
    (h : Tendsto ρ l' l) (hE : E ∈ l')
    (ha : ∀ g ∈ A, ApproxOn B E (g ∘ ρ))
    (hb : ∀ g ∈ A, ∃ c, ∀ y ∈ E, ‖g (ρ y)‖ ≤ c) :
    ApproxAt B l' (f ∘ ρ) := by
  obtain ⟨D, hD, hf⟩ := hf
  exact ⟨_, inter_mem (h hD) hE, hf.transport (fun _ hy => hy.1)
    (fun g hg => (ha g hg).mono inter_subset_right)
    (fun g hg => let ⟨_, h'⟩ := hb g hg; ⟨_, fun y hy => h' y hy.2⟩)⟩

omit [IsAlgClosed K] in
theorem ApproxAt.congr {l : Filter X} {g : X → K} (hf : ApproxAt A l f) (h : f =ᶠ[l] g) :
    ApproxAt A l g := by
  obtain ⟨D, hD, hf⟩ := hf
  exact ⟨_, inter_mem hD h, (hf.mono inter_subset_left).congr fun _ hy => hy.2⟩

end OAI.NumberTheory.Langlands.Study
