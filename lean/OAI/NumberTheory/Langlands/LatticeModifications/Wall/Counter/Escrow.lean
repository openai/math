module

public import OAI.NumberTheory.Langlands.LatticeModifications.CounterLedger
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
public import OAI.NumberTheory.Langlands.Probe.ProbeBudget

/-!
# Uniform budgets in the horizontal window

Given a price station in the charge tube (fixed, though it can be
arbitrary) and fixed degree and horizontal width bounds, find a
uniform test reserve. Given rank reserves there, get a uniform final
mass, phase and defect budget.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open Supply Lab Probe

variable {R : Roster} {S : Shape R} {F : Face} {Q : Counter S F}
    [FundingAPI]

/-- Finite budget covering all horizontal seeds of bounded width. -/
def Escrow (Q : Counter S F) (z : Q.ι → ℂ) (n : ℕ)
    (r R : ℚ) (e K : ℝ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (s : Stencil σ Q.ι) (u : σ → ℂ) (t : σ → ℝ),
    u ∈ upper ∧ s.Full ∧ (∀ i, Q.cone.Pos (qr (s.dir i))) ∧ s.route u = z ∧
    Budget n u t e K ∧
    ∀ p ∈ queries n u t, ∀ w : F → ℚ, (∀ j, |w j| ≤ r) →
      Q.cone.Pos (qr (Q.hor w) + qr (s.label p)) ∧
      ∀ j, w j + Q.width (s.label p) j < R

variable {σ : Type} [Fintype σ] {s : Stencil σ Q.ι}

omit [FundingAPI] in
private lemma positive (q : Q.Healthy)
    (f : s.Full) (d : ∀ i, Q.cone.Pos (qr (s.dir i)))
    (r : ℚ) : ∃ t : σ → ℝ, ∀ p : σ → ℚ, (∀ i, |(p i : ℚ) - (t i : ℝ)| < 1) →
      ∀ w : F → ℚ, (∀ j, |w j| ≤ r) →
      Q.cone.Pos (qr (Q.hor w) + qr (s.label p)) := by
  obtain ⟨x,h⟩ := f.surj_label (Q.hor (fun _ => r))
  refine ⟨fun i => (x i : ℝ) + 1, fun p e w b => ?_⟩
  have pos : s.cone.Pos (qr (s.mat (p-x))) := by
    refine f.pos.mpr ⟨qr (p-x),orthant_pos.mpr (fun i => ?_),by simp⟩
    change 0 < ((p i - x i : ℚ) : ℝ)
    push_cast
    linarith [(abs_lt.mp (e i)).1]
  have g := f.mono_iff.mpr (fun i => (d i).nn) _ pos
  have : qr (Q.hor w) + qr (s.label p) =
      qr (s.mat (p-x)) + qr (Q.hor (w + fun _ => r)) := by
    rw [map_add, ← h, map_sub]
    simp only [Stencil.label,map_add,map_sub]
    abel
  rw [this,q.pos, ← hor_qr]
  apply (q.pos.mp g).add
  exact q.hor_silver (fun i => Rat.cast_nonneg.mpr
    (neg_le_iff_add_nonneg.mp (abs_le.mp (b i)).1))

lemma escrow_of_stencil (q : Q.Healthy)
    (f : s.Full) (d : ∀ i, Q.cone.Pos (qr (s.dir i)))
    {u} (hu : u ∈ upper) (n r) :
    ∃ R : ℚ, 0 ≤ R ∧ ∀ e, ∃ K, 0 < K ∧ Q.Escrow (s.route u) n r R e K := by
  obtain ⟨t,p⟩ := positive q f d r
  obtain ⟨B,h⟩ := ((finite_queries n u t).biUnion
    (fun x _ => Set.finite_range (Q.width (s.label x)))).bddAbove
  obtain ⟨R,hR⟩ := exists_gt (max 0 (r+B))
  obtain ⟨pR,m⟩ := max_lt_iff.mp hR
  refine ⟨R,pR.le,fun e => ?_⟩
  obtain ⟨K,hK⟩ := budget_exists n u t e
  refine ⟨K,hK.pos,σ,inferInstance,s,u,t,hu,f,d,rfl,hK,?_⟩
  intro x hx w hw
  exact ⟨p x hx.1 w hw,fun j => lt_of_le_of_lt
    (add_le_add (abs_le.mp (hw j)).2 (h <| Set.mem_biUnion hx ⟨j,rfl⟩)) m⟩

/-- Existence of escrow for interior stations. -/
class EscrowAPI : Prop where
  escrow {R : Roster} {S : Shape R} {F : Face} {Q : Counter S F}
    [FundingAPI] : Q.Healthy → ∀ {z}, z ∈ Q.cone.tube → ∀ n r,
      ∃ R : ℚ, 0 ≤ R ∧ ∀ e, ∃ K, 0 < K ∧ Q.Escrow z n r R e K

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
