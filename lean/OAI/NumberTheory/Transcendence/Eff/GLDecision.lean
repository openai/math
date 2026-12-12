module

public import OAI.NumberTheory.Transcendence.Eff.GLDiagram
public import OAI.NumberTheory.Transcendence.Eff.MatrixESA
import OAI.NumberTheory.Transcendence.Groups.GLTest

/-! # Semidecision of universal properties in an arbitrary diagram

By compactness we can check the property using only finitely
many vertices, indeed using an arbitrary surjective family
of displays. We combine this with effective quantifier elimination.
-/

namespace OAI.NumberTheory.Transcendence.Effective

open Groups Matrix

universe u v w

section

variable {α : Type} (d : α → Type) (K : Type u)

/-- Representation of a constraint. -/
abbrev Param :=
  α ⊕ (Σ i j : α, Matrix (d j) (d i) K) ⊕ (Σ i j k : α, Matrix (d k) (d i × d j) K)

variable {d K}

def relation : Param d K → GLRel d K :=
  Sum.elim .fix (Sum.elim (fun p => .arr p.1 p.2.1 p.2.2)
    (fun p => .pair p.1 p.2.1 p.2.2.1 p.2.2.2))

lemma surj : Function.Surjective (relation (d := d) (K := K))
  | .fix i => ⟨.inl i, rfl⟩
  | .arr i j f => ⟨.inr (.inl ⟨i,j,f⟩), rfl⟩
  | .pair i j k f => ⟨.inr (.inr ⟨i,j,k,f⟩), rfl⟩

lemma cert [CommRing K] [∀ i, DecidableEq (d i)] [∀ i, Fintype (d i)]
    (D : GLDiagram d K) (σ : K →+* ℂ)
    (P : (∀ i, GL (d i) ℂ) → Prop) :
    D.Test σ id P ↔ ∃ l : List (Param d K),
      (∀ p ∈ l, D.required (relation p)) ∧
      ∀ g, (∀ p ∈ l, (relation p).Holds σ g) → P g := by
  unfold GLDiagram.Test
  rw [(List.map_surjective_iff.mpr surj).exists]
  simp only [List.forall_mem_map]
  rfl

end

variable [ESABase]

/-- Variant for large constants. -/
lemma esa_map :
    Can (ECODE X, ALL (K : Type u) [ERep K] [CommRing K] (σ : K →+* ℂ)
      (m n : Type) [ERep m] [ERep n], (INPUT k, esaC (σ k)) ⟶ₑ
      INPUT f : Matrix m n K, esa (fun _ : X => f.map σ)) := by
  eff_intro' X K σ m n f
  eff_apply esa.of_matrix
  simp only [Matrix.map_apply]
  esa_eff

lemma finite_semidecision :
    Can (ALL (K : Type u) [CommRing K] [ERep K] (σ : K →+* ℂ)
      (α : Type) [ERep α] (d : α → Type)
      [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, ERep (d i)]
      (D : GLDiagram d K),
      enumerate K ⟶ₑ
      (INPUT k, esaC (σ k)) ⟶ₑ
      finData α ⟶ₑ glDiagramData D ⟶ₑ
      SAINPUT P : (∀ i, GL (d i) ℂ) → Prop,
      semi (D.Test σ id P)) := by
  eff_intro' K σ α d D P
  rw [cert]
  eff_have : INPUT p : Param d K,
    semi (D.required (relation p)) ∧ₑ esa (fun g => (relation p).Holds σ g)
  · eff_intro p
    eff_destruct! p with [i] [q]
    · simp only [relation, Sum.elim_inl, GLRel.Holds, GLDiagram.required]
      esa_eff
    eff_destruct! q with [a] [b]
    · simp only [relation, Sum.elim_inr, Sum.elim_inl, GLRel.Holds, GLDiagram.required]
      esa_eff [esa_map]
    · simp only [relation, Sum.elim_inr, GLRel.Holds, GLDiagram.required]
      esa_eff [esa_map]
  esa_eff [esa.decide]

lemma semi_test :
    Can (ALL (K : Type u) [CommRing K] [ERep K] (σ : K →+* ℂ)
      (W : Type w) [ERep W] (d : W → Type)
      [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, ERep (d i)]
      (D : GLDiagram d K) (α : Type) [ERep α],
      enumerate K ⟶ₑ
      (INPUT k, esaC (σ k)) ⟶ₑ
      glDiagramData D ⟶ₑ finData α ⟶ₑ
      INPUT t : α → W, SAINPUT P : (∀ i, GL (d (t i)) ℂ) → Prop,
      semi (D.Test σ t P)) := by
  eff_intro' K σ W d D α t P
  eff_change semi ((D.reindex t).Test σ id P)
  eff_apply finite_semidecision
  · eff
  · eff
  · eff
  · simp only [glDiagramData, GLDiagram.reindex]
    eff
  · eff

public theorem GLDecision.assemblyStep : GLDecision.{u,v,w} := by
  unfold GLDecision
  eff_intro' K σ V d D W p s hs α t P
  rw [D.forall_iff_exists_test σ p s hs t P]
  esa_eff [semi_test]

end OAI.NumberTheory.Transcendence.Effective
