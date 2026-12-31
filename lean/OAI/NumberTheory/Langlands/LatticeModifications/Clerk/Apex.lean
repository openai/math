module

public import OAI.NumberTheory.Langlands.CubeGap
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp

import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Loft

/-!
# Last-layer gap at ν prices

Compare `Bud.top_price` in `Pillar.Bud.SpringCrest`; here we need ν
rather than length. Compute the precise image of supply, observing
that projection at the last layer is also monic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Cube PIT

variable {D : ℕ}

/-- Predecessor of top along axis i. -/
def fore (i : Fin D) : Vtx D := fun j => decide (j ≠ i)

lemma climax (i : Fin D) : Cube.Step (fore i) ⊤ i where
  src := by simp [fore]
  tgt := rfl
  same _ h := by simp [fore, h]

lemma top_level : level (⊤ : Vtx D) = D := by
  simp [level]

lemma below_level (i : Fin D) : level (fore i) + 1 = D :=
  (climax i).edge.level.symm.trans top_level

lemma index_climax (i : Fin D) :
    (climax i).edge.step.choose = i := by
  by_contra h
  exact (climax i).ne ((climax i).edge.step.choose_spec.same i (Ne.symm h))

variable {n : ℕ}
variable {C : Ac} [Abel C] (X : Vtx n → C)
  (o : ∀ u v, Edge u v → Mor (X u) (X v))
  (S T : ∀ v, Sb (X v))

private lemma supply_test {k} (v : Layer n k) (R : Sb (X v)) :
    (bipro.proj _ v).push (supply X o S T k) ≤ R ↔
      T v ≤ R ∧ ∀ u (e : Edge u v), (o _ _ e).push (S u) ≤ R := by
  cases k with
  | zero =>
    rw [supply, layerCut, Sb.push_proj_prodPi]
    exact (and_iff_left (fun u e => by have := e.level; have := v.2; omega)).symm
  | succ k =>
    rw [supply, Mor.push_sup, sup_le_iff, layerCut, Sb.push_proj_prodPi,
      ← Mor.seq_push, Mor.push_le_iff, layerCut, Sb.prodPi_le_iff]
    refine and_congr_right' ?_
    simp only [← Mor.seq_pull, ← Mor.push_le_iff]
    change (∀ u, (bipro.entry (diff X o k) v u).push (S u) ≤ R) ↔ _
    simp only [entry_diff]
    have f {u} (e : Edge u v) : (inc u v (o _ _)).push (S u) = (o _ _ e).push (S u) := by
      rcases mul_self_eq_one_iff.mp e.sign_sq with h|h <;> simp [inc_edge e, h]
    constructor
    · intro g u e
      rw [← f e]
      exact g ⟨u, by have := e.level; have := v.2; omega⟩
    · intro g u
      by_cases e : Edge u.val v
      · rw [f e]; exact g _ e
      · simp [inc_zero e]

/-- Value of the raw gap object in terms of explicit incoming edges.
This calculation is in any single lamp. No timing, gauge
normalization, matching, mixing hypotheses or cube identities
needed. -/
lemma apex_cost {B : Bench} (p : Lamp B) (X : Vtx D → p.C)
    (o : ∀ u v, Edge u v → Mor (X u) (X v))
    (S T : ∀ v, Sb (X v)) :
    p.ν (Cube.gap X o S T D) = p.ν ((S ⊤).defect
      (T ⊤ ⊔ Finset.univ.sup fun i => (o _ _ (climax i).edge).push (S (fore i)))) := by
  let v : Layer D D := ⟨⊤, top_level⟩
  let f := bipro.proj (fun i : Layer D D => X i) v
  have hf : f.Monic := by
    intro x y e
    apply bipro.el_ext
    rintro ⟨i,h⟩
    have eq : i = ⊤ := eq_of_codim le_top (by have := level_add_codim i; omega)
    subst i
    exact e
  have high : layerCut X T (D+1) = ⊤ :=
    top_unique (Sb.le_prodPi_iff.mpr (by rintro ⟨i,h⟩; have := level_add_codim i; omega))
  have de : f.push (demand X o S T D) = S ⊤ := by
    rw [demand, high, Mor.pull_top, inf_top_eq]
    exact Sb.push_proj_prodPi ..
  rw [Cube.gap, ← amplified_monic hf, de]
  congr 2
  apply eq_of_forall_ge_iff
  intro R
  rw [supply_test, sup_le_iff]
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  refine and_congr_right' ⟨fun g i => g _ (climax i).edge, ?_⟩
  intro g u e
  obtain ⟨i,s⟩ := e.step
  have : u = fore i := by
    funext t
    by_cases h : t = i
    · simp [fore, h, s.src]
    · rw [s.same t h]
      simp [v, fore, h]
  subst u
  exact g i

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
