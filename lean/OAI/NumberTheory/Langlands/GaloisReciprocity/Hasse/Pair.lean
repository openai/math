module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Marked

/-!
# Pure-dimensional pair identity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space

open HTheory Module

open Function

section

variable {R : Type} [Field R] {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  [Module R V] [Module R W] [Module.Finite R V] [Module.Finite R W]

private lemma trace_pair (a : V →ₗ[R] Dual R W) (b : W →ₗ[R] Dual R V)
    (ha : Injective a) (hb : Injective b)
    (f : V →ₗ[R] V) (g : W →ₗ[R] W) (q : R)
    (h : ∀ x y, a (f x) y = q * a x (g y)) :
    LinearMap.trace R V f = q * LinearMap.trace R W g := by
  have eq : finrank R V = finrank R (Dual R W) := by
    refine (LinearMap.finrank_le_finrank_of_injective ha).antisymm ?_
    rw [Subspace.dual_finrank_eq, ← Subspace.dual_finrank_eq (V := V)]
    exact LinearMap.finrank_le_finrank_of_injective hb
  let e := LinearEquiv.ofBijective a
    ⟨ha,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp ha⟩
  have he : e.conj f = q • Dual.transpose g := by
    ext z y
    obtain ⟨x,rfl⟩ := e.surjective z
    change e (f (e.symm (e x))) y = _
    rw [e.symm_apply_apply]
    exact h x y
  let d := finBasis R W
  rw [← LinearMap.trace_conj' f e, he, map_smul,
    LinearMap.trace_eq_matrix_trace R d.dualBasis,
    LinearMap.toMatrix_transpose, Matrix.trace_transpose, LinearMap.trace_eq_matrix_trace R d]
  rfl

end


variable {K R : Type} [Field K] [Field R] {T : HTheory K R}
  {X : Over (spec K)} {d : ℕ}

section

variable (t : T.Colors R X) (van : ∀ k ≠ d, t.φ k = 0)
include van

private lemma covers : T.Covers X (Finset.range (2*d+1)) := by
  intro i hi
  have s : Subsingleton (T.HB R X i) := by
    apply subsingleton_of_forall_eq 0
    intro x
    by_contra h
    obtain ⟨k,j,e,y,h⟩ := t.detect x h
    apply h
    rw [van]
    · rfl
    · rw [Finset.mem_range] at hi
      omega
  let e : T.HB R X i ≃ₗ[R] T.H X i := TensorProduct.lid R (T.H X i)
  exact e.symm.injective.subsingleton

private def link {i j : ℕ} (e : i+j=2*d) :
    T.HB R X j →ₗ[R] Dual R (T.HB R X i) :=
  (((T.HB R X).cup e).compr₂ (t.φ d)).flip

private lemma link_inj {i j : ℕ} (e : i+j=2*d) : Injective (link t e) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra h
  obtain ⟨k,i',e',y,h⟩ := t.detect x h
  obtain rfl : k = d := by
    by_contra ne
    rw [van _ ne] at h
    exact h rfl
  obtain rfl : i = i' := by omega
  exact h (DFunLike.congr_fun hx y)


private lemma pair (hf : ∀ i, Module.Finite R (T.H X i)) (g : X ⟶ X) (q : R)
    (hs : t.Scales t g q) {i j : ℕ} (e : i+j=2*d)
    (w : T.H X i →ₗ[R] T.H X i) (hw : (T.pull g i).comp w = LinearMap.id) :
    LinearMap.trace R _ (T.pull g j) = q^d * LinearMap.trace R _ w := by
  have fin (k) : Module.Finite R (T.HB R X k) :=
    Module.Finite.base_change R R (T.H X k)
  let w' : T.HB R X i →ₗ[R] T.HB R X i := w.baseChange R
  have ew : (T.pullB R g i).comp w' = LinearMap.id := by
    have h := congrArg (LinearMap.baseChange R) hw
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at h
    exact h
  have h : LinearMap.trace R _ (T.pullB R g j) = q^d * LinearMap.trace R _ w' := by
    refine trace_pair _ _ (link_inj t van e) (link_inj t van (by omega)) _ _ _ ?_
    intro x y
    have h := hs d ((T.HB R X).cup e (w' y) x)
    rw [GAlg.Hom.map_cup, ← LinearMap.comp_apply (T.pullB R g i), ew] at h
    exact h
  change ((LinearMap.trace R _) ((T.pull g j).baseChange R)) =
    q^d * (LinearMap.trace R _) (w.baseChange R) at h
  rw [LinearMap.trace_baseChange, LinearMap.trace_baseChange] at h
  exact h

end

/-- Pure-dimensional refinement of Marked.lefschetz in the twisted iso case. -/
theorem marked_pair {P : T.Marking} (m : Marked P) (b : T.Basic) (C : Components X)
    (hd : ∀ a, dim (C.Y a).left = d)
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : InChar p X.left)
    {n : ℕ} (hn : 0 < n) (g : X ⟶ X)
    (h : X.left ⟶ X.left) [IsIso h] (hg : g.left = hp.power n ≫ h) :
    T.Covers X (Finset.range (2*d+1)) ∧
    ∀ i j, i+j=2*d → ∀ w : T.H X i →ₗ[R] T.H X i, (T.pull g i).comp w = LinearMap.id →
      LinearMap.trace R _ (T.pull g j) =
        (↑(p^n : ℕ) : R)^d * LinearMap.trace R _ w := by
  choose r S z hz using fun a => m.exists_mark (C.csp a)
  let t := fun a => (m.pd (hz a)).colors R
  have v (k) (ne : k ≠ d) : (Colors.glue b C t).φ k = 0 := by
    ext x
    rw [Colors.glue_apply]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    have e : r a = d := Nat.cast_injective (R := WithBot ℕ∞)
      ((S a).dim_eq.symm.trans (hd a))
    simp [t, PD.colors, PD.pointOrientation, show r a ≠ k by omega]

  refine ⟨covers _ v, fun i j e => pair _ v
    (fun _ => b.components_finite C (fun a => m.finite (C.csp a) _)) g _ ?_ e⟩
  -- As in Marked.lefschetz
  refine Colors.scales_glue b C t (C.action h hp hg) (C.action_idx_bijective h hp hg)
    (fun a => ?_)
  have := C.branch_iso h (a := a) (b := (C.action h hp hg).idx a) rfl
  exact m.scales_colors R (hz a) (hz _) (hp.pull (C.leg a)) hn _ _ (C.action_run h hp hg rfl)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
