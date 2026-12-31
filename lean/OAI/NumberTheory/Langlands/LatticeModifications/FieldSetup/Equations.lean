module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Triple

/-! Defining equations for the rational matrix realization. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Matrix MvPolynomial Rep

section Cut

variable {ι : Type}
local notation "M" => Matrix ι ι ℚ

private abbrev ev (x : M) := aeval (R := ℚ) (fun i : ι × ι => x i.1 i.2)

private def Cut (P : M → Prop) : Prop :=
  ∃ ps : Finset (MvPolynomial (ι × ι) ℚ), ∀ x, P x ↔ ∀ p ∈ ps, ev x p = 0

private lemma Cut.congr {P Q : M → Prop} (hp : Cut P) (h : ∀ x, P x ↔ Q x) : Cut Q :=
  hp.imp fun _ H x => (h x).symm.trans (H x)

private lemma Cut.and {P Q : M → Prop} (hp : Cut P) (hq : Cut Q) :
    Cut fun x => P x ∧ Q x := by
  classical
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  exact ⟨s ∪ t, fun x => by simp only [hs, ht, Finset.forall_mem_union]⟩

private lemma cut_all {I : Type} [Fintype I] {P : M → I → Prop}
    (hp : ∀ i, Cut fun x => P x i) : Cut fun x => ∀ i, P x i := by
  classical
  choose s hs using hp
  refine ⟨Finset.univ.biUnion s, fun x => ?_⟩
  simp only [hs, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨by rintro h p ⟨i,hi⟩; exact h i p hi, fun h i p hp => h p ⟨i,hp⟩⟩

private lemma cut_one (p : MvPolynomial (ι × ι) ℚ) {P : M → Prop}
    (h : ∀ x, P x ↔ ev x p = 0) : Cut P :=
  ⟨{p}, fun x => by simpa using h x⟩

variable [Fintype ι]

private lemma cut_lin (f : M →ₗ[ℚ] ℚ) : Cut fun x => f x = 0 := by
  classical
  refine cut_one (∑ i, ∑ j, X (i,j) * C (f (single i j 1))) fun x => ?_
  have h : x = ∑ i, ∑ j, x i j • single i j (1 : ℚ) := by
    ext
    simp [Matrix.sum_apply, single, ite_and]
  have := congrArg f h
  simp only [map_sum, map_smul, smul_eq_mul] at this
  simpa [ev] using (congrArg (· = 0) this).to_iff

private lemma cut_submodule (p : Submodule ℚ M) : Cut fun x => x ∈ p := by
  let b := Module.finBasis ℚ (M ⧸ p)
  suffices Cut (fun x => ∀ i, (b.coord i) (p.mkQ x) = 0) from
    this.congr fun x => by
      change (∀ i, b.repr _ i = 0) ↔ _
      refine Iff.trans (b := b.repr (p.mkQ x) = 0) (by simp only [Finsupp.ext_iff, Finsupp.zero_apply]) ?_
      rw [map_eq_zero_iff _ b.repr.injective]
      exact Submodule.Quotient.mk_eq_zero _
  exact cut_all fun i => cut_lin ((b.coord i).comp p.mkQ)

end Cut
variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

public lemma triple_equations (c : F →+* Matrix (BI F) (BI F) ℚ)
    (hc : Function.Injective c) :
    ∃ ps : Finset (MvPolynomial (S.Main × S.Main) ℚ),
      ∀ d, (∃ g, (S.triple c g).val = d) ↔
        ∀ p ∈ ps, aeval (fun i => d i.1 i.2) p = 0 := by
  change Cut _
  apply Cut.congr _ (fun d => (S.triple_iff c hc d).symm)
  let r : Matrix (Fin S.n) (Fin S.n) F →ₗ[ℚ] Matrix S.IdStd S.IdStd ℚ :=
    ⟨(S.reg c).toAddMonoidHom, map_rat_smul (S.reg c)⟩
  refine Cut.and ?_ (Cut.and ?_ (Cut.and ?_ (Cut.and ?_ ?_)))
  · refine cut_all fun i => cut_all fun j => ?_
    by_cases h : i.1 ≠ j.1
    · exact cut_one (X (i,j)) (by simp [h, ev])
    · exact cut_one 0 (by simp [not_ne_iff.mp h])
  · refine cut_all fun a => ?_
    by_cases ha : a ∈ ({.triv, .extra} : Finset Part)
    swap
    · exact cut_one 0 (by intro; simp only [ha, false_implies, map_zero])
    simp only [ha, true_implies]
    refine Cut.congr ?_ (fun _ => Matrix.ext_iff)
    refine cut_all fun i => cut_all fun j =>
      cut_one (X ((a,i),(a,j)) - C ((1 : Matrix _ _ ℚ) i j)) ?_
    simp [ev, diagonalBlock, sub_eq_zero]
  · let l : Matrix S.Main S.Main ℚ →ₗ[ℚ] Matrix _ _ ℚ :=
      { toFun := S.front, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact cut_submodule (LinearMap.range r |>.comap l)
  · let l : Matrix S.Main S.Main ℚ →ₗ[ℚ] Matrix _ _ ℚ :=
      { toFun := S.rear, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact cut_submodule (LinearMap.range r |>.comap l)
  · refine Cut.congr ?_ (fun _ => Matrix.ext_iff)
    refine cut_all fun i => cut_all fun j => cut_one
      ((∑ k, X ((.std,i),(.std,k)) * X ((.dual,j.1,k.2),(.dual,k.1,j.2))) -
        C ((1 : Matrix _ _ ℚ) i j)) ?_
    simp [ev, front, rear, Matrix.mul_apply, sub_eq_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
