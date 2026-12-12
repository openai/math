module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Normal
public import OAI.NumberTheory.Transcendence.MixedTate.Plane.Spec
import OAI.NumberTheory.Transcendence.Groups.Affine.Rational

/-! # Elliptic independence from normal form and independent planes -/

open Matrix UpperHalfPlane AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Groups

private lemma ai_of_open
    {S : Type} [Preaffine S] [HasSigma S]
    {K : Type} [Field K] [Algebra K ℂ]
    {ι : Type} {f : S → ι → ℂ} (hf : Regular f) (he : EquivariantOver K f)
    {p : S}
    (D : MvPolynomial ι ℂ) (hd : D ≠ 0)
    (ho : ∀ y, MvPolynomial.eval y D ≠ 0 → ∃ x ∈ zClosureOver K {p}, f x = y) :
    AlgebraicIndependent K (f p) := by
  rw [algebraicIndependent_iff]
  intro Q hQ
  apply MvPolynomial.map_injective _ (algebraMap K ℂ).injective
  rw [map_zero]
  refine (mul_eq_zero.mp (show D * _ = 0 from ?_)).resolve_left hd
  apply MvPolynomial.funext
  intro y
  rw [map_zero, map_mul, MvPolynomial.eval_map, mul_eq_zero]
  apply or_iff_not_imp_left.mpr
  intro h
  obtain ⟨x,hx,rfl⟩ := ho y h
  exact (hf.mv_aeval Q).eq_zero_of_mem_zClosureOver (he.mv_aeval Q)
    (by simpa using hQ) hx

abbrev G2 := GL (Fin 2) ℂ

set_option backward.isDefEq.respectTransparency false in
private lemma four_of_mt {X : HSys (Fin 2)} (hg : X.Generic) (ht : X.mt id = ⊤) :
    AlgebraicIndependent qbar (fun ij : Fin 2 × Fin 2 => X.P ij.1 ij.2) := by
  let D : MvPolynomial (Fin 2 × Fin 2) ℂ :=
    MvPolynomial.X (0,0) * MvPolynomial.X (1,1) - MvPolynomial.X (0,1) * MvPolynomial.X (1,0)
  have eval (m : Matrix (Fin 2) (Fin 2) ℂ) :
      MvPolynomial.eval (Function.uncurry m) D = m.det := by
    simp [D,det_fin_two]
  have dne : D ≠ 0 := by
    intro h
    simpa [h] using eval 1
  apply ai_of_open (f := fun g : G2 => fun ij => g ij.1 ij.2) (by fun_prop)
    (fun _ _ _ => rfl) D dne
  intro y hy
  let m := Matrix.of (Function.curry y)
  have md : m.det ≠ 0 := (eval m) ▸ hy
  refine ⟨GeneralLinearGroup.mkOfDetNeZero m md, hg.ge ?_, rfl⟩
  exact X.mt_le_group id (by rw [ht]; trivial)

private lemma three_of_generic {ι : Type} [Finite ι] {F : IntermediateField qbar ℂ}
    {P : ι → G2}
    (h : zClosureOver F {P} = {q | ∀ i, (q i).val.det = (P i).val.det}) :
    AlgebraicIndependent F (three P) := by
  let := Fintype.ofFinite ι
  refine ai_of_open ?_ ?_ (∏ i, MvPolynomial.X (i,0))
    (Finset.prod_ne_zero_iff.mpr fun _ _ => MvPolynomial.X_ne_zero _) ?_
  · refine regular_pi ?_
    rintro ⟨i,k⟩
    fin_cases k <;> simp [three] <;> fun_prop
  · intro _ _ _
    funext ⟨i,k⟩
    fin_cases k <;> rfl
  intro y hy
  rw [map_prod, Finset.prod_ne_zero_iff] at hy
  simp only [MvPolynomial.eval_X, Finset.mem_univ, true_implies] at hy
  let m (i : ι) :=
    !![y (i,0), y (i,1); y (i,2), ((P i).val.det + y (i,1) * y (i,2)) / y (i,0)]
  have md (i) : (m i).det = (P i).val.det := by
    nth_rw 1 [det_fin_two]
    simp [m,mul_div_cancel₀ _ (hy i)]
  let g (i) : G2 := GeneralLinearGroup.mkOfDetNeZero _ (by rw [md i]; exact (P i).det_ne_zero)
  refine ⟨g,h.ge md,?_⟩
  funext ⟨i,k⟩
  fin_cases k <;> rfl

private lemma det_closed {ι : Type} {F : IntermediateField qbar ℂ}
    {P : ι → G2} (hd : ∀ i, (P i).val.det ∈ F) :
    zClosureOver F {P} ⊆ {q | ∀ i, (q i).val.det = (P i).val.det} := by
  apply zClosureOver_minimal
  · exact Set.singleton_subset_iff.mpr (fun _ => rfl)
  · exact zClosed_setOf_forall fun _ => Regular.zClosed_eq (by fun_prop) regular_const
  · intro σ h q hq i
    change (twist σ (q i).val).det = _
    rw [← twist_matrix_det, hq i]
    exact h ⟨_,hd i⟩

public section

class PlaneBridge : Prop where
  plane {ι : Type} {A} : Independent (ι := ι) A →
    ∀ X : ι → HSys (Fin 2), (∀ i, (A i).Realizes (X i)) →
      Plane.Independent X
  realizes {A} : EllipticCurve A → ∃ X : HSys (Fin 2), A.Realizes X
  motivic {A : AGp (Sp qbar)} : ∀ X : HSys (Fin 2), A.Realizes X → IsOneMotivic X
  torus {A} : EllipticCurve A → ∀ X : HSys (Fin 2), A.Realizes X →
    ∀ t, (X.T t).det = gl1 (hTate.T t)

variable [Plane.Theory] [PlaneBridge]

lemma mt_full {A} (hA : EllipticCurve A) (hn : NonCM A)
    {X : HSys (Fin 2)} (hr : A.Realizes X) :
    X.mt id = ⊤ := by
  have hi : Independent (fun _ : Unit => A) :=
    ⟨fun _ => hA, fun _ => hn, fun _ _ h => (h rfl).elim⟩
  exact Plane.Theory.mt_eq (PlaneBridge.plane hi (fun _ => X) (fun _ => hr)) ()

variable [NormalTheory] [EllipticClassification]

lemma IndependenceOver.of_sol
    {p : RSys.Pred qbar HT} (hg : p.IsGeneric) (hp : IsOneMotivic ≤ p)
    {F : IntermediateField qbar ℂ} (le : F ≤ solField p) (ht : tatePeriod ∈ F) :
    IndependenceOver F := by
  have nf {A} (ha : EllipticCurve A) (hn : NonCM A) : ∃ τ, Nonempty (Normal A τ) := by
    obtain ⟨τ,h⟩ := EllipticClassification.period ha
    exact ⟨τ,NormalTheory.normal ha hn τ ((EllipticClassification.agrees ha τ).mpr h)⟩
  have gen {ι : Type} [Finite ι] {A} (ha : Independent (ι := ι) A)
      (X : ι → HSys (Fin 2)) (hr : ∀ i, (A i).Realizes (X i)) :
      zClosureOver F {fun i => (X i).P} =
        {q | ∀ i, (q i).val.det = (X i).P.val.det} := by
    apply Set.Subset.antisymm
    · refine det_closed fun i => ?_
      obtain ⟨_,⟨m⟩⟩ := nf (ha.1 i) (ha.2.1 i)
      obtain ⟨c,hc,_,e⟩ := m.det (hr i)
      rw [e]
      exact F.mul_mem (F.algebraMap_mem ⟨_,hc⟩) ht
    · intro q hq
      exact Plane.Theory.generic (PlaneBridge.plane ha X hr) hg
        (fun i => hp _ _ _ _ (PlaneBridge.motivic _ (hr i))) F le q hq
  refine ⟨ht,?_,gen,?_,?_,?_⟩
  · intro A ha hn X hr
    obtain ⟨_,⟨m⟩⟩ := nf ha hn
    exact m.det hr
  · intro ι _ A ha z hz
    choose τ m using fun i => nf (ha.1 i) (ha.2.1 i)
    choose X hr using fun i => PlaneBridge.realizes (ha.1 i)
    exact ai_pair (three_of_generic (gen ha X hr)) (fun i => (m i).some) hr ht ha.1 hz
  · intro A ha hn X hr
    exact four_of_mt (hg.generic (hp _ _ _ _ (PlaneBridge.motivic _ hr))) (mt_full ha hn hr)
  · intro ι _ A ha τ hτ
    choose X hr using fun i => PlaneBridge.realizes (ha.1 i)
    exact ai_triples (three_of_generic (gen ha X hr))
      (fun i => (NormalTheory.normal (ha.1 i) (ha.2.1 i) _ (hτ i)).some)
      hr ht

end

public section

lemma IndependenceOver.combined {F} (h : IndependenceOver F)
    (ai : AlgebraicIndependent qbar baseValues)
    (mem : ∀ i, baseValues i ∈ F) :
    CombinedElliptic := by
  intro s A ha τ hτ
  have hi := ai.sumElim_of_tower (Set.range_subset_iff.mpr fun i => ⟨⟨_,mem i⟩,rfl⟩)
    (h.triple ha τ hτ)
  have eq : Sum.elim baseValues (triples τ) =
      Sum.elim (triples τ) baseValues ∘ Equiv.sumComm _ _ :=
    funext (by rintro (_ | _) <;> rfl)
  rw [CombinedAI, eq]
  exact hi.comp _ (Equiv.injective _)

lemma Combined.assemblyStep [EllipticClassification] (ce : CombinedElliptic) :
    Combined := by
  intro s τ hj hi
  choose A ha he using fun i => EllipticClassification.exists_curve (hj i)
  exact ce s A ((EllipticClassification.independent ha τ (fun i => (he i).symm)).mpr hi)
    τ (fun i => (he i).symm)

end

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
