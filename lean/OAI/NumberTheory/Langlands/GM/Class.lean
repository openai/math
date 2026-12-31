module

public import OAI.NumberTheory.Langlands.GM.Separation
import OAI.NumberTheory.Langlands.Jordan.SemisimplePart
import OAI.NumberTheory.Langlands.GM.Tannaka

/-!
# Semisimple parts and rational semisimple conjugacy
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM


open Polynomial

section Scalar

variable {k l : Type} [Field k] [Field l] [CharZero k]
    {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module l W]
    [FiniteDimensional k V]

theorem semisimple_hom (e : k →+* l) (f : Module.End k V →+* Module.End l W)
    (he : ∀ a, f (algebraMap k _ a) = algebraMap l _ (e a))
    (x : Module.End k V) (h : x.IsSemisimple) :
    (f x).IsSemisimple := by
  have eq (p : k[X]) : aeval (f x) (p.map e) = f (aeval x p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add,_root_.map_add,hp,hq,_root_.map_add,_root_.map_add]
    | monomial n a =>
      rw [map_monomial,aeval_monomial,aeval_monomial,_root_.map_mul,he,map_pow]
  have hs := PerfectField.separable_iff_squarefree.mpr h.minpoly_squarefree
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (show Squarefree ((minpoly k x).map e) from hs.map.squarefree) ?_
  rw [eq,minpoly.aeval,_root_.map_zero]

variable {n : Type} [Fintype n] [DecidableEq n]

private def linHom (e : k →+* l) : Module.End k (n → k) →+* Module.End l (n → l) :=
  Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp
    (e.mapMatrix.comp Matrix.toLinAlgEquiv'.symm.toRingEquiv.toRingHom)

omit [CharZero k] in
private theorem linHom_lin (e : k →+* l) (x : M n k) :
    linHom e (Matrix.toLin' x) = Matrix.toLin' (x.map e) := by
  change Matrix.toLin' ((Matrix.toLin'.symm (Matrix.toLin' x)).map e) = _
  rw [LinearEquiv.symm_apply_apply]

omit [CharZero k] in
private theorem linHom_alg (e : k →+* l) (a : k) :
    linHom (n := n) e (algebraMap k _ a) = algebraMap l _ (e a) := by
  change Matrix.toLinAlgEquiv' ((Matrix.toLinAlgEquiv'.symm _).map e) = _
  rw [AlgEquiv.commutes,← Matrix.toLinAlgEquiv'.commutes]
  congr 1
  ext i j
  simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
  split <;> simp

theorem semisimple_matrix_map (e : k →+* l) {x : M n k}
    (h : Module.End.IsSemisimple (Matrix.toLin' x)) :
    Module.End.IsSemisimple (Matrix.toLin' (x.map e)) := by
  rw [← linHom_lin]
  exact semisimple_hom e _ (linHom_alg e) _ h

private theorem ss_over {B : Subfield k} {x y : Gl n k}
    (hy : Jordan.ss (Matrix.toLin' x.val) = Matrix.toLin' y.val)
    (hx : Over B x) : Over B y := by
  let a : M n B := Matrix.of fun i j => ⟨_,hx i j⟩
  let f := linHom (n := n) B.subtype
  let A := Matrix.toLin' a
  have hA : f A = Matrix.toLin' x.val := linHom_lin B.subtype a
  have hs : Jordan.ss (f A) = f (Jordan.ss A) :=
    Jordan.ss_eq ((Jordan.commute_ss_self A).map f)
      (semisimple_hom B.subtype f (linHom_alg _) _ (Jordan.semisimple_ss A))
      (by rw [← map_sub]; exact (Jordan.nilpotent_sub A).map f)
  rw [hA,hy] at hs
  obtain ⟨m,hm⟩ := Matrix.toLin'.surjective (Jordan.ss A)
  rw [← hm, show f _ = _ from linHom_lin B.subtype m] at hs
  intro i j
  rw [Matrix.toLin'.injective hs]
  exact (m i j).property

end Scalar

open LAG

variable {n : Type} [Fintype n] [DecidableEq n]

theorem jordan_over {k : Type} [Field k] [CharZero k]
    {G : Subgroup (Gl n k)} (hc : ZClosed k (G : Set (Gl n k))) (x : G) :
    ∃ y : G, Module.End.IsSemisimple ((taut G).ρ y) ∧
      (∀ X : FRep k G, X.Algebraic → X.char x = X.char y) ∧
      ∀ B, Over B x.val → Over B y.val := by
  have h : IsTensorOp (fun X _ => Jordan.ss (X.ρ x)) := {
    natural := fun _ _ f v => (Jordan.semiconj_ss f.toLinearMap
      (fun a => f.isIntertwining _ _ x a) v).symm
    tensor := by
      intros
      rw [FRep.ρ_tensor, Jordan.ss_tensor, TensorProduct.map_tmul]
    one := Jordan.ss_eq_self.mpr Module.End.isSemisimple_id
  }
  obtain ⟨y,hy⟩ := h.exists_group hc
  have ht := hy _ (taut_algebraic G)
  refine ⟨y,by rw [ht]; exact Jordan.semisimple_ss _,?_,fun B => ss_over ht.symm⟩
  intro X hX
  have hc := LinearMap.isNilpotent_trace_of_isNilpotent (Jordan.nilpotent_sub (X.ρ x))
  rw [← hy X hX,map_sub] at hc
  exact sub_eq_zero.mp hc.eq_zero

theorem Placed.conj_over [CompactAPI] {G : Subgroup (Gl n ℂ)}
    (p : Placed G) {B : Subfield ℂ} {x y : G}
    (hs : Module.End.IsSemisimple ((taut G).ρ x))
    (hgen : idComp ℂ G ⊔ Subgroup.zpowers x.val = G)
    (hy : Over B y.val) (h : SameChar x y) :
    ∃ a ∈ idComp ℂ G, Over B (a * x.val * a⁻¹) := by
  obtain ⟨z,hz,e,hz'⟩ := jordan_over p.closed y
  have hconj := p.conj hs hz (fun X hX => (h X hX).trans (e X hX))
  obtain ⟨b,eb⟩ := isConj_iff.mp hconj
  have hb : b.val ∈ (↑(idComp ℂ G ⊔ Subgroup.zpowers x.val) : Set (Gl n ℂ)) := by
    rw [hgen]
    exact b.property
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _
    (Subgroup.zpowers_le.mpr (le_normalizer_idComp x.property))] at hb
  obtain ⟨a,ha,_,⟨n,rfl⟩,ea⟩ := hb
  refine ⟨a,ha,?_⟩
  have ee : b.val * x.val * b.val⁻¹ = z.val := congrArg Subtype.val eb
  change a * x.val ^ n = _ at ea
  rw [← ea,mul_inv_rev,mul_assoc a,
    ((Commute.refl x.val).zpow_left n).eq, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel_right] at ee
  rw [ee]
  exact hz' B hy

end OAI.NumberTheory.Langlands.GM
