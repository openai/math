module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Nozzle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallRibbon
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Normalization
import OAI.AlgebraicGeometry.Langlands.FiniteModel
import OAI.AlgebraicGeometry.Langlands.CurveCriteria
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SprayThrough

/-! # Spray over affinoid curves -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open Function _root_.CategoryTheory Wall AG Berk

variable {G : Ground} {F : FieldOver G} {ι : Type} {A : G.Alg} {coord : ι → A}
variable {R : Type} [NormedCommRing R] [NormedAlgebra F.K R] [IsUltrametricDist R]
  [CompleteSpace R] [Affinoid F.K R]

namespace Nozzle
variable (N : Nozzle coord)

private lemma through_ring (hc : IsCurve R) (y : R →ₐ[F.K] F.K)
    (f : MvPolynomial ι G.k →+* R) (x : N.box →+* F.K)
    (sq : ∀ a, x (N.g a) = y (f a)) :
    ∃ (C : AffinoidAlg F.K) (i : R →ₐ[F.K] C) (j : N.box →+* C) (z : C →ₐ[F.K] F.K),
      i.Finite ∧ Injective i ∧ IsCurve C ∧ z.comp i = y ∧ (∀ b, z (j b) = x b) ∧
      (∀ a, j (N.g a) = i (f a)) := by
  have := hc.domain
  obtain ⟨D,_,_,i,j,z,fin,inj,eq,e,s⟩ :=
    spray_through N.g.toRingHom f x y.toRingHom sq N.finite N.horizontal
  let := (i.comp (algebraMap F.K R)).toAlgebra
  let h : R →ₐ[F.K] D := { i with commutes' := fun _ => rfl }
  let t : D →ₐ[F.K] F.K := { z with commutes' := fun _ => (eq _).trans (y.commutes _) }
  obtain ⟨M⟩ := Affinoid.model_finite h fin
  let := M.normed
  let := M.alg
  have := M.ultra
  have := M.complete
  have := M.aff
  obtain ⟨C,g,n,inj',hc',w,p⟩ := Affinoid.exists_curve_of_dominance hc h fin t
    ⟨⊥,inferInstance,bot_le,(RingHom.injective_iff_ker_eq_bot i).mp inj⟩
  exact ⟨C,g.comp h,g.toRingHom.comp j,w,n.comp fin,inj',hc',
    DFunLike.ext _ _ (fun _ => (DFunLike.congr_fun p _).trans (eq _)),
    fun _ => (DFunLike.congr_fun p _).trans (e _),fun a => congrArg g (s a)⟩

variable [Nontrivial R]

noncomputable def plant (F : FieldOver G) (R : Type) [NormedCommRing R] [NormedAlgebra F.K R]
    [IsUltrametricDist R] [CompleteSpace R] [Affinoid F.K R] [Nontrivial R] :
    R →ₐ[F.K] (F.perf R).B := Ban.of _ _

def Tame (F : FieldOver G) {R : Type} [NormedCommRing R] [NormedAlgebra F.K R]
    [IsUltrametricDist R] [CompleteSpace R] [Affinoid F.K R] [Nontrivial R]
    (x : (F.perf R).B) : Prop :=
  ∃ e : ℕ, ∃ r : R, plant F R r = x ^ (G.p ^ e)

lemma Tame.eventually {x : (F.perf R).B} (h : Tame F x) :
    ∀ᶠ e : ℕ in Filter.atTop, ∃ r : R, plant F R r = x ^ (G.p ^ e) := by
  obtain ⟨e,r,s⟩ := h
  filter_upwards [Filter.eventually_ge_atTop e] with n hn
  exact ⟨r ^ (G.p ^ (n-e)), by rw [map_pow,s,←pow_mul,←pow_add,Nat.add_sub_of_le hn]⟩

open MvPolynomial

lemma through_curve [Finite ι] (hc : IsCurve R) (y : R →ₐ[F.K] F.K)
    (v : ι → (F.perf R).B) (x : N.box →ₐ[G.k] F.K)
    (sq : ∀ i, x (N.g (X i)) = (F.eval y).app (v i)) (t : ∀ i, Tame F (v i)) :
    ∃ (C : AffinoidAlg F.K) (_ : Nontrivial C) (i : R →ₐ[F.K] C)
      (j : N.box →ₐ[G.k] (F.perf C).B) (z : C →ₐ[F.K] F.K),
      i.Finite ∧ Injective i ∧ IsCurve C ∧ z.comp i = y ∧
      (∀ b, (F.eval z).app (j b) = x b) ∧
      (∀ u, j (N.g (X u)) = (F.mapPerf i).app (v u)) := by
  obtain ⟨n,p⟩ := (Filter.eventually_all.mpr (fun i => (t i).eventually)).exists
  choose r e using p
  let φ := iterateFrobenius F.K G.p n
  let c := φ.comp (algebraMap G.k F.K)
  let f := eval₂Hom ((algebraMap F.K R).comp c) r
  let a := φ.comp x.toRingHom
  have : a.comp N.g.toRingHom = y.toRingHom.comp f := by
    ext
    · simp [a,f,c]
    · rename_i i
      simp [a,f,sq]
      change (F.eval y).app (v i) ^ (G.p ^ n) = _
      rw [← map_pow, ← e]
      exact Ban.eval_of ..
  obtain ⟨C,i,j,z,d,k,hc,w,zj,over⟩ := N.through_ring hc y f a (DFunLike.congr_fun this)
  have := hc.domain
  let E := iterateFrobeniusEquiv (F.perf C).B G.p n
  let J := (E.symm.toRingHom.comp (plant F C).toRingHom).comp j
  have hJ (b) : J b ^ (G.p ^ n) = plant F C (j b) := E.apply_symm_apply _
  refine ⟨C,inferInstance,i,{ J with commutes' := ?_ },z,d,k,hc,w,?_,?_⟩
  · intro b
    apply E.injective
    change J _ ^ (G.p ^ n) = (algebraMap _ _ b) ^ _
    rw [hJ,←N.g.commutes,over]
    have : f (algebraMap _ _ b) = algebraMap _ _ ((algebraMap G.k F.K b) ^ (G.p ^ n)) :=
      eval₂Hom_C ..
    rw [this,i.commutes,(plant F C).commutes,map_pow,← IsScalarTower.algebraMap_apply]
  · intro b
    apply (iterateFrobeniusEquiv F.K G.p n).injective
    change (F.eval z).app (J b) ^ (G.p ^ n) = _
    rw [←map_pow,hJ]
    exact (Ban.eval_of ..).trans (zj _)
  · intro u
    apply E.injective
    change J _ ^ (G.p ^ n) = (F.mapPerf i).app (v u) ^ _
    rw [hJ,over,←map_pow,←e, show f (X u) = r u by simp [f]]
    exact (Ban.map_of ..).symm

namespace Tame
variable {x y : (F.perf R).B}

lemma of_plant (r : R) : Tame F (plant F R r) := ⟨0,r,by simp⟩

lemma const (a : F.K) : Tame F (algebraMap F.K (F.perf R).B a) := by
  rw [←(plant F R).commutes]
  exact of_plant _

lemma mul (hx : Tame F x) (hy : Tame F y) : Tame F (x * y) := by
  obtain ⟨n,⟨a,e⟩,b,f⟩ := (hx.eventually.and hy.eventually).exists
  exact ⟨n,a*b,by rw [map_mul,e,f,mul_pow]⟩

lemma add (hx : Tame F x) (hy : Tame F y) : Tame F (x + y) := by
  obtain ⟨n,⟨a,e⟩,b,f⟩ := (hx.eventually.and hy.eventually).exists
  exact ⟨n,a+b,by rw [map_add,e,f,add_pow_expChar_pow]⟩

lemma reg {D : CFF.FunctionField G.k} {T U : Finset D.Places}
    (Γ : CFF.Frame F.K U R) (s : T ⊆ U) (a : D.reg T) :
    Tame F (F.evalReg D Γ s a) := by
  let b : D.reg U := ⟨a,fun w hw => a.2 _ (fun e => hw (s e))⟩
  obtain ⟨n,y,e⟩ := D.downReg G.p b
  refine ⟨n,Γ.eval y,?_⟩
  rw [F.evalReg_restrict D Γ s (show U ⊆ U from le_rfl) a b rfl, ←map_pow,←e]
  exact (F.evalReg_incl ..).symm

end Tame
end Nozzle
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
