module

public import OAI.NumberTheory.Langlands.WD.WDInd
public import OAI.NumberTheory.Langlands.WD.Sub
public import OAI.NumberTheory.Langlands.FRep.FRepInductionBasic
import OAI.NumberTheory.Langlands.FRep.Operations
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Basic induction of Weil–Deligne pairs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD
open scoped _root_.OAI.GroupTheory.Langlands

open WeilDegree Function

variable {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W] [WeilDegree W]
  {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  (D D' : WD k W) (E : WD k W')
  (f : W →* W') [f.range.FiniteIndex] (hf : Compatible f) (ho : IsOpenMap f)

/-- The evaluation at 1, as morphism of pairs. -/
def indCounit : ((D.ind f hf ho).comp f hf).Hom D where
  r := D.r.indCounit f
  map_N' x := by
    change D.r.indEval f 1 ((D.ind f hf ho).N x) = D.N (D.r.indEval f 1 x)
    rw [indEval_N_ind, deg_one, zpow_zero, one_smul]

theorem indCounit_apply (x : D.ind f hf ho) :
    D.indCounit f hf ho x = D.r.indEval f 1 x := rfl

theorem indCounit_surjective (hi : Injective f) :
    Surjective (D.indCounit f hf ho) :=
  D.r.indEval_surjective hi _

/-- To map into an induction, give the morphism after restriction. -/
def indAdj (m : (E.comp f hf).Hom D) : E.Hom (D.ind f hf ho) where
  r := D.r.indAdj E.r f m.r
  map_N' x := by
    refine FRep.ind_ext fun g => ?_
    rw [indEval_N_ind, FRep.indEval_adj, FRep.indEval_adj,
      relation, map_smul]
    rw [← m.map_N']
    rfl

theorem indAdj_r (m : (E.comp f hf).Hom D) :
    (D.indAdj E f hf ho m).r = D.r.indAdj E.r f m.r := rfl

theorem indEval_adj (m : (E.comp f hf).Hom D) (x : E) (g : W') :
    D.r.indEval f g (D.indAdj E f hf ho m x) = m (E.r.ρ g x) :=
  D.r.indEval_adj E.r f m.r x g

/-- To check monodromy compatibility for a map into an induction, check at 1. -/
theorem map_N_ind (m : E.r.Hom (D.r.ind f))
    (h : ∀ x, D.r.indEval f 1 (m (E.N x)) = D.N (D.r.indEval f 1 (m x))) (x : E) :
    m (E.N x) = (D.ind f hf ho).N (m x) := by
  let u : (E.comp f hf).Hom D := ⟨(D.r.indAdj E.r f).symm m, fun y => by
    rw [FRep.indAdj_symm, FRep.indAdj_symm]; exact h y⟩
  have e : (D.indAdj E f hf ho u).r = m := (D.r.indAdj E.r f).apply_symm_apply m
  rw [← e]
  exact (D.indAdj E f hf ho u).map_N' x

section

variable {D D'}

/-- Induced morphism. -/
def Hom.ind (m : D.Hom D') :
    (D.ind f hf ho).Hom (D'.ind f hf ho) where
  r := m.r.ind f
  map_N' x := FRep.ind_ext fun g => by
    rw [indEval_N_ind, FRep.indEval_ind, FRep.indEval_ind, indEval_N_ind,
      map_smul, m.map_N']

theorem indEval_ind (m : D.Hom D') (x : D.ind f hf ho) (g : W') :
    D'.r.indEval f g (m.ind f hf ho x) = m (D.r.indEval f g x) :=
  FRep.indEval_ind f m.r g x

theorem Iso.ind (h : D.Iso D') : (D.ind f hf ho).Iso (D'.ind f hf ho) := by
  obtain ⟨e⟩ := h
  refine ⟨⟨e.r.ind f, ?_⟩⟩
  intro x
  refine FRep.ind_ext fun g => ?_
  rw [indEval_N_ind, FRep.indEval_equiv_ind, FRep.indEval_equiv_ind, indEval_N_ind,
    map_smul, e.map_N']

end

theorem ind_trans
    {W'' : Type} [Group W''] [TopologicalSpace W''] [WeilDegree W'']
    (g : W' →* W'') [g.range.FiniteIndex] (hg : Compatible g) (hg' : IsOpenMap g) :
    ((D.ind f hf ho).ind g hg hg').Iso (D.ind (g.comp f) (hg.comp hf) (hg'.comp ho)) := by
  refine ⟨⟨D.r.indTrans f g, fun x => FRep.ind_ext fun z => ?_⟩⟩
  rw [indEval_N_ind, FRep.indEval_trans, FRep.indEval_trans]
  change D.r.indEval _ _ ((D.ind f hf ho).r.indEval _ _ _) = _
  rw [indEval_N_ind, map_smul, indEval_N_ind, deg_one, zpow_zero, one_smul]
  rfl

theorem ind_pi {ι : Type} [Finite ι] (A : ι → WD k W) :
    ((pi A).ind f hf ho).Iso (pi fun i => (A i).ind f hf ho) := by
  refine ⟨⟨FRep.indPi f (fun i => (A i).r),
    fun x => funext fun i => FRep.ind_ext fun g => ?_⟩⟩
  rw [N_pi_apply, indEval_N_ind,
    FRep.indEval_pi f (fun i => (A i).r), FRep.indEval_pi f (fun i => (A i).r)]
  change (pi A).r.indEval _ _ _ _ = _
  rw [indEval_N_ind]
  rfl

theorem ind_prod :
    ((D.prod D').ind f hf ho).Iso ((D.ind f hf ho).prod (D'.ind f hf ho)) := by
  let fst : (D.prod D').Hom D := ⟨D.r.fst D'.r, fun _ => rfl⟩
  let snd : (D.prod D').Hom D' := ⟨D.r.snd D'.r, fun _ => rfl⟩
  refine ⟨⟨D.r.indProd D'.r f, fun x => ?_⟩⟩
  rw [FRep.indProd_apply, FRep.indProd_apply]
  exact Prod.ext ((fst.ind f hf ho).map_N' x) ((snd.ind f hf ho).map_N' x)

theorem N_ind_eq_zero (h : D.N = 0) : (D.ind f hf ho).N = 0 := by
  refine LinearMap.ext fun x => FRep.ind_ext fun g => ?_
  rw [indEval_N_ind, h]
  simp

theorem ind_zero : ((0 : WD k W).ind f hf ho).Iso 0 := by
  obtain ⟨e⟩ := FRep.ind_zero (k := k) f
  refine ⟨⟨e, fun x => ?_⟩⟩
  rw [N_ind_eq_zero _ f hf ho rfl, LinearMap.zero_apply, map_zero]
  rfl

theorem ind_scale (a : k) :
    ((D.scale a).ind f hf ho).Iso ((D.ind f hf ho).scale a) := by
  refine ⟨⟨.refl _, fun x => FRep.ind_ext fun g => ?_⟩⟩
  change _ = D.r.indEval f g (a • (D.ind f hf ho).N x)
  change (D.scale a).r.indEval f g (((D.scale a).ind f hf ho).N x) = _
  rw [indEval_N_ind, map_smul, indEval_N_ind]
  exact smul_comm _ _ _

theorem N_ind_eq_zero_iff (hi : Injective f) :
    (D.ind f hf ho).N = 0 ↔ D.N = 0 := by
  refine ⟨fun h => LinearMap.ext fun x => ?_, D.N_ind_eq_zero f hf ho⟩
  obtain ⟨x,rfl⟩ := D.indCounit_surjective f hf ho hi x
  rw [← (D.indCounit f hf ho).map_N, N_comp, h, LinearMap.zero_apply, map_zero]
  rfl

theorem ker_ind : (D.ind f hf ho).ker.Iso (D.ker.ind f) := by
  symm
  let u := D.kerInclusion.ind f
  have he (g : W') (x) :
      D.r.indEval f g (u x) = (D.ker.indEval f g x).1 :=
    FRep.indEval_ind _ D.kerInclusion _ _
  let m : (D.ker.ind f).Hom (D.ind f hf ho).ker :=
    { toFun := fun x => ⟨u x, by
        change (D.ind f hf ho).N (u x) = 0
        refine FRep.ind_ext fun g => ?_
        have hk : D.N (D.ker.indEval f g x).1 = 0 := (D.ker.indEval f g x).2
        rw [indEval_N_ind, he, hk, smul_zero, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add u x y)
      map_smul' := fun a x => Subtype.ext (map_smul u a x)
      isIntertwining' := fun g => LinearMap.ext fun x =>
        Subtype.ext (u.isIntertwining _ _ g x) }
  refine ⟨m.ofBijective ⟨?_, ?_⟩⟩
  · intro x y hxy
    have hu : u x = u y := congr_arg Subtype.val hxy
    refine FRep.ind_ext fun g => Subtype.ext ?_
    rw [← he, ← he, hu]
  · intro y
    have hk (g) : D.N (D.r.indEval f g y.1) = 0 := by
      have hy : (D.ind f hf ho).N y.1 = 0 := y.2
      have hh := D.indEval_N_ind f hf ho g y.1
      rw [hy, map_zero] at hh
      exact (smul_eq_zero.mp hh.symm).resolve_left
        (zpow_ne_zero _ (cast_q_ne_zero W'))
    let v (g) : D.ker := ⟨D.r.indEval f g y.1, hk g⟩
    refine ⟨FRep.indMk v (fun a g => Subtype.ext (D.r.indEval_mul f a g y.1)),
      Subtype.ext (FRep.ind_ext fun g => ?_)⟩
    change D.r.indEval f g (u (FRep.indMk v _)) = _
    rw [he, FRep.indEval_mk]

open TensorProduct

private theorem injective_projection
    (m : (E.tensor (D.ind f hf ho)).Hom (((E.comp f hf).tensor D).ind f hf ho))
    (hm : ∀ (a : E) (b : D.r.ind f) (g : W'),
      ((E.comp f hf).tensor D).r.indEval f g (m (a ⊗ₜ[k] b)) =
        E.r.ρ g a ⊗ₜ[k] D.r.indEval f g b) :
    Injective m := by
  refine (injective_iff_map_eq_zero m).mpr fun z hz => ?_
  let b := Module.finBasis k E
  change (z : E ⊗[k] (D.r.ind f)) = 0
  apply (equivFinsuppOfBasisLeft b).injective
  rw [map_zero]
  refine Finsupp.ext fun i => FRep.ind_ext fun g => ?_
  rw [equivFinsuppOfBasisLeft_apply, Finsupp.zero_apply, map_zero]
  let l := b.coord i
  let l' := l.comp (E.r.ρ g⁻¹)
  have h (x : E ⊗[k] (D.r.ind f)) :
      D.r.indEval f g (TensorProduct.lid k _ (l.rTensor _ x)) =
        TensorProduct.lid k _ ((l'.rTensor D) (((E.comp f hf).tensor D).r.indEval f g (m x))) := by
    induction x with
    | tmul a y =>
      rw [hm, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, lid_tmul, lid_tmul,
        map_smul, LinearMap.comp_apply, ← Module.End.mul_apply,
        ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    | add _ _ ih jh => simp only [map_add, ih, jh]
  refine (h z).trans ?_
  rw [hz]
  simp only [map_zero]

/-- Projection formula. -/
theorem tensor_ind :
    (E.tensor (D.ind f hf ho)).Iso (((E.comp f hf).tensor D).ind f hf ho) := by
  let l : ((E.tensor (D.ind f hf ho)).comp f hf).r.Hom ((E.comp f hf).tensor D).r :=
    (FRep.Hom.tensorMap (Hom.id (E.comp f hf)).r (D.indCounit f hf ho).r :)
  have hl (a : E) (b : D.ind f hf ho) :
      l (a ⊗ₜ[k] b) = a ⊗ₜ[k] D.indCounit f hf ho b :=
    Representation.IntertwiningMap.tensor_apply (Hom.id (E.comp f hf)).r (D.indCounit f hf ho).r a b
  let u : ((E.tensor (D.ind f hf ho)).comp f hf).Hom ((E.comp f hf).tensor D) :=
    ⟨l, by
      intro (x : E ⊗[k] D.ind f hf ho)
      induction x with
      | add _ _ ih jh => simp only [map_add, ih, jh]
      | tmul _ _ =>
        rw [N_comp, N_tensor_tmul, map_add, hl, hl, hl, N_tensor_tmul,
          ← (D.indCounit f hf ho).map_N]
        rfl⟩
  let m := ((E.comp f hf).tensor D).indAdj _ f hf ho u
  have hi : Injective m := injective_projection D E f hf ho m (by
    intro a b g
    rw [indEval_adj]
    change l (TensorProduct.map (E.r.ρ g) ((D.r.ind f).ρ g) _) = _
    rw [map_tmul, hl, indCounit_apply, FRep.indEval_ρ, one_mul])
  refine ⟨.ofBijective m ⟨hi,(m.r.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (D.r.tensor_ind E.r f).dim).mp hi⟩⟩

end OAI.NumberTheory.Langlands.WD
