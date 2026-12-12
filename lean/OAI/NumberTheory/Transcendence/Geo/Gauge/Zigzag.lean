module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Basis

/-! # Zigzag criterion for subquotients
-/

public section

open Matrix Function Module
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient

variable {K : IntermediateField ℚ ℂ} {I : Type*}
  {x a b w : Type}
  [DecidableEq x] [Fintype x] [DecidableEq a] [Fintype a]
  [DecidableEq b] [Fintype b] [DecidableEq w] [Fintype w]
  {X : RSys K I x} {A : RSys K I a} {B : RSys K I b} {W : RSys K I w}

/-- If the linear relation X ↔ W from a zigzag
X → A ← B → W maps onto X and injects into W,
then X is a subquotient of W. -/
lemma of_zigzag {f g h}
    (hf : X.IsHom A f) (hg : B.IsHom A g) (hh : B.IsHom W h)
    (onto : ∀ v, ∃ u, f *ᵥ v = g *ᵥ u)
    (detect : ∀ v u, f *ᵥ v = g *ᵥ u → h *ᵥ u = 0 → v = 0) :
    X.Subquotient W := by
  let p := matFst w x ℂ
  let q := matSnd w x ℂ
  let S := (fromRows h g).mulVecLin.range.comap (fromRows p (f * q)).mulVecLin
  have hs : (W.sum X).IsSub S :=
    (hh.fromRows hg).range.comap ((W.isHom_matFst X).fromRows (hf.comp (W.isHom_matSnd X)))
  have mem (z) : z ∈ S ↔ ∃ u, p *ᵥ z = h *ᵥ u ∧ f *ᵥ (q *ᵥ z) = g *ᵥ u := by
    unfold S
    rw [Submodule.mem_comap, LinearMap.mem_range]
    refine exists_congr fun u => ?_
    rw [eq_comm, mulVecLin_apply, mulVecLin_apply, fromRows_mulVec, fromRows_mulVec,
      mulVec_mulVec]
    exact ⟨fun e => ⟨congrArg (· ∘ Sum.inl) e, congrArg (· ∘ Sum.inr) e⟩,
      fun ⟨e₁,e₂⟩ => by rw [e₁,e₂]⟩
  refine subquotient_iff_relation.mpr ⟨S,hs,?_,?_⟩
  · intro y hy z hz e
    have hp : p *ᵥ (y-z) = 0 := by rw [mulVec_sub, e, sub_self]
    obtain ⟨u,hu,he⟩ := (mem _).mp (S.sub_mem hy hz)
    have hq := detect _ u he (hu.symm.trans hp)
    rw [matFst_mulVec] at hp
    rw [matSnd_mulVec] at hq
    apply sub_eq_zero.mp
    exact funext (Sum.rec (congrFun hp) (congrFun hq))
  · refine top_unique fun v _ => ?_
    obtain ⟨u,eu⟩ := onto v
    refine ⟨Sum.elim (h *ᵥ u) v, (mem _).mpr ⟨u,?_,?_⟩, ?_⟩
    · rw [matFst_mulVec]
      rfl
    · rw [matSnd_mulVec]
      exact eu
    · rw [mulVecLin_apply, matSnd_mulVec]
      rfl

variable {k : Type*} [Field k] [Algebra k ℂ]
  {V Y U Z : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]
  [AddCommGroup U] [Module k U] [AddCommGroup Z] [Module k Z]

local notation "M" => LinearMap.toMatrixOver (algebraMap k ℂ)

omit [DecidableEq a] in
private lemma map_vector (L : Dual k ℂ) (bx : Basis x k V) (ba : Basis a k Y)
    (f : V →ₗ[k] Y) (v : x → ℂ) :
    f (bx.equivFun.symm (L ∘ v)) = ba.equivFun.symm (L ∘ (M bx ba f *ᵥ v)) := by
  rw [← ba.equivFun.injective.eq_iff,
      ba.equivFun.apply_symm_apply, ← LinearMap.toMatrix_mulVec_equivFun bx,
      bx.equivFun.apply_symm_apply]
  ext i
  simp only [mulVec, dotProduct, Function.comp_apply, map_sum, LinearMap.toMatrixOver,
    Matrix.map_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]

lemma of_zigzag_linear {bx : Basis x k V} {ba : Basis a k Y} {bb : Basis b k U}
    {bw : Basis w k Z} {f : V →ₗ[k] Y} {g : U →ₗ[k] Y} {h : U →ₗ[k] Z}
    (hf : X.IsHom A (M bx ba f))
    (hg : B.IsHom A (M bb ba g))
    (hh : B.IsHom W (M bb bw h))
    (onto : ∀ v, ∃ u, f v = g u)
    (detect : ∀ v u, f v = g u → h u = 0 → v = 0) :
    X.Subquotient W := by
  apply of_zigzag hf hg hh
  · have : ∃ r, g ∘ₗ r = f := by
      obtain ⟨r,hr⟩ := projective_lifting_property g.rangeRestrict
        (f.codRestrict g.range fun v => (onto v).imp fun _ e => e.symm)
        (fun ⟨_,u,e⟩ => ⟨u,Subtype.ext e⟩)
      exact ⟨r,LinearMap.ext fun v => congrArg Subtype.val (DFunLike.congr_fun hr v)⟩
    obtain ⟨r,rfl⟩ := this
    intro v
    exact ⟨M bx bb r *ᵥ v, by rw [mulVec_mulVec, ← LinearMap.toMatrixOver_comp]⟩
  · intro v u e t
    refine funext fun i => (forall_dual_apply_eq_zero_iff k _).mp fun L => ?_
    have vd := detect (bx.equivFun.symm (L ∘ v)) (bb.equivFun.symm (L ∘ u))
      (by rw [map_vector L bx ba, map_vector L bb ba, e])
      (by rw [map_vector L bb bw, t, show L ∘ (0 : w → ℂ) = 0 by ext; simp, map_zero])
    exact congrFun (bx.equivFun.symm.map_eq_zero_iff.mp vd) i

end OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient
