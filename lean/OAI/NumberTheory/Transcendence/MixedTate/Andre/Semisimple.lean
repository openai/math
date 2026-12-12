module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient
public import OAI.NumberTheory.Transcendence.Groups.RSys.LineChevalley
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.SumTree
import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants

/-!
# Semisimple generation of systems

If atoms are semisimple and tensors of atoms are subquotients
of finite sums of atoms (likewise duals, unit), then every system
in the generated category is semisimple and a summand of a finite
sum of atoms.

Hence groups are tensor stabilizers: by Chevalley's theorem
there is a tensor construction with rational line whose stabilizer
is the group. This line is a subobject, hence a summand. The
projector is an invariant tensor with the same stabilizer.
-/

@[expose] public section

open Function Matrix

namespace OAI.NumberTheory.Transcendence.Groups.RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
  {n m l : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq l] [Fintype l] {X : RSys K I n} {Y : RSys K I m} {Z : RSys K I l}

namespace EpiSplit

lemma retraction (h : Y.EpiSplit) {f} (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    ∃ g, Y.IsHom X g ∧ g * f = 1 := by
  obtain ⟨_, Z, p, hp, hs, e⟩ := hf.exists_cokernel
  obtain ⟨s,hg,he⟩ := h hp hs
  obtain ⟨g,hg,eq⟩ := hf.lift hi ((isHom_id Y).sub (hg.comp hp)) (by
    rw [← mat_exact_iff.mp e, mat_range_le_ker, Matrix.mul_sub, ← Matrix.mul_assoc, he]
    simp)
  exact ⟨g, hg, mat_cancel_left hi (by
    rw [← Matrix.mul_assoc, eq, Matrix.sub_mul, Matrix.mul_assoc, mat_exact_mul e]
    simp)⟩

lemma of_epi (h : X.EpiSplit) {f} (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    Y.EpiSplit := by
  intro _ _ _ Z p hp hs'
  obtain ⟨s,hg,he⟩ := h (hp.comp hf) (msurj_mul hs' hs)
  exact ⟨_, hf.comp hg, (Matrix.mul_assoc ..).symm.trans he⟩

lemma epi_of_subquotient (h : Y.EpiSplit) (hq : X.Subquotient Y) :
    ∃ f, Y.IsHom X f ∧ Surjective f.mulVec := by
  obtain ⟨_, _, _, _, hi, hi', hp, hs⟩ := hq
  obtain ⟨_,hg,e⟩ := h.retraction hi hi'
  exact ⟨_, hp.comp hg, msurj_mul hs (msurj_of_rightInverse e)⟩

lemma subquotient (h : Y.EpiSplit) (hq : X.Subquotient Y) : X.EpiSplit := by
  obtain ⟨_,hf,hs⟩ := h.epi_of_subquotient hq
  exact h.of_epi hf hs

lemma lift (h : X.EpiSplit) {f g} (hf : X.IsHom Y f) (hg : Z.IsHom Y g)
    (le : g.mulVecLin.range ≤ f.mulVecLin.range) :
    ∃ r, Z.IsHom X r ∧ f * r = g := by
  obtain ⟨_, A, p, i, hp, hs, hi, hi', rfl⟩ := hf.exists_factor
  obtain ⟨s,hs,e⟩ := h hp hs
  obtain ⟨r,hr,rfl⟩ := hi.lift hi' hg (le.trans (mat_range_mul_le ..))
  exact ⟨_, hs.comp hr, by simp only [← Matrix.mul_assoc, Matrix.mul_assoc i p s, e, Matrix.mul_one]⟩

lemma sum (hx : X.EpiSplit) (hy : Y.EpiSplit) : (X.sum Y).EpiSplit := by
  intro _ _ _ Z f hf hs
  let i := matInl n m ℂ
  let j := matInr n m ℂ
  have hi : X.IsHom (X.sum Y) i := isHom_matInl ..
  have hj : Y.IsHom (X.sum Y) j := isHom_matInr ..
  obtain ⟨_,W,p,hp,_,e⟩ := (hf.comp hi).exists_cokernel
  obtain ⟨s,hs',he⟩ := hy.lift ((hp.comp hf).comp hj) hp (by
    calc
      _ = ((p * f * j) * matSnd n m ℂ).mulVecLin.range := by
        have hz : p * f * i = 0 := by rw [Matrix.mul_assoc, mat_exact_mul e]
        have eq : (p * f * j) * matSnd n m ℂ = p * f := by
          simpa only [Matrix.mul_add, ← Matrix.mul_assoc, hz, Matrix.zero_mul, zero_add,
            Matrix.mul_one] using congrArg (p * f * ·) (show
              i * matFst n m ℂ + j * matSnd n m ℂ = 1 from matInl_mul_matFst_add)
        rw [eq, mat_range_mul_of_surjective hs]
      _ ≤ _ := mat_range_mul_le ..)
  obtain ⟨r,hr,hr'⟩ := hx.lift (hf.comp hi)
    ((isHom_id Z).sub ((hf.comp hj).comp hs')) (by
      rw [← mat_exact_iff.mp e, mat_range_le_ker, Matrix.mul_sub]
      simp only [← Matrix.mul_assoc, he, Matrix.mul_one, sub_self])
  exact ⟨_, (hi.comp hr).add (hj.comp hs'), by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hr', ← Matrix.mul_assoc, sub_add_cancel]⟩

end EpiSplit

namespace Pred

/-- Subquotients of nonempty finite sums. -/
def SumSQ (p : Pred K I) : Pred K I :=
  fun _ _ _ X => ∃ (u : FI) (V : RSys K I u), SumTree p V ∧ X.Subquotient V

variable {p : Pred K I}

lemma SumTree.sq (h : SumTree p X) : SumSQ p X :=
  ⟨⟨n⟩, X, h, .refl _⟩

lemma SumSQ.of (h : p X) : SumSQ p X := (SumTree.of h).sq

lemma SumSQ.subquotient (h : SumSQ p X) (hq : Y.Subquotient X) :
    SumSQ p Y := by
  obtain ⟨_,_,h,h'⟩ := h
  exact ⟨_, _, h, hq.trans h'⟩

lemma SumSQ.sum (hx : SumSQ p X) (hy : SumSQ p Y) : SumSQ p (X.sum Y) := by
  obtain ⟨_,_,hx,hx'⟩ := hx
  obtain ⟨_,_,hy,hy'⟩ := hy
  exact (hx.sum hy).sq.subquotient (hx'.sum hy')

structure SplitAtoms (p : Pred K I) : Prop where
  unit : SumSQ p (.unit K I)
  tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p A → p B → SumSQ p (A.tens B)
  dual ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ :
    p A → SumSQ p A.dual
  split ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ :
    p A → A.EpiSplit

namespace SplitAtoms

variable (h : SplitAtoms p)
include h

lemma tens_tree (hx : SumTree p X) (hy : SumTree p Y) : SumSQ p (X.tens Y) := by
  induction hx with
  | of hx =>
    induction hy with
    | of hy => exact h.tens hx hy
    | sum _ _ a b =>
      refine SumSQ.subquotient ?_ (subquotient_reindex _ (Equiv.prodSumDistrib ..))
      rw [reindex_prodSumDistrib]
      exact a.sum b
  | sum _ _ a b =>
    refine SumSQ.subquotient ?_ (subquotient_reindex _ (Equiv.sumProdDistrib ..))
    rw [reindex_sumProdDistrib]
    exact a.sum b

lemma dual_tree (hx : SumTree p X) : SumSQ p X.dual := by
  induction hx with
  | of hx => exact h.dual hx
  | sum _ _ a b => rw [dual_sum]; exact a.sum b

lemma tree_split (hx : SumTree p X) : X.EpiSplit := by
  induction hx with
  | of hx => exact h.split hx
  | sum _ _ a b => exact a.sum b

lemma sum_sq (hx : Generate p X) : SumSQ p X := by
  induction hx with
  | of hx => exact .of hx
  | unit => exact h.unit
  | sum _ _ a b => exact a.sum b
  | tens _ _ a b =>
    obtain ⟨_, _, a, a'⟩ := a
    obtain ⟨_, _, b, b'⟩ := b
    exact (h.tens_tree a b).subquotient (a'.tens b')
  | dual _ a =>
    obtain ⟨_, _, a, a'⟩ := a
    exact (h.dual_tree a).subquotient a'.dual
  | subquotient _ hq a => exact a.subquotient hq

lemma epiSplit (hx : Generate p X) : X.EpiSplit := by
  obtain ⟨_, _, a, a'⟩ := h.sum_sq hx
  exact (h.tree_split a).subquotient a'

lemma retract (hx : Generate p X) :
    ∃ (u : FI) (V : RSys K I u), SumTree p V ∧
      ∃ f g, X.IsHom V f ∧ V.IsHom X g ∧ g * f = 1 := by
  obtain ⟨u,V,hv,hq⟩ := h.sum_sq hx
  obtain ⟨g,hg,hs⟩ := (h.tree_split hv).epi_of_subquotient hq
  obtain ⟨f,hf,e⟩ := h.tree_split hv hg hs
  exact ⟨u,V,hv,f,g,hf,hg,e⟩

end SplitAtoms

end Pred

lemma EpiSplit.line_projector (hx : X.EpiSplit) {v : n → ℂ} (hv : X.IsSub (ℂ ∙ v)) :
    ∃ f, X.IsHom X f ∧ f *ᵥ v = v ∧ ∀ y, f *ᵥ y ∈ ℂ ∙ v := by
  obtain ⟨_, Y, i, hi, hi', e⟩ := hv.exists_mono
  obtain ⟨p,hp,he⟩ := hx.retraction hi hi'
  refine ⟨_, hi.comp hp, ?_, fun y => ?_⟩
  · have mem : v ∈ i.mulVecLin.range := e.symm ▸ Submodule.mem_span_singleton_self v
    obtain ⟨x,h⟩ := mem
    change i *ᵥ x = v at h
    rw [← h, mulVec_mulVec, Matrix.mul_assoc, he, Matrix.mul_one]
  · rw [← e, ← mulVec_mulVec]
    exact ⟨_,rfl⟩

lemma vector_chevalley_of_split [Chevalley]
    (h : ∀ e, (X.eval e).EpiSplit) : VectorChevalley X.group := by
  obtain ⟨e,v,hr,hv,hline⟩ :=
    Chevalley.line ℚ X.group X.zClosed_group X.definedOver_group
  have hs : (X.eval e).IsSub (ℂ ∙ v) := by
    refine isSub_iff_gen.mpr ⟨hr.definedOver_span, fun i => ?_⟩
    rw [eval_gen]
    intro z hz
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [mulVec_smul]
    exact Submodule.smul_mem _ _ ((hline _).mp (X.gen_mem_group i))
  obtain ⟨f,hf,he,hw⟩ := (h e).line_projector hs
  have rat : IsRationalPoint ℚ f.vec := (isRationalPoint_matrix_vec_iff _).mpr hf.rat
  let t := e.dual.tens e
  have key (g : GL n ℂ) :
      (t.eval g).val *ᵥ f.vec = f.vec ↔
        f * (e.eval g).val = (e.eval g).val * f :=
    glTens_dual_vec_iff ..
  refine ⟨t, f.vec, rat, ?_, fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · intro h0
    have : f = 0 := Matrix.ext (fun i j => congrFun h0 (j,i))
    rw [this, zero_mulVec] at he
    exact hv he.symm
  · refine fixes_tensor_zSubgroupClosureOver (S := Set.range X.gen) t rat ?_ g hg
    rintro _ ⟨i,rfl⟩
    rw [key, ← eval_gen]
    exact hf.gen_comm i
  · apply (hline _).mpr
    have z := hw ((e.eval g).val *ᵥ v)
    rwa [mulVec_mulVec, (key g).mp hg, ← mulVec_mulVec, he] at z

end OAI.NumberTheory.Transcendence.Groups.RSys
