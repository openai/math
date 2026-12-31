module

public import OAI.NumberTheory.Langlands.HilbRep.HarmonicCopies
public import OAI.NumberTheory.Langlands.HilbRep.TimeDecomp.Decomp
public import OAI.NumberTheory.Langlands.HilbRep.Mode
import OAI.NumberTheory.Langlands.ModeIrred

/-!
# Mode subspaces and decomposition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open Module
open scoped InnerProductSpace

variable {K : Type*} [Group K] [TopologicalSpace K] {H : HilbRep (TimeGroup K)}

theorem Unitary.orthogonal_mode (h : H.Unitary) {p q : TimeMode K} (hne : p ≠ q) :
    H.mode p ⟂ H.mode q :=
  h.orthogonal_isotypic p.simple q.simple (hne ∘ (p.iso_iff q).mp)

theorem Unitary.timeDecomp (h : H.Unitary) (hd : H.DenseModes)
    (hf : ∀ p, FiniteDimensional ℂ (H.mode p)) : Nonempty H.TimeDecomp := by
  let n (p : TimeMode K) := finrank ℂ (H.From p.urep)
  let c (p : TimeMode K) : H.Copies p.urep (n p) :=
    haveI := hf p
    haveI : FiniteDimensional ℂ (H.From p.urep) := finiteDimensional_from
    (h.copies p.simple).some
  refine ⟨n, fun i => (c i.1).emb i.2, fun i => (c i.1).intertwines i.2, IsHilbertSum.mk ?_ ?_⟩
  · rintro ⟨p,i⟩ ⟨q,j⟩ e x y
    by_cases hp : p = q
    · subst q
      exact (c p).orth (show i ≠ j by rintro rfl; contradiction) x y
    exact (h.orthogonal_mode hp).inner_eq ((c p).mem i x) ((c q).mem j y)
  · rw [← Submodule.dense_iff_topologicalClosure_eq_top.mp hd]
    apply Submodule.topologicalClosure_mono
    exact iSup_le fun p => (c p).full.trans (iSup_le fun j =>
      le_iSup (fun i : (q : TimeMode K) × Fin (n q) => ((c i.1).emb i.2).range) ⟨p,j⟩)

namespace TimeDecomp

variable (D : H.TimeDecomp)

theorem mem_mode (i : D.Index) (x) : D.emb i x ∈ H.mode i.1 :=
  H.mem_isotypic i.1.urep (From.mk (D.emb i).toLinearMap (D.emb_act i)) x

theorem hasSum_emb (x : H) : HasSum (fun i => D.emb i (D.sum.linearIsometryEquiv x i)) x := by
  simpa using D.sum.hasSum_linearIsometryEquiv_symm (D.sum.linearIsometryEquiv x)

theorem inner_emb (x : H) (i : D.Index) (v) :
    ⟪D.emb i v,x⟫_ℂ = ⟪v,D.sum.linearIsometryEquiv x i⟫_ℂ := by
  classical
  refine Eq.trans ?_ (lp.inner_single_left i v (D.sum.linearIsometryEquiv x))
  rw [← D.sum.linearIsometryEquiv.symm.inner_map_map,
    D.sum.linearIsometryEquiv_symm_apply_single, LinearIsometryEquiv.symm_apply_apply]

theorem coord_zero (h : H.Unitary) {p} {x : H} (hx : x ∈ H.mode p) {i : D.Index}
    (hi : i.1 ≠ p) : D.sum.linearIsometryEquiv x i = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ), ← D.inner_emb]
  exact (h.orthogonal_mode hi).inner_eq (D.mem_mode i _) hx

/-- The copies at a given mode exhaust its isotypic subspace. -/
def copies (h : H.Unitary) (p : TimeMode K) : H.Copies p.urep (D.mult p) where
  emb i := D.emb ⟨p,i⟩
  intertwines i := D.emb_act ⟨p,i⟩
  orth := D.sum.OrthogonalFamily.comp (f := Sigma.mk p) (by intro i j e; simpa using e)
  full := by
    classical
    intro x hx
    let s : Finset D.Index := Finset.univ.image (Sigma.mk p)
    rw [← (D.hasSum_emb x).tsum_eq, tsum_eq_sum (s := s)]
    · apply Submodule.sum_mem
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact (le_iSup (fun k => LinearMap.range (D.emb ⟨p,k⟩).toLinearMap) j) ⟨_,rfl⟩
    · rintro ⟨q,j⟩ hi
      have hq : q ≠ p := by rintro rfl; exact hi (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      rw [D.coord_zero h hx (i := ⟨q,j⟩) hq, map_zero]

theorem finrank_mode (h : H.Unitary) (p : TimeMode K) :
    finrank ℂ (H.mode p) = D.mult p * p.dim :=
  (D.copies h p).finrank_eq

theorem finrank_from (h : H.Unitary) (p : TimeMode K) :
    finrank ℂ (H.From p.urep) = D.mult p :=
  (D.copies h p).finrank_from h p.simple

include D

theorem finiteDimensional_mode (h : H.Unitary) (p : TimeMode K) :
    FiniteDimensional ℂ (H.mode p) :=
  (D.copies h p).finiteDimensional

theorem denseModes : H.DenseModes := by
  intro x
  refine mem_closure_of_tendsto (D.hasSum_emb x) (Filter.Eventually.of_forall fun _ => ?_)
  exact Submodule.sum_mem _ fun i _ => le_iSup H.mode i.1 (D.mem_mode i _)

end TimeDecomp
end OAI.NumberTheory.Langlands.HilbRep
