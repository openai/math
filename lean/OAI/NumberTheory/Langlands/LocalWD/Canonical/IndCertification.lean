module

public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.IndAPI
public import OAI.NumberTheory.Langlands.GeomAPI
public import OAI.NumberTheory.Langlands.MonodromyAPI
import OAI.NumberTheory.Langlands.LocalWD.Canonical.Certification
import OAI.NumberTheory.Langlands.WD.WDIndBasic

/-!
# Compatibility with induction

Align frames for the extension. The map induced by projection
to the chosen coset gives the desired isomorphism: injectivity
follows from separation by translates.
-/

namespace OAI.NumberTheory.Langlands.LocalWD.Canonical

open Langlands

open Function Local Langlands.LocalWeil Comparison

section

variable {k G H W : Type} [Field k] [Group G] [Group H] [TopologicalSpace G]
  [IsTopologicalGroup G] {f : H →* G} [f.range.FiniteIndex] {X : FRep k H}

private theorem separate (ho : IsOpen (f.range : Set G))
    {π : W → G} (hd : DenseRange π)
    (x : X.ind f) (hx : ∀ w, X.indCounit f ((X.ind f).ρ (π w)⁻¹ x) = 0) : x = 0 := by
  refine FRep.ind_ext fun g => ?_
  obtain ⟨w,h,e⟩ := hd.exists_mem_open
    (ho.preimage (show Continuous (fun y => g * y) from continuous_const.mul continuous_id'))
    ⟨g⁻¹, show g * g⁻¹ ∈ f.range from (mul_inv_cancel g).symm ▸ f.range.one_mem⟩
  have a := hx w
  rw [FRep.indCounit_apply, FRep.indEval_ρ, one_mul] at a
  rw [show g = f h * (π w)⁻¹ by rw [e, mul_inv_cancel_right],
    FRep.indEval_mul, a, map_zero, map_zero]

variable {S W' : Type} [CommRing S] [Algebra k S] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  [Group W'] [TopologicalSpace W'] [WeilDegree W']
  {j : W' →* W} [j.range.FiniteIndex]
  {C : Comparison k G W S} {C' : Comparison k H W' S}
  {D : WD k W} {D' : WD k W'}

private theorem via_frames (a : C.Aligned C' f j)
    (hd : DenseRange C.π)
    (hf : Injective f) (ho : IsOpen (f.range : Set G))
    (hj : WeilDegree.Compatible j) (he : Topology.IsOpenEmbedding j)
    (hi : j.range.index = f.range.index)
    (F : C.Frame (X.ind f) D) (F' : C'.Frame X D') :
    D.Iso (D'.ind j hj he.isOpenMap) := by
  let m := D'.indAdj D j hj he.isOpenMap (a.arrow hj F F' (X.indCounit f))
  have dim : D.r.dim = (D'.r.ind j).dim := by
    rw [F.dim, X.dim_ind hf, D'.r.dim_ind he.injective, F'.dim, hi]
  have inj : Injective m.r.toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx =>
      a.arrow_separates hj F F' (X.indCounit f) (separate ho hd) x fun w => ?_
    rw [← WD.indEval_adj D' D j hj he.isOpenMap]
    change m x = 0 at hx
    change D'.r.indEval j w⁻¹ (m x) = 0
    rw [hx, map_zero]
  exact ⟨.ofBijective m ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩⟩

end

public theorem getInd [PeriodRings] [PeriodRingFacts] [PeriodMonodromy] [IndGeomAPI] :
    LocalWDIndAPI where
  localWD_galInd {p _ K _ _ _ L _ _ _ X} hX f _ hf := by
    obtain ⟨_,_,_,_,_,e,⟨a⟩,h,h'⟩ := aligned p f hf
    obtain ⟨F⟩ := h _ (hX.galInd f hf)
    obtain ⟨F'⟩ := h' _ hX
    have fin := f.base.finite_of_continuous_local hf.continuous
    exact via_frames a (by rw [e]; exact denseRange_toGalois K)
      (f.injective_galMap fin) (f.isOpen_range fin)
      (compatible_map f hf.continuous) (isOpenEmbedding_map f hf.continuous)
      (index_map_eq f hf.continuous) F F'

end OAI.NumberTheory.Langlands.LocalWD.Canonical
