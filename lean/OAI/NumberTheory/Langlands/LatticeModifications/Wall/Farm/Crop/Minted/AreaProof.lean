module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Area
public import OAI.NumberTheory.Langlands.AG.BoundCriterion
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop.Minted.AreaPatch
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Fertile.Roots
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Area bound by valuation rows
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Farm.Crop.Minted

variable {R : Roster} {S : Shape R} {O : Layer S}
variable {M : Farm O} {d : ℕ}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
variable {θ : M.Current d} {μ : O.Tax}

variable {C : M.Crop} (h : C.Minted d θ μ)
include h

variable [ChartDimAPI R.k] [RowsAPI R.k] (normal : NormalForBounds R.k)
include normal

lemma bound (hp : M.SpecialPure d)
    {I : Finset C.ι} {s : M.special.gd.Pixel} (hg : C.Gathers I s)
    (v : VDivR M.param) (hn : ∀ i, i ∉ I → (C.row i).eval v ≤ 0) :
    VDivR.BoundedBy v (ptMap M.spIncl '' s.set) := by
  have f := h.fertile
  apply VDivR.BoundedBy.criterion normal f.chart f.normal f.good.dense
    (f.closed.pt.isClosedMap _ s.closed)
  intro a ha hr
  obtain ⟨x,hx⟩ := f.range.ge hr.1
  have min : IsMin x := by
    intro y le
    rw [← f.le_iff,hx] at le ⊢
    exact hr.2 (f.range.le ⟨_,rfl⟩) le
  obtain ⟨i,e,-⟩ := h.covers _ (hp x min)
  rw [hr.eval_unique f.chart f.normal f.good.dense rfl (e.symm.trans hx)]
  exact hn i (fun hi => ha ⟨x,(h.marks hg i x e).mp hi,hx⟩)

-- A center through which there is no better row gives the bound.
private lemma dominated_aux (hp : M.SpecialPure d)
    (a : M.param.Touch) (w : VDivR M.param)
    (hw : ∀ i, (C.row i).center ⤳ a.center → (C.row i).eval w ≤ 0) :
    a.eval w ≤ 0 := by
  classical
  let I : Finset C.ι := Finset.univ.filter (fun i => ¬ ((C.row i).center ⤳ a.center))
  obtain ⟨s,hg⟩ := h.gather_exists I
  refine VDivR.BoundedBy.touch (h.bound normal hp hg w (fun i hi => hw i (by simpa [I] using hi)))
    (h.fertile.closed.pt.isClosedMap _ s.closed) a ?_
  rintro ⟨x,hx,e⟩
  obtain ⟨i,hi,hix⟩ := (hg x).mp hx
  exact (Finset.mem_filter.mp hi).2 (e ▸ hix)

lemma dominated (hp : M.SpecialPure d)
    (a : M.param.Touch) (v : VDivR M.param) :
    ∃ i, (C.row i).center ⤳ a.center ∧ a.eval v ≤ (C.row i).eval v := by
  classical
  let J : Finset C.ι := Finset.univ.filter (fun i => (C.row i).center ⤳ a.center)
  have n : J.Nonempty := by
    by_contra q
    have := h.dominated_aux normal hp a (VDivR.scalar _) (fun i hi =>
      (q ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩).elim)
    simp at this
    exact not_le_of_gt one_pos this
  obtain ⟨i,hi,m⟩ := J.exists_max_image (fun i => (C.row i).eval v) n
  refine ⟨i,(Finset.mem_filter.mp hi).2,?_⟩
  have q := h.dominated_aux normal hp a (v - (C.row i).eval v • VDivR.scalar _)
    (fun j hj => by simpa using m j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
  rwa [map_sub,map_smul, a.eval_scalar, smul_eq_mul, mul_one, sub_nonpos] at q

omit h in
theorem API [ECyAPI R.k] [Cup.API R.k] : AreaAPI R where
  area h := h.hasArea
  patch h := h.hasPatch
  gather h := h.gather_exists
  bounded h := h.bound normal
  dominant h := h.dominated normal

end Farm.Crop.Minted
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
