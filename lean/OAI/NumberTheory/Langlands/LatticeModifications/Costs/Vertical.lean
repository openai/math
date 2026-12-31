module

public import OAI.NumberTheory.Langlands.LatticeModifications.Costs

/-! The depth directions span all verticals. -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Costs

open AG Lab

variable {k : Type} [CommRing k]
  {X : Space k} {G : GD X} {t : Parameter G}
  {σ : Type} (C : Costs t)

lemma split_vq {z : σ ⊕ C.ν → ℚ} (h : C.width z = 0) :
    ∃ d e, C.vq d - C.vq e = z := by
  let y := C.vert z
  obtain ⟨n,hn⟩ := C.bound y
  let e := n • C.scalar
  have ok : e.val - y ∈ C.E := by
    change VDivR.Eff (C.cost (qr (n • C.top - y)))
    rw [map_sub,map_sub,map_nsmul,map_nsmul,C.cost_top]
    exact hn
  refine ⟨⟨_, ok⟩, e, C.label_ext (by simp [h]) ?_⟩
  rw [map_sub,C.vert_vq,C.vert_vq]
  change -(e.val - y) - -e.val = y
  abel

lemma depth_span [Finite σ] (M : Submodule ℂ (σ ⊕ C.ν → ℂ))
    (gen : ∀ d, rc (qr (C.vq d)) ∈ M)
    {z : σ ⊕ C.ν → ℂ} (h : C.width z = 0) : z ∈ M := by
  classical
  cases nonempty_fintype (σ ⊕ C.ν)
  rw [← Finset.univ_sum_single z]
  refine M.sum_mem ?_
  rintro (i|i) _
  · rw [show z (.inl i) = 0 from congrFun h i]
    simp
  · let u := Sum.inr (α := σ) i
    let y : σ ⊕ C.ν → ℚ := Pi.single u 1
    have w : C.width y = 0 := by
      funext j
      change y (Sum.inl j) = 0
      simp [y, u]
    obtain ⟨d,e,r⟩ := C.split_vq w
    have eq : Pi.single u (z u) = z u • rc (qr y) := by
      funext j
      by_cases g : j = u <;> simp [rc_apply,qr_apply,y,g]
    change Pi.single u (z u) ∈ M
    rw [eq, ← r,map_sub,map_sub]
    exact M.smul_mem _ (M.sub_mem (gen d) (gen e))

end OAI.NumberTheory.Langlands.LatticeModifications.Costs
