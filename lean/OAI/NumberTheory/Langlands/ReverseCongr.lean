module

public import OAI.NumberTheory.Langlands.DegreeTensorDefs
import OAI.NumberTheory.Langlands.Degree.HNScale
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# Transporting reverse degree estimates
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands

section
variable {L M : Type*} [CompleteLattice L] [Ranked L] [CompleteLattice M] [Ranked M]

/-- Order isomorphisms preserving rank and degree. -/
structure Degree.Correspond (D : Degree L) (E : Degree M) (e : L ≃o M) : Prop where
  rank (x : L) : rk (e x) = rk x
  degree (x : L) : E (e x) = D x

namespace Degree.Correspond

variable {D : Degree L} {E : Degree M} {e : L ≃o M} (h : D.Correspond E e)
include h

theorem symm : E.Correspond D e.symm where
  rank y := by rw [← h.rank, OrderIso.apply_symm_apply]
  degree y := by rw [← h.degree, OrderIso.apply_symm_apply]

theorem rank_top : rk (⊤ : M) = rk (⊤ : L) := by rw [← h.rank, map_top]
theorem degree_top : E ⊤ = D ⊤ := by rw [← h.degree, map_top]

variable [CutOK L] [CutOK M]

theorem law : E.hn.law = D.hn.law := by
  simpa using D.scale_hn_law E e zero_lt_one (by simpa using h.rank) (by simpa using h.degree)

theorem profit : E.profit = D.profit := by
  ext t
  apply EReal.coe_eq_coe_iff.mp
  rw [coe_profit, coe_profit, ← e.surjective.iSup_comp]
  simp only [net, h.rank, h.degree]

theorem tilt (J : CutTilt L) :
    (D + J.degree).Correspond (E + (J.refMap e).degree) e where
  rank := h.rank
  degree x := by
    simp only [add_apply, CutTilt.degree_apply, CutTilt.bonus, CutTilt.refMap, List.map_map,
      Function.comp_def, ← map_inf, h.degree, h.rank]

omit [CutOK L] [CutOK M] in
theorem uses (J : CutTilt L) :
    (J.refMap e).Uses (fun x => E x ≠ ⊥) ↔ J.Uses (fun x => D x ≠ ⊥) := by
  simp only [CutTilt.uses_refMap, Function.comp_def, h.degree]

end Degree.Correspond

end

theorem CutTilt.surjective_refMap {L M : Type*} [Preorder L] [Preorder M] (e : L ≃o M) :
    Function.Surjective fun J : CutTilt L => J.refMap e := by
  intro K
  refine ⟨K.refMap e.symm, ?_⟩
  simp only [← refMap_comp, show e ∘ e.symm = id from funext e.apply_symm_apply, refMap_id]

namespace IndepPair

variable {L M N L' M' N' : Type*}
  [CompleteLattice L] [Ranked L] [CompleteLattice M] [Ranked M] [CompleteLattice N] [Ranked N]
  [CompleteLattice L'] [Ranked L'] [CompleteLattice M'] [Ranked M']
  [CompleteLattice N'] [Ranked N']
  {D : Degree L} {E : Degree M} {H : Degree N}
  {D' : Degree L'} {E' : Degree M'} {H' : Degree N'}
  {P : IndepPair L M N} {P' : IndepPair L' M' N'}
  {e : L ≃o L'} {f : M ≃o M'} {g : N ≃o N'}

theorem LeftLower.congr (h : P.LeftLower D E H)
    (hd : D.Correspond D' e) (he : E.Correspond E' f) (hh : H.Correspond H' g)
    (hl : ∀ a, g (P.left a) = P'.left (e a)) :
    P'.LeftLower D' E' H' := by
  intro a
  obtain ⟨x,rfl⟩ := e.surjective a
  rw [← hl, hd.degree, hd.rank, he.degree_top, he.rank_top, hh.degree]
  exact h _

theorem Reverse.congr [CutOK L] [CutOK M] [CutOK N] [CutOK L'] [CutOK M'] [CutOK N']
    (h : P.Reverse D E H)
    (hd : D.Correspond D' e) (he : E.Correspond E' f) (hh : H.Correspond H' g)
    (hl : ∀ a, g (P.left a) = P'.left (e a))
    (hr : ∀ b, g (P.right b) = P'.right (f b)) :
    P'.Reverse D' E' H' where
  left := h.left.congr hd he hh hl
  right := h.right.congr he hd hh hr
  upper J K := by
    obtain ⟨J,rfl⟩ := CutTilt.surjective_refMap e J
    obtain ⟨K,rfl⟩ := CutTilt.surjective_refMap f K
    have eq : (P.cylinders J K).refMap g = P'.cylinders (J.refMap e) (K.refMap f) := by
      simp only [cylinders, CutTilt.refMap_append, ← CutTilt.refMap_comp, Function.comp_def,
        hl, hr]
    rw [hd.uses, he.uses]
    intro hj hk t
    rw [← eq, (hh.tilt _).profit, (hd.tilt _).law, (he.tilt _).law]
    exact h.upper _ _ hj hk t

end IndepPair
end OAI.NumberTheory.Langlands
