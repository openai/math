module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pull
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Relay
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Adjusting gate certificates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

variable {X : Dial} {R S : Stand X}
    {A B A' B' : X.C.Obj ⥤ X.C.Obj} {α : A ⟶ B} {β : A' ⟶ B'}
    {z : ℍ} {b b' r k k' η η' : ℝ}

lemma Gate.Fits.mono {g : Gate X} (h : g.Fits z η) (he : η ≤ η') :
    g.Fits z η' :=
  ⟨h.lower, h.upper, h.mass,
    fun V => (h.charge V).trans (mul_le_mul_of_nonneg_right he ((X.price z).mass_nonneg V))⟩

lemma Gate.Tiny.mono {g : Gate X} (h : g.Tiny R η) (hη : 0 < η) (he : η ≤ η') :
    g.Tiny R η' := by
  intro V m hv
  refine (h hv).trans (mul_le_mul_of_nonneg_right he ?_)
  exact nonneg_of_mul_nonneg_right ((g.fee_nonneg _).trans (h hv)) hη

lemma Gate.Covers.mono {g : Gate X} (h : g.Covers α b r k)
    (hb : b' ≤ b) (hk : k ≤ k') :
    g.Covers α b' r k' := by
  intro w hm hr V p
  refine (h w hm (hr.trans hb) V p).trans ?_
  exact mul_le_mul_of_nonneg_right hk (g.fee_nonneg _)

lemma Stand.Latches.mono (h : R.Latches α z b r k η)
    (hb : b' ≤ b) (hk : k ≤ k') (hη : 0 < η) (he : η ≤ η') :
    R.Latches α z b' r k' η' := by
  obtain ⟨g,F,C,T⟩ := h
  exact ⟨g,F.mono he,C.mono hb hk,T.mono hη he⟩


lemma Stand.Latches.force (h : R.Latches α z b r k η)
    (force : ∀ g : Gate X, g.Fits z η → g.Tiny R η → g.Tiny S η) :
    S.Latches α z b r k η := by
  obtain ⟨g,F,C,T⟩ := h
  exact ⟨g,F,C,force g F T⟩

lemma Stand.Latches.dress (h : R.Latches α z b r k η)
    {p : X.C ⟶ X.C} (s : X.Shows X p r)
    (post : ∀ V, ∃ (i : p.obj (A.obj V) ≅ A'.obj V)
      (j : p.obj (B.obj V) ≅ B'.obj V),
      p.h.map (α.app V) ≫ j.hom = i.hom ≫ β.app V) :
    R.Latches β z b 1 k η := by
  obtain ⟨g,F,C,T⟩ := h
  refine ⟨g,F,?_,T⟩
  intro w hw hwb V d
  obtain ⟨_,_,sq⟩ := post V
  rw [one_mul, miss_square _ _ sq, miss_shows (s w)]
  exact C w hw hwb V d

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
