module

import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceCuts

public import OAI.NumberTheory.Langlands.DG.DMap.DMapDiag
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.DG.PostH
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
public import OAI.NumberTheory.Langlands.DG.DMap.DMap
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Transporting a price display from all line evaluations -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open DG _root_.CategoryTheory

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
variable {C D : DGCat.{0}} [Stable C] [Stable D] {A B : TriCat.{0}}
variable {Γ : (ι → ℚ) → C.triCat ⥤ A} {Δ : (ι → ℚ) → D.triCat ⥤ B}

open MvPolynomial in
omit [Fintype ι] in
private lemma poly {p q : MvPolynomial ι ℂ}
    (h : ∀ x : ι → ℚ, p.eval (fun i => (x i : ℂ)) = q.eval (fun i => (x i : ℂ))) : p = q := by
  apply funext_set (s := fun _ => Set.range (fun r : ℚ => (r : ℂ)))
  · intro i; exact Set.infinite_range_of_injective Rat.cast_injective
  · intro y hy
    choose x hx using fun i => hy i (Set.mem_univ _)
    exact (show y = fun i => (x i : ℂ) from funext fun i => (hx i).symm) ▸ h x

theorem shows [ComparisonAPI] {P Q V W} (v : View d Γ P V) (m : Model d Δ Q W)
    (F : C ⟶ D) (relay : Relay Γ Δ P Q F.h 0 0) {r : ℝ} (pos : 0 < r)
    (h : ∀ x X, Q.Z ((Δ x).obj (F.obj X)) = r * P.Z ((Γ x).obj X))
    {z} (hz : z ∈ upper) :
    F.Shows (V z) (W z) r := by
  have a := ComparisonAPI.reach F.rep v m relay hz
  refine ⟨pos, ?_, fun _ _ x => by simpa using! a.high x, fun _ _ x => by simpa using! a.low x⟩
  intro X
  obtain ⟨p,_,ep,hp⟩ := v.charge X
  obtain ⟨q,_,eq,hq⟩ := m.charge (F.obj X)
  have e : q = MvPolynomial.C (r : ℂ) * p := by
    apply poly
    intro x
    simp [← eq, ← ep, h]
  rw [hp z hz, hq z hz, e]
  simp

end OAI.NumberTheory.Langlands.Probe

namespace OAI.NumberTheory.Langlands.Probe

open DG _root_.CategoryTheory

variable {ι : Type} (d : ι → ℕ)
variable {C D : DGCat.{0}}

-- Faster unification of panel components on either side
set_option backward.isDefEq.lazyProjDelta false in
/-- After applying a coefficient functor, probe panel is the old panel postcomposed. -/
def postPanel (F : C ⟶ D) :
    (F.diag (shape ℚ d)).h ⋙ (panel ℚ d D).flip ≅
    (panel ℚ d C).flip ⋙ (Functor.whiskeringRight _ _ _).obj F.h := by
  let S := shape ℚ d
  have h : F.diag S = DMap.mk (F.rep.post S) := by rw [← DMap.diag_mk, DMap.mk_rep]
  rw [h]
  refine Functor.isoWhiskerRight (DMap.hMk _) _ ≪≫ NatIso.ofComponents ?_ ?_
  · intro X
    exact eqToIso (lines_comp F.rep X)
  · intro X Y f
    -- Compare components before introducing large defeq goals in
    -- the kernel (particularly with privates unfolded).
    have square {I J : Type} [Category.{0} I] [Category.{0} J]
        {A B U V : I ⥤ J} {a : A = U} {b : B = V} {p : A ⟶ B} {q : U ⟶ V}
        (k : ∀ t, HEq (p.app t) (q.app t)) :
        p ≫ (eqToIso b).hom = (eqToIso a).hom ≫ q := by
      subst U V
      simpa using (NatTrans.ext' (funext fun t => eq_of_heq (k t)) : p = q)
    apply square
    intro t
    exact heq_of_eq (atV_post_enh _ _ _)


variable [Stable C] [Stable D] [Fintype ι]

theorem shows_diag [PricingAPI] [ComparisonAPI]
    {F : C ⟶ D} {P : Price C.triCat} {Q : Price D.triCat}
    (p : P.Complete) (q : Q.Complete) {r}
    (h : F.Shows P Q r) {z} (hz : z ∈ upper) :
    (F.diag (shape ℚ d)).Shows (price d ⟨P,p⟩ z) (price d ⟨Q,q⟩ z) r := by
  let i x X :
      (tests ℚ d D x).obj ((F.diag (shape ℚ d)).obj X) ≅
      F.obj ((tests ℚ d C x).obj X) := ((postPanel d F).app X).app (bundle d x)
  refine shows (model d ⟨P,p⟩).toView (model d ⟨Q,q⟩) _
    ⟨?_,?_,?_⟩ h.pos ?_ hz
  · intro x X _ a
    rw [sub_zero]
    exact fun _ k => Q.high_iso ((h.ge_iff.mpr a) k) (i x X).symm
  · intro x X _ a
    rw [add_zero]
    exact Q.low_iso (h.low a) (i x X).symm
  · exact fun x => ⟨r,h.pos,fun X => ((Q.mass_iso (i x X)).trans (h.mass _)).le⟩
  · exact fun x X => (Q.Z_iso (i x X)).trans (h.charge _)

end OAI.NumberTheory.Langlands.Probe
