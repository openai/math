module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Slot
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Tables

/-!
# Sail panel slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open _root_.CategoryTheory AG Space Wall QC
open Link
variable {R : Roster} {S : Shape R} {A : R.Alg}

variable (j : S.Panel)

def panelSlot {X : Space R.k} (f : X ⟶ S.sailSpace) : Slot X where
  idx := S.Seat j
  line := (S.sailLine j).pull f
  t i := Sec.pull f (Sec.map (S.sailQ j)
    { eval := fun _ => Pi.single i 1
      naturality := by
        intro A B _ _ φ _
        funext k
        change φ.hom ((Pi.single i 1 : S.Seat j → A) k) = (Pi.single i 1 : S.Seat j → B) k
        simp [Pi.single_apply, apply_ite φ.hom] })
  gen := by
    intro A x
    apply top_unique
    intro y _
    let q : (S.Seat j → A) →ₗ[A] (((S.sailLine j).pull f).sheaf.obj x) :=
      (S.sailQ j).appL (f.app x)
    have surj : Function.Surjective q := S.surjective_sailQ j _
    obtain ⟨v, rfl⟩ := surj y
    rw [show v = ∑ i, v i • (Pi.single i 1 : S.Seat j → A) from
      by ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

def panel (y : S.sailSpace A) : Grass (S.sailForms j) 1 A :=
  (DirSpace.proj _ j).app (S.sailProj.app y)

def grip (y : S.sailSpace A) (e : (S.sailLine j).Frame y) :
    (S.Seat j → A) →ₗ[A] A :=
  e.coeffL.toLinearMap ∘ₗ (S.sailQ j).appL y

lemma grip_surj (y : S.sailSpace A) (e : (S.sailLine j).Frame y) :
    Function.Surjective (grip j y e) :=
  e.coeffL.surjective.comp (S.surjective_sailQ j _)

lemma grip_ker (y : S.sailSpace A) (e : (S.sailLine j).Frame y) :
    LinearMap.ker (grip j y e) = (panel j y).pt.kernel := by
  rw [grip, LinearMap.ker_comp_of_ker_eq_bot _ e.coeffL.ker]
  exact Grass.ker_q (panel j y)

lemma harness_unit [IsLocalRing A] (y : S.sailSpace A) (e : Harness y) :
    ∃ i, IsUnit (e.vec j i) := by
  obtain ⟨v, hv⟩ := grip_surj j y (e.e j) 1
  by_contra! h
  have bad : 1 ∈ IsLocalRing.maximalIdeal A := by
    rw [← hv, ← (Pi.basisFun A (S.Seat j)).sum_repr v, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_smul, Pi.basisFun_apply]
    exact Submodule.smul_mem _ _ (h i)
  exact (show ¬ IsUnit (1 : A) from bad) isUnit_one

private lemma grass_ext (x y : Grass (S.sailForms j) 1 A)
    (h : x.pt.kernel = y.pt.kernel) : x = y := by
  rcases x with ⟨_,x⟩
  rcases y with ⟨_,y⟩
  congr
  exact QuotientPoint.ext h

lemma panel_match [IsLocalRing A] {X : Space R.k} (f : X ⟶ S.sailSpace) (x y : X A)
    (h : (panelSlot j f).Match x y) :
    panel j (f.app x) = panel j (f.app y) := by
  obtain ⟨e⟩ := Line.Frame.nonempty (S.sailLine j) (f.app x)
  obtain ⟨d⟩ := Line.Frame.nonempty (S.sailLine j) (f.app y)
  obtain ⟨a, ha⟩ := h ⟨e.coeffL⟩ ⟨d.coeffL⟩
  have eq : grip j _ e = a • grip j _ d := by
    refine (Pi.basisFun A _).ext fun i => ?_
    rw [Pi.basisFun_apply]
    exact ha i
  obtain ⟨v,hv⟩ := grip_surj j _ e 1
  rw [eq, LinearMap.smul_apply, smul_eq_mul] at hv
  have u : IsUnit a := IsUnit.of_mul_eq_one _ hv
  apply grass_ext
  change (show Submodule A (S.Seat j → A) from _) = _
  rw [← grip_ker j _ e, ← grip_ker j _ d, eq]
  ext
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_mul]
  exact u.mul_right_eq_zero

lemma proj_match [IsLocalRing A] {X : Space R.k} (f : X ⟶ S.sailSpace) (x y : X A)
    (h : ∀ j, (panelSlot j f).Match x y) :
    S.sailProj.app (f.app x) = S.sailProj.app (f.app y) :=
  WidePoint.ext rfl (funext fun j => panel_match j f x y (h j))

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
