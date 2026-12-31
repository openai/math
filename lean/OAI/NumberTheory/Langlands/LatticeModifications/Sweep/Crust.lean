module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Oven

/-!
# Finite assays suffice
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe Flash
variable [PricingAPI] {X : Dial}

/-- A finite list of home assays suffices, chosen even before the
height. Thus an oven acquisition criterion may restrict the number
of assays at each height. -/
lemma finite_cakes [PinionAPI] {ι : Type} (d : ℕ) {m : Meter} (ok : m.OK)
    {χ : X.C.Obj → ℂ} {v : X.C.Obj} {test : ι → X.C.Obj}
    (h : (X.price I).BddCharge χ) (box : Rare test v)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ L : Finset ι, ∀ y, ∃ ε > 0,
      ∀ {F G : Enh X.C X.C} {α : F ⟶ G}
        {home payroll} {a b r}, Oven d α r ε y home payroll →
        (∀ i ∈ L, test i ∈ home) → χ ∈ payroll →
        0 < r → a ≤ ε → |b| ≤ ε → m.Clutches X X G.h.obj a b r →
          dist (r • χ (G.h.obj v)) (χ v) ≤ δ := by
  obtain ⟨K,nn,bound⟩ := h.bound
  obtain ⟨L,η,pos',criterion⟩ := box (show 0 < δ/(K+1) by positivity)
  obtain ⟨k,_,get⟩ := Spark.obtain d I 0
  refine ⟨L,fun y => ?_⟩
  obtain ⟨ε,works⟩ := get m ok η pos' y
  refine ⟨ε,works.pos,?_⟩
  intro F G α home payroll a b r oven covers member hr ha hb cl
  obtain ⟨D,_,l,e,val⟩ := (oven a b I 0 k η m hr ha hb cl).2 _ member v
  obtain ⟨U,p,f,_,t⟩ := works.offer l
  have small : (X.price I).mass (U.obj v) ≤ δ/(K+1) :=
    criterion _ f (fun i hi => t ⟨covers i hi,rfl⟩)
  obtain ⟨_,tri⟩ := p v
  have diff : χ (D.output v) - χ v = χ (U.obj v) := by
    rw [← e,output,h.charge tri.ext]; abel
  rw [← val,dist_eq_norm_sub,diff]
  refine (bound _).trans ((mul_le_mul_of_nonneg_left small nn).trans ?_)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
