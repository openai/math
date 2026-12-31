module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Cross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
public import OAI.CategoryTheory.Langlands.TensorRightExactness

/-! # Cover on tensor from disjoint losses -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open ArithmeticIntersections Arith
open scoped Ac
variable {R : Arith}

namespace Cross

open CategoryTheory.Langlands

variable {A B : R.Bundle} {f g : Mor A.gen A.gen}

lemma part (h : A.Rat A f) :
    ∃ X ≤ A.form, A.shadow X = A.domain A f ∧ X.Integral A.form f := by
  obtain ⟨X,hx,hX⟩ := A.exists_shadow _ h.fiber_domain
  have e := (X.rep.rat_map A (A.fromForm hx)).seq h
  have eq := h.domain_pre (C := X.rep) (A.fromForm hx)
  rw [A.map_fromForm, Mor.aid_seq] at e eq
  have integral : X.rep.Integral A f := e.domain_eq_top.mp (by
    rw [eq, eq_top_iff, ← Mor.push_le_iff,Mor.push_top,A.range_fromForm,hX])
  refine ⟨X,hx,hX,?_⟩
  rw [← X.form_rep,Bundle.integral_form]
  exact integral

lemma of_domain (hf : A.Rat A f) (hg : A.Rat A g)
    (hs : A.domain A f ⊔ A.domain A g = ⊤) : Cross A.form f g := by
  obtain ⟨X,hx,hX,ix⟩ := part hf
  obtain ⟨Y,hy,hY,iy⟩ := part hg
  obtain ⟨S,h,j,e⟩ := A.exists_lub_shadow hx hy
  rw [hX,hY,hs] at e
  have eq : S = A.form := le_antisymm h (by
    rw [← A.shadow_le_shadow le_rfl h,e]
    exact le_top)
  exact ⟨X,Y,eq ▸ j,ix,iy⟩


private lemma strip {X Y : R.C} (U : Sb X) (V : Sb Y)
    (hz : IsZeroA (U.quot ⊗ₒ V.quot)) :
    (tRight Y).sub U ⊔ (tLeft X).sub V = ⊤ := by
  have h : ExactA U.incl U.proj := ExactA.iff_range.mpr (by simp)
  have k : ExactA V.incl V.proj := ExactA.iff_range.mpr (by simp)
  have e := (exact_desc_tensor R.rightExact_left R.rightExact_right
    h U.proj_epic k V.proj_epic).1.range
  rw [bip.range_desc, hz.eq_to (U.proj ⊗ₐ V.proj), Mor.ker_zero] at e
  exact e

lemma tensor {g : Mor B.gen B.gen}
    (hf : A.Rat A f) (hg : B.Rat B g)
    (hz : IsZeroA ((A.domain A f).quot ⊗ₒ (B.domain B g).quot)) :
    Cross (A.form.tensor B.form) (f ▷ₐ B.gen) (A.gen ◁ₐ g) := by
  rw [A.tensor_form]
  apply of_domain (hf.wr B) (hg.wl A)
  rw [hf.domain_wr,hg.domain_wl]
  exact strip _ _ hz

end Cross
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
