module
public import OAI.NumberTheory.ShaAV.PV.Product
public import OAI.NumberTheory.ShaAV.PV.Forms

/-! # Forms on products -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.PV

/-- Pullback all scalar functions along a map of sets. -/
def precomp {α β : Type*} (f : α → β) : (β → ℂ) →ₐ[ℂ] (α → ℂ) :=
  AlgHom.pi fun x => Pi.evalAlgHom ℂ (fun _ => ℂ) (f x)

variable (X Y : PV) {d : ℕ}

/-- Forms on the Segre product are spanned by external products of forms. -/
theorem forms_prod (d : ℕ) :
    (X.prod Y).forms d =
      ((X.forms d).map (precomp Prod.fst).toLinearMap *
        (Y.forms d).map (precomp Prod.snd).toLinearMap :
        Submodule ℂ (X × Y → ℂ)) := by
  rw [← (X.prod Y).forms_pow d, ← X.forms_pow d, ← Y.forms_pow d,
    Submodule.map_pow, Submodule.map_pow, ← mul_pow]
  congr 1
  rw [forms_one, forms_one, forms_one, Submodule.map_span, Submodule.map_span,
    Submodule.span_mul_span]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨ij,rfl⟩
    exact ⟨_,⟨_,⟨(ofLex ij).1,rfl⟩,rfl⟩,_,⟨_,⟨(ofLex ij).2,rfl⟩,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
    exact ⟨toLex (i,j),rfl⟩

theorem prod_mem {f : X → ℂ} {g : Y → ℂ} (hf : f ∈ X.forms d) (hg : g ∈ Y.forms d) :
    (fun z => f z.1 * g z.2) ∈ (X.prod Y).forms d := by
  rw [X.forms_prod Y]
  exact Submodule.mul_mem_mul (Submodule.mem_map.mpr ⟨_,hf,rfl⟩)
    (Submodule.mem_map.mpr ⟨_,hg,rfl⟩)

variable {p : X × Y → ℂ}

theorem prod_induction (hp : p ∈ (X.prod Y).forms d)
    {P : (X × Y → ℂ) → Prop}
    (prod : ∀ f ∈ X.forms d, ∀ g ∈ Y.forms d, P (fun z => f z.1 * g z.2))
    (add : ∀ f g, P f → P g → P (f + g)) :
    P p := by
  rw [X.forms_prod Y] at hp
  refine Submodule.mul_induction_on hp ?_ add
  rintro _ ⟨_,hf,rfl⟩ _ ⟨_,hg,rfl⟩
  exact prod _ hf _ hg

theorem restrict_left_mem (hp : p ∈ (X.prod Y).forms d) (y : Y) :
    (fun x => p (x,y)) ∈ X.forms d := by
  refine X.prod_induction Y hp (P := fun p => (fun x => p (x,y)) ∈ X.forms d)
    (fun f hf g _ => ?_) (fun _ _ => Submodule.add_mem _)
  change (fun x => f x * g y) ∈ _
  simp_rw [mul_comm _ (g y)]
  exact Submodule.smul_mem _ _ hf

theorem restrict_right_mem (hp : p ∈ (X.prod Y).forms d) (x : X) :
    (fun y => p (x,y)) ∈ Y.forms d :=
  X.prod_induction Y hp (P := fun p => (fun y => p (x,y)) ∈ Y.forms d)
    (fun f _ _ hg => Submodule.smul_mem _ (f x) hg)
    (fun _ _ => Submodule.add_mem _)

end SAV.PV
