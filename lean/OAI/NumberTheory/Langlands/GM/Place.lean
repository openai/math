module

public import OAI.NumberTheory.Langlands.GM.Portrait

/-!
# Specialization at a place
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open Module LAG

section

variable {k n Γ : Type} [Field k] [Fintype n] [DecidableEq n] [Group Γ]

/-- In fact every label itself extends to a module. -/
theorem labels (U : FRep k Γ) (b : Basis n k U) (Y : FRep k Γ) :
    U.TensorGenerated Y ↔
      ∃ X : FRep k (image U b), X.Algebraic ∧ X.comp (gal U b) = Y := by
  rw [label_iff U b]
  refine ⟨?_,?_⟩
  · rintro ⟨X,hx,⟨t⟩⟩
    let e : Y ≃ₗ[k] X := t.toLinearEquiv
    let V := FRep.of (((e.symm.conjAlgEquiv k).toAlgHom.toMonoidHom).comp X.ρ)
    refine ⟨V,fun x a => hx (e x) (a.comp e.symm.toLinearMap),?_⟩
    refine congrArg FRep.of (MonoidHom.ext (fun g => LinearMap.ext fun x => e.injective ?_))
    exact (e.apply_symm_apply _).trans (LinearMap.congr_fun (t.isIntertwining' g) x).symm
  · rintro ⟨X,hx,rfl⟩
    exact ⟨X,hx,.refl _⟩

end

variable [PeriodRings] [LocalWDData]
  {p : ℕ} [Fact p.Prime] {B : Subfield (QpBar p)}
  {n : Type} [Fintype n] [DecidableEq n]
  {F : Type} [Field F] [NumberField F]

variable (U : FRep (QpBar p) (AbsGal F)) (b : Basis n (QpBar p) U) (w : FinPlace F)

/-- Portrait at a place. -/
abbrev Place (v : Convention w.Comp p) (B : Subfield (QpBar p)) :=
  Portrait v B ((gal U b).comp w.loc.galMap.toMonoidHom)

namespace Place

open LieTheory.Langlands

variable {U b w} {v : Convention w.Comp p} (P : Place U b w v B)
  {X Y : FRep (QpBar p) (image U b)} (hx : X.Algebraic) (hy : Y.Algebraic)

/-- Natural for all global intertwiners. -/
theorem natural_global
    (f : (X.comp (gal U b)).Hom (Y.comp (gal U b))) (x : (X.comp (gal U b)).wd w) :
    P.iso hy ((X.comp (gal U b)).wdMap w f x) = f (P.iso hx x) := by
  obtain ⟨f,rfl⟩ := (bijective_restrict (dense_gal U b) hx hy).2 f
  exact P.natural hx hy f x

private theorem appears (V : FRep (QpBar p) (AbsGal F))
    (d : Basis n (QpBar p) V) (h : U.TensorGenerated V)
    (e : ∀ g, V.toMatrix d g = (gal U b g).val.val) :
    ∃ d' : Basis n (QpBar p) (V.wd w),
      (∀ s, (V.wd w).r.toMatrix d' s = (P.r s).val.val) ∧
      mon (V.wd w) d' = P.N := by
  obtain ⟨Z,hz,rfl⟩ := (labels U b V).mp h
  have hZ : ⇑(Z.toMatrix d) = fun g => g.val.val :=
    (dense_gal U b).ext ((Z.algebraic_iff_toMatrix d).mp hz)
      regular_subtype_val.units_val (by rintro _ ⟨g,rfl⟩; exact e g)
  refine ⟨P.basis hz d,
    fun s => (P.eval_w hz d s).trans (congrFun hZ _), ?_⟩
  have t := (P.eval_exp hz d 1).trans ((congrFun hZ _).trans (P.exp_curve 1).symm)
  rw [one_smul,one_smul] at t
  exact IsNilpotent.exp_inj (mon_nil ..) P.nilpotent t

/-- This is the local pair of U itself. -/
theorem actual : ∃ d : Basis n (QpBar p) (U.wd w),
    (∀ s, (U.wd w).r.toMatrix d s = (P.r s).val.val) ∧
    mon (U.wd w) d = P.N :=
  appears P U b .self (fun _ => rfl)

end Place

variable {U b}

/-- Proposition Group Models at a finite extension and place, for
any of the allowed comparison conventions at this place. -/
theorem Certificate.place (h : Certificate U b B)
    {E : Type} [Field E] [NumberField E] (f : ClosureHom F E) (w : FinPlace E)
    (v : Convention w.Comp p) :
    Models B (image (U.galRes f) b) ∧ Nonempty (Place (U.galRes f) b w v B) := by
  obtain ⟨_,_,m,a⟩ := h.extension f w
  exact ⟨m,a.portrait v⟩

end OAI.NumberTheory.Langlands.GM
