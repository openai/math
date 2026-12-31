module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Global
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Chart

/-! # Module sections over charts -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Γₘ

open CategoryTheory Opposite

universe u
variable {R : Type*} [Ring R]
variable {C : Type*} [Category* C] {P : Cᵒᵖ ⥤ ModuleCat.{u} R}

/-- Module sections as ordinary sections. -/
def asSections : Γₘ P ≃ (P ⋙ forget _).sections where
  toFun x := mkGsec x.app (fun _ _ f => x.natural f)
  invFun y := mk (gsec y) (fun f => rsec_gsec y f)
  left_inv _ := rfl
  right_inv _ := rfl

theorem gsec_asSections (x : Γₘ P) (X) : gsec (asSections x) X = x.app X := rfl

theorem app_asSections_symm (x : (P ⋙ forget _).sections) (X) :
    (asSections.symm x).app X = gsec x X := rfl

theorem map_bijective {Q} (η : P ⟶ Q) (h : ∀ X, Function.Bijective (η.app (op X))) :
    Function.Bijective (map η) := by
  constructor
  · intro x y he
    refine ext (fun X => (h X).1 ?_)
    exact congrArg (fun z => app z X) he
  · intro y
    choose x hx using fun X => (h X).2 (app y X)
    refine ⟨mk x ?_, ext hx⟩
    intro X Y f
    apply (h X).1
    simpa only [ConcreteCategory.comp_apply, hx, y.natural] using
      ConcreteCategory.congr_hom (η.naturality f.op) (x Y)

variable {X : C}

theorem chart_injective (h : ∀ Y, Nonempty (Y ⟶ X)) :
    Function.Injective (fun s : Γₘ P => s.app X) :=
  (gsec_injective h).comp (asSections (P := P)).injective

theorem descends_iff {x : P.obj (op X)} :
    Descends (P ⋙ forget _) x ↔ ∃ s : Γₘ P, s.app X = x :=
  ⟨fun ⟨s,h⟩ => ⟨asSections.symm s,h⟩, fun ⟨s,h⟩ => ⟨asSections s,h⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Γₘ
