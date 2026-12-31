module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag.Local

/-! Local compatibility across studios. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

open Deco
variable {e : Retag k l} {R S : CommAlgCat.{0} k}

abbrev arrow' {d : Deco R} {d' : Deco S} {f} (h : d.Hom d' f) : d'.test ⟶ d.test := arrow h

abbrev booth (d : Deco (e.al R)) : e.studio.Test := ⟨.op R,d⟩

variable {d : Deco (e.al R)} {d' : Deco (e.al S)} {f : R ⟶ S}

abbrev step (h : (e.deco d).Hom (e.deco d') f) : booth d' ⟶ booth d :=
  arrow' (e.deco_hom.mp h)

variable {P : ∀ ⦃Y⦄, (Y ⟶ (e.deco d).test) → Prop}
         {Q : ∀ ⦃Z⦄, (Z ⟶ d.test) → Prop}

lemma move
    (h : ∀ ⦃S d' f⦄ (u : (e.deco d).Hom (e.deco d') (f : R ⟶ S)),
      P (arrow' u) → Q (arrow' (e.deco_hom.mp u))) :
    Locally (e.deco d).test P → Locally d.test Q := by
  intro h₁
  have h₂ := (e.read_reindex.locally (booth d) P).mpr h₁
  exact ((e.visit_reindex _).locally (booth d) Q).mp
    (h₂.mono fun _ f => h (arrow_hom (e.read.map f)))

lemma through
    (h : ∀ ⦃S d' f⦄ (u : (e.deco d).Hom (e.deco d') (f : R ⟶ S)),
      P (arrow' u) ↔ Q (arrow' (e.deco_hom.mp u))) :
    Locally (e.deco d).test P ↔ Locally d.test Q := by
  refine ⟨move fun _ _ _ u => (h u).mp,fun h₁ => ?_⟩
  have h₂ := ((e.visit_reindex _).locally (booth d) Q).mpr h₁
  exact (e.read_reindex.locally (booth d) P).mp
    (h₂.mono fun _ f => (h (arrow_hom (e.read.map f))).mpr)


end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
