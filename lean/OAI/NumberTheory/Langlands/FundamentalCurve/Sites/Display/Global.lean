module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.BasicCover

/-! Rings of global functions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display

open CategoryTheory

variable {k : Type} [CommRing k]

/-- The ring of global functions on the site is `k`. -/
def Global (D : Display k) : Prop :=
  ∀ a : (X : D.Test) → X.base.unop,
    (∀ {X Y} (f : X ⟶ Y), coeff (baseMap f) (a Y) = a X) →
      ∃! t : k, ∀ X, a X = algebraMap k _ t

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display

open CategoryTheory

lemma global_of_chart {k : Type} [Field k] {D : Display k} (X : D.Test)
    (covers : ∀ Y, Nonempty (Y ⟶ X)) (h : Nontrivial X.base.unop)
    (const : ∀ a : X.base.unop, (∀ f : X ⟶ X, coeff (baseMap f) a = a) →
      ∃ t : k, a = algebraMap k _ t) :
    D.Global := by
  intro a ha
  obtain ⟨t,ht⟩ := const (a X) (fun f => ha f)
  refine ⟨t, ?_, fun _ ht' => (algebraMap k X.base.unop).injective ((ht' X).symm.trans ht)⟩
  intro Y
  obtain ⟨f⟩ := covers Y
  rw [← ha f, ht, AlgHom.commutes]

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display
