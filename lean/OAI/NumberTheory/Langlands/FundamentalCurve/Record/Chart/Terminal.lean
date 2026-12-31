module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart.Model
import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Connector

/-!
# Terminal chart

In a diagram it can be useful to index even a terminal stack (over affines)
by a record chart, with terminal chart object. We show this gives the intended
presentation: although row moves might be nontrivial, the presentation is
terminal over affines up to equivalence.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart

open CategoryTheory Sites

variable {k : Type} [CommRing k] {κ : Cardinal.{0}} {X : Chart κ (Aff k)}
  (thin : ∀ (S : Aff k) (f g : S ⟶ X.obj), f = g)

include thin

private theorem loop (S : Aff k) (a : S ⟶ X.obj) (m) :
    vgen (a := a) (b := a) m (thin ..) = 𝟙 _ := by
  let f (m : X.Move) := vgen (a := a) (b := a) m (thin ..)
  have mul (u v) : f u ≫ f v = f (u * v) := gen_comp ..
  obtain ⟨u,v,w,hu,hv⟩ := Rows.absorber m
  have id : f w = 𝟙 _ := (cancel_mono (f u)).mp (by rw [mul, hu, Category.id_comp])
  change f m = 𝟙 _
  apply (cancel_epi (f v)).mp
  rw [mul, ← hv, ← mul, id, Category.id_comp, Category.comp_id]

/-- If the chart represents a subterminal functor, the projection
of its presentation to affines is fully faithful.
In particular, if `X.obj` is terminal the projection is an equivalence
(objects over S are just points `S ⟶ X.obj`, unique). -/
public theorem baseMap_bijective (a b : X.model.Test) :
    Function.Bijective (fun f : a ⟶ b => baseMap f) := by
  let g {a b : X.model.Test} (p : a.base ⟶ b.base) : a ⟶ b := gen p (.refl _) (thin ..)
  have inv : ∀ a b (f : a ⟶ b), g (baseMap f) = f := by
    refine hom_induction _ ?_ ?_ ?_
    · intro a b p m h
      rw [base_gen]
      have e : (gen (𝟙 _) m (thin ..) : a ⟶ a) = 𝟙 _ := loop thin _ (pt a) m
      unfold g
      rw [← Category.id_comp (gen p _ _), ← e, gen_comp]
      rfl
    · intro S a b m h
      obtain rfl := thin _ a b
      have hi : inv (vgen m h) = 𝟙 _ := by
        apply (cancel_epi (vgen m h)).mp
        rw [IsIso.hom_inv_id, Category.comp_id]; exact (loop thin S a m).symm
      rw [hi, baseMap_id]
      exact gen_id ..
    · intro a b c f h hf hh
      rw [baseMap_comp]
      exact (gen_comp ..).symm.trans (congrArg₂ _ hf hh)
  exact ⟨Function.LeftInverse.injective (inv a b), fun p => ⟨g p, base_gen ..⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart
