module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Line
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.SFT
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CartesianIso

/-!
# Forgetting and base change as monoidal functors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.SmFT

open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal

variable {k K : Type} [Field k] [Field K]

instance : (forget k).Monoidal :=
  cartesianMonoidalMk _ (Iso.refl _) (fun _ _ => Iso.refl _)
    (fun _ _ => Category.id_comp _) (fun _ _ => Category.id_comp _)

instance : (forget k).Braided := cartesianBraided _

lemma forget_ε : ε (forget k) = 𝟙 _ := rfl
lemma forget_η : η (forget k) = 𝟙 _ := rfl
lemma forget_μ (X Y) : μ (forget k) X Y = 𝟙 _ := rfl
lemma forget_δ (X Y) : δ (forget k) X Y = 𝟙 _ := rfl

variable (u : Sp K ⟶ Sp k)

instance : (baseChangeFunctor u).Monoidal :=
  cartesianMonoidalMk _ (baseChangeBaseIso u) (fun X Y => baseChangeProdIso X Y u)
    (fun X Y => baseChangeProdIso_hom_fst X Y u)
    (fun X Y => baseChangeProdIso_hom_snd X Y u)

instance : (baseChangeFunctor u).Braided := cartesianBraided _

lemma baseChange_ε : ε (baseChangeFunctor u) = (baseChangeBaseIso u).inv := rfl
lemma baseChange_η : η (baseChangeFunctor u) = (baseChangeBaseIso u).hom := rfl

lemma baseChange_μ (X Y) :
    μ (baseChangeFunctor u) X Y = (baseChangeProdIso X Y u).inv := rfl

lemma baseChange_δ (X Y) :
    δ (baseChangeFunctor u) X Y = (baseChangeProdIso X Y u).hom := rfl

end OAI.NumberTheory.Transcendence.SmFT
