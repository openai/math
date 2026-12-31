module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Twine
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Acoustic
import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Blow

/-! # Binding across a span -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG _root_.CategoryTheory

set_option backward.isDefEq.lazyProjDelta false

variable {A : Ac.{0}} [Tensor A]
    {ι : Type} {L : Lab ι} {S S' : Scene L} {m : Seal.Mode}
    (e : Performance (S.sec m).C A)
    (e' : Performance (S'.sec m).C A)

local notation "X" => Graph.Rep.seat (S.gen m)

public lemma bind [SealLaw]
    (h : S.Acoustic m) (h' : S'.Acoustic m)
    (u : ∀ a, S.Inner m (e.actor a)) (u' : ∀ a, S'.Inner m (e'.actor a))
    (near : ∀ x a, ∃ y, Nonempty (IsoA (X y) (e.action (X x) a)))
    {f : (S.sec m).C ⟶ (S'.sec m).C} (s : S.Runs m (S'.sec m).P.price 1 f)
    {r : e.action.Move e'.action (acFunctor f.h)}
    (c : ∀ x, ∀ a b, Tale.Cross r (X x) a b) :
    ∃ θ, Interlocked e e' f.rep θ ∧ ∀ x a, θ.move (X x) a = r.app (X x) a := by
  have p := promote h u
  have t := promote h' u'
  have g := permit (s := p.some.play) (t := t.some.play) h
    (by rw [p.some.actor]; exact u) (by rw [t.some.actor]; exact u')
    (h'.ready.clear m) (Lab.Access.shows s)
  let b := Dross.card (S.gen m) (fromMove r) near (fun x => of_assoc e.coherent e'.coherent r _ (c x))
  obtain ⟨_,l,j⟩ := Can.lift _ _ _ _ p.some.action t.some.action g b
  exact ⟨_,⟨p,t,l⟩,j⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
