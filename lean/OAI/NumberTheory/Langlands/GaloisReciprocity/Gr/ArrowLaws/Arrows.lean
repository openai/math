module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Source

/-!
# Arrow action in graded transmission
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open ArithmeticIntersections Mixed
open scoped Ac

open Filter

variable {I : Type} {A : I → Base} {V : ∀ i, View (A i)} {B : Base}
  (U : UFrame I) (S : Source V) (Y : Target V B)

/-- Action on all filtered arrows (eventual conditions) and on slides. -/
structure ArrowLaws : Prop where
  lift_congr {w u f g} : S.Admits U w u f → (∀ᶠ i in U.f, f i = g i) →
    Y.lift w u f = Y.lift w u g
  lift_id {w} : 0 ≤ w → Y.lift w w (fun _ => aid _) = aid _
  lift_comp {w u v f g} : S.Admits U w u f → S.Admits U u v g →
    Y.lift w v (fun i => f i ≫ₐ g i) = Y.lift w u f ≫ₐ Y.lift u v g
  lift_rad (p) {u w} : 0 ≤ u → u ≤ w →
    Y.lift w u (fun i => (V i).rad p u w) = Y.t.radT p u w

  push_congr {w u f g} : S.Admits U w u f → (∀ᶠ i in U.f, f i = g i) →
    Y.push w u f = Y.push w u g
  push_id {w} : 0 ≤ w → Y.push w w (fun _ => aid _) = id
  push_comp {w u v f g} : S.Admits U w u f → S.Admits U u v g →
    Y.push w v (fun i => f i ≫ₐ g i) = Y.push u v g ∘ Y.push w u f

  push_sup {w u f} : S.Admits U w u f → ∀ x y,
    Y.push w u f (x ⊔ y) = Y.push w u f x ⊔ Y.push w u f y
  push_gap {w u f} : S.Admits U w u f → ∀ x y,
    gap (Y.push w u f x) (Y.push w u f y) ≤ gap x y
  push_visible {w u f x} : S.Admits U w u f → (Y.span w).Visible x →
    (Y.span u).Visible (Y.push w u f x)
  send_push {w u f x} : S.Admits U w u f → (Y.span w).Visible x →
    (Y.span u).send (Y.push w u f x) = (Y.liftG w u f).push ((Y.span w).send x)
  push_gut {w u f} : S.Admits U w u f → ∀ x,
    Y.push w u f (Y.gut w x) ≤ Y.gut u (fun i =>
      (((V i).T w).map ((V i).T u) (f i)).push (x i))

  lift_wet {w u f} : S.Admits U w u f → ∀ p a b x,
    ((B.P.reduce p a b).map (Y.lift w u f)).push (Y.wet w p a b x) ≤
      Y.wet u p a b (fun i => (((A i).P.reduce p a b).map (f i)).push (x i))
  slide_wet {w} : 0 ≤ w → ∀ p {a b a' b'}, a ≤ a' → b ≤ b' → ∀ x,
    ((B.prime p).slide a b a' b' _).push (Y.wet w p a b x) ≤
      Y.wet w p a' b' (fun i => (((A i).prime p).slide a b a' b' _).push (x i))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
