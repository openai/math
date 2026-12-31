module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Push
import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Dim
import OAI.NumberTheory.Langlands.DG.Pointwise

/-!
# Full period kill

If the marked packet arrow becomes zero after a multiplier
into the identity, invertible in the tester, then it enhances
to a zero transformation on all representations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open _root_.CategoryTheory Limits DG Test

private theorem cancel {A : Type*} [Category* A] [HasZeroMorphisms A]
    {x y z : A} {f : x ⟶ y} {g : y ⟶ z} (_ : IsIso f) (h : f ≫ g = 0) : g = 0 :=
  zero_of_epi_comp _ h

private theorem annul {K : Shape} {D : DGCat} {A B : Diag K D}
    (e : A ⟶ A) {f : A ⟶ B} (h : e ≫ f = f)
    (z : ∀ i, atV e i = 0) :
    f = 0 := by
  have : IsIso (𝟙 _ - e) := isIso_of_atV _ fun i => by
    rw [atV_sub, z, sub_zero, atV_id]
    infer_instance
  apply cancel this
  rw [Preadditive.sub_comp, Category.id_comp, h, sub_self]

set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {S : Test ι} {C : DGCat.{0}}

private theorem reply_zero {r : Reply S C}
    (g : Reply.Good S C r) (F H : Enh S.T S.T) :
    r.map (0 : F ⟶ H) = 0 :=
  annul (r.map 0)
    (by rw [← g.comp, zero_comp])
    (fun i => by rw [g.onV, post_nil])

variable [PushLaw]

private theorem mark_zero (m : S.Push) (z : m.core.s = 0) :
    (m.mark C).s = 0 := by
  simp only [Push.mark]
  rw [z, reply_zero (PushLaw.reply ..), comp_zero]
  rfl

theorem nullified (m : S.Push) (η : m.move.f ⟶ 𝟭 S.Packet)
    (units : ∀ t, IsIso (S.gen.map (η.app t)))
    (nil : ∀ t, m.s.app t ≫ η.app t = 0) :
    m.core.s = 0 ∧ ∀ C, (m.mark C).s = 0 := by
  have k := (PushLaw.undo m η units S.T S.T.eta).2 nil
  have z := ((trim_core m S.T.eta).trans (Trim.aligned (postMap_eta _))).nil.mp k
  exact ⟨z, fun C => mark_zero m z⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
