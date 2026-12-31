module

public import OAI.NumberTheory.Langlands.Ctx.ShapeSplit
public import OAI.NumberTheory.Langlands.SG

/-!
# Coherence isomorphisms for tensor positions

API definitions only; coherence theorem in `OAI.NumberTheory.Langlands.Ctx.Coherence`.

* In additive tensor categories: `Ctx.Iso.coh`
* In symmetric monoidal groupoids: `Ctx.Iso.gcoh`

We define them as arrows obtained from associators, unitors and symmetries, with
the correct underlying bijection of positions. Existence by generation as in
`Ctx.Iso.induction`. The choice doesn't matter by the coherence theorem.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped SG Ac

variable {α : Type*} {G : SG} {C : Ac} [Tensor C]

abbrev Shape.geval (s : Shape) (x : s.pos → G) : G := s.fold G.one SG.prod x
abbrev Ctx.geval (X : Ctx α) (F : α → G) : G := X.shape.geval (fun i => F (X.lab i))

namespace Ctx

abbrev gobj (X : Ctx G) : G := X.geval id

/-- Structural arrows with given position isomorphism. -/
inductive Structural : {X Y : Ctx G} → Iso X Y → GA X.gobj Y.gobj → Prop
  | refl (X : Ctx G) : Structural (.refl X) (.id _)
  | trans {X Y Z : Ctx G} {e : Iso X Y} {f : Iso Y Z} {a b : _} :
    Structural e a → Structural f b → Structural (e.trans f) (a ≫₉ b)
  | symm {X Y : Ctx G} {e : Iso X Y} {a : _} : Structural e a → Structural e.symm a.inv
  | pair {W X Y Z : Ctx G} {e : Iso W Y} {f : Iso X Z} {a b : _} :
    Structural e a → Structural f b → Structural (e.pair f) (a ⊗₉ b)
  | assoc (X Y Z : Ctx G) : Structural (.assoc X Y Z) (.assoc X.gobj Y.gobj Z.gobj)
  | braid (X Y : Ctx G) : Structural (.braid X Y) (.braid X.gobj Y.gobj)
  | lunit (X : Ctx G) : Structural (.lunit X) (.lUnit X.gobj)
  | runit (X : Ctx G) : Structural (.runit X) (.rUnit X.gobj)

theorem Structural.exists_arrow {X Y : Ctx G} (e : Iso X Y) :
    ∃ a, Structural e a := by
  induction e using Iso.induction with
  | refl X => exact ⟨_, .refl X⟩
  | trans _ _ u v => exact u.elim fun _ s => v.elim fun _ t => ⟨_, s.trans t⟩
  | symm _ u => exact u.elim fun _ s => ⟨_, s.symm⟩
  | pair _ _ u v => exact u.elim fun _ s => v.elim fun _ t => ⟨_, s.pair t⟩
  | assoc => exact ⟨_, .assoc ..⟩
  | braid => exact ⟨_, .braid ..⟩
  | lunit => exact ⟨_, .lunit _⟩
  | runit => exact ⟨_, .runit _⟩

namespace Iso

variable {X Y : Ctx α}

/-- Coherence isomorphism in a symmetric monoidal groupoid. -/
def gcoh (e : Iso X Y) (F : α → G) : GA (X.geval F) (Y.geval F) :=
  (Structural.exists_arrow (e.relabel F)).choose

theorem structural_gcoh (e : Iso X Y) (F : α → G) :
    Structural (e.relabel F) (e.gcoh F) :=
  (Structural.exists_arrow (e.relabel F)).choose_spec

/-- Coherence isomorphism in a tensor category. -/
@[expose] def coh (e : Iso X Y) (F : α → C) : IsoA (X.eval F) (Y.eval F) :=
  e.gcoh (G := C.core) F

end Iso

end Ctx

end OAI.NumberTheory.Langlands
