module

public import OAI.NumberTheory.Langlands.SmRep.Subquotient
public import OAI.NumberTheory.Langlands.SmRep.Refine

/-!
# Operations preserving extensions

`ExactOp F` abstracts the shadow of an exact (covariant or contravariant)
functor on objects: zero maps to zero, extensions to extensions (in either order).
Implies isomorphism invariance and preservation of subquotients; see also
`ExactOp.ExactOpLength` for the effect on Jordan-Hölder factors.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

structure ExactOp (F : SmRep G → SmRep H) : Prop where
  zero {π : SmRep G} : Subsingleton π → Subsingleton (F π)
  ses {π σ τ : SmRep G} {i : π.Hom σ} {p : σ.Hom τ} :
    SES i p → (F σ).IsExtension (F π) (F τ) ∨ (F σ).IsExtension (F τ) (F π)

namespace ExactOp

variable {π σ τ : SmRep G} {F F' : SmRep G → SmRep H}
  {J : Type} [Group J] [TopologicalSpace J]

lemma id (G : Type) [Group G] [TopologicalSpace G] : ExactOp (fun π : SmRep G => π) where
  zero h := h
  ses e := .inl e.extension

lemma extension (h : ExactOp F) (e : σ.IsExtension π τ) :
    (F σ).IsExtension (F π) (F τ) ∨ (F σ).IsExtension (F τ) (F π) := by
  obtain ⟨_,_,e⟩ := e
  exact h.ses e

lemma comp {L : SmRep H → SmRep J} (h : ExactOp L) (hf : ExactOp F) :
    ExactOp (fun π => L (F π)) where
  zero hπ := h.zero (hf.zero hπ)
  ses e := by
    rcases hf.ses e with he | he
    · exact h.extension he
    · exact (h.extension he).symm

lemma congr (h : ExactOp F) (eq : ∀ π, (F π).IsIso (F' π)) : ExactOp F' where
  zero {π} hπ := (eq π).subsingleton_iff.mp (h.zero hπ)
  ses e := (h.ses e).imp (fun a => a.congr (eq _) (eq _) (eq _)) (fun a => a.congr (eq _) (eq _) (eq _))

lemma iso (h : ExactOp F) (e : π.IsIso σ) : (F π).IsIso (F σ) := by
  obtain ⟨e⟩ := e
  have s := e.toHom.ses_of_injective e.injective
  have z := h.zero (s.subsingleton_iff_surjective.mpr e.surjective)
  rcases h.ses s with ⟨_,_,t⟩ | ⟨_,_,t⟩
  · exact t.isIso_left z
  · exact (t.isIso_right z).symm

lemma subquotient (h : ExactOp F) (hp : π.IsSubquotient σ) : (F π).IsSubquotient (F σ) := by
  obtain ⟨ν,i,p,hi,hp⟩ := hp
  apply IsSubquotient.trans (σ := F ν)
  · rcases h.ses (p.ses_of_surjective hp) with ⟨_,_,t⟩ | ⟨_,_,t⟩
    · exact t.isSubquotient_right
    · exact t.isSubquotient_left
  · rcases h.ses (i.ses_of_injective hi) with ⟨_,_,t⟩ | ⟨_,_,t⟩
    · exact t.isSubquotient_left
    · exact t.isSubquotient_right

end ExactOp

end OAI.NumberTheory.Langlands.SmRep
