module

public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootUP
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.BUP.Tempo
import OAI.NumberTheory.Langlands.BUP.Eventually

/-!
# Uniform arrows and a reindex
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog

open DG CategoryTheory Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {ι κ : Type} {L : Lab ι} {M : Lab κ}

structure CheapVia (r : V.Reindex U) (A : I → Venue L) (B : J → Venue M)
    (f : ∀ j, (A (r j)).C ⟶ (B j).C) : Prop where
  src : ∃ d, (family U A).Stock d
  tgt : ∃ d, (family V B).Stock d
  bound : ∃ c, ∀ᶠ j in V.f, (f j).Toll ((A (r j)).P.price L.base) ((B j).P.price M.base) c

namespace CheapVia

variable {r : V.Reindex U} {A : I → Venue L} {B : J → Venue M}
  {f f' : ∀ j, (A (r j)).C ⟶ (B j).C}

lemma reindex {d} (h : (family U A).Stock d) (r : V.Reindex U) :
    CheapVia r A (A ∘ r) (fun _ => 𝟙 _) :=
  ⟨⟨_,h⟩, ⟨_,h.reindex r⟩, 0, .of_forall fun _ => .refl _⟩

lemma congr (h : CheapVia r A B f) (e : ∀ᶠ j in V.f, f j = f' j) :
    CheapVia r A B f' := by
  obtain ⟨a,p⟩ := h.bound
  refine ⟨h.src,h.tgt,a,?_⟩
  filter_upwards [e,p] with j t w
  rwa [← t]

variable [Price.InitialAPI] [BookLaw]

lemma via (h : CheapVia r A B f) :
    (family U A).bup.Via (family V B).bup r f
      ((family U A).bup.send (family V B).bup r f) := by
  obtain ⟨_,a⟩ := h.src
  obtain ⟨_,b⟩ := h.tgt
  obtain ⟨_,ha⟩ := h.bound
  apply BUP.Admits.via _ a.inPrint.valid b.inPrint.valid
  exact (a.inPrint.family_matches L.base_mem).admits
    (b.inPrint.family_matches M.base_mem) r.tendsto (DSeries.moves_of_toll ha)

lemma uniq (h : CheapVia r A B f) {F}
    (v : (family U A).bup.Via (family V B).bup r f' F)
    (e : ∀ᶠ j in V.f, f j = f' j) :
    (family U A).bup.send (family V B).bup r f = F := by
  obtain ⟨_,a⟩ := h.src
  obtain ⟨_,b⟩ := h.tgt
  exact h.via.of_eventually v a.inPrint.valid b.inPrint.valid b.inPrint.thin e

lemma eq (h : CheapVia r A B f) (e : ∀ᶠ j in V.f, f j = f' j) :
    (family U A).bup.send (family V B).bup r f =
      (family U A).bup.send (family V B).bup r f' :=
  h.uniq (h.congr e).via e

end CheapVia
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog
