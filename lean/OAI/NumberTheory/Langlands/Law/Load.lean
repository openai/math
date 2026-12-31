module

public import OAI.NumberTheory.Langlands.Law.Binder.PP
public import OAI.NumberTheory.Langlands.Law.Swap.Defs
public import OAI.NumberTheory.Langlands.AF.BiproFrame

/-!
# Loading PP syntax through a functor

Example: a functor realizing a box-product diagram. Endomorphisms and
subobjects named using the lifted diagram and an identification (frame)
form a `Syntax`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {C A : Ac.{0}} {x y : C} {X Y : A} [Abel A]

namespace Binder

def Reads (F : AF C A) (e : IsoA (F x) X) (V : Binder x) (S : Sb X) : Prop :=
  V.cut F = e.hom.pull S

namespace Reads

variable {F : AF C A} {e : IsoA (F x) X} {d : IsoA (F y) Y}
  {V W : Binder x} {S T : Sb X}

theorem meet (h : Reads F e V S) (k : Reads F e W T) :
    Reads F e (V.meet W) (S ⊓ T) := by
  rw [Reads,meet_cut,h,k,Mor.pull_inf]

theorem join (h : Reads F e V S) (k : Reads F e W T) :
    Reads F e (V.join W) (S ⊔ T) := by
  rw [Reads,join_cut,h,k,e.hom_epic.pull_sup]

theorem pull (h : Reads F e V S) {f g} (hf : F.Carries d e f g) :
    Reads F d (V.pull f) (g.pull S) := by
  rw [Reads,pull_cut,h,← Mor.seq_pull, hf.comm,Mor.seq_pull]

theorem push (h : Reads F e V S) {f g} (hf : F.Carries e d f g) :
    Reads F d (V.push f) (g.push S) := by
  rw [Reads,push_cut,h,← d.hom_monic.pull_push ((F.map f).push _),
    ← Mor.seq_push,hf.comm,Mor.seq_push,e.hom_epic.push_pull]

theorem range {f g} (hf : F.Carries e d f g) :
    Reads F d (Binder.image f) g.range := by
  rw [Reads,image_cut,← d.hom_monic.pull_push (F.map f).range,
    ← Mor.range_seq,hf.comm,e.hom_epic.range_seq]

theorem bot : Reads F e (Binder.image (0 : Mor x x)) ⊥ := by
  simpa only [Mor.range_zero] using range (F.carries_zero e e)

theorem mass [Measured A] (h : Reads F e V S) :
    (len A).sb (V.cut F) = (len A).sb S := by
  rw [h, ← (len A).sb_push_monic e.hom_monic,e.hom_epic.push_pull]

end Reads
end Binder

namespace Swap

omit [Abel A] in
private theorem array {F : AF C A} (e : IsoA (F x) X)
    {I J : Type} [Finite I] [Finite J] (f : Mor (copies I X) (copies J X))
    (h : ∀ j i, ∃ u, F.Carries e e u (bipro.entry f j i)) :
    ∃ u, F.Carries (F.biproFrame (fun _ => e)) (F.biproFrame (fun _ => e)) u f := by
  choose a ha using h
  refine ⟨bipro.matrix a,?_⟩
  simp only [AF.carries_bipro_iff_entry,bipro.entry_matrix]
  exact ha

def loaded [QLinear A] (F : AF C A) (e : IsoA (F x) X)
    (rat : ∀ q : ℚ, ∃ u, F.Carries e e u (q • aid X)) :
    Syntax X where
  writes f := ∃ u, F.Carries e e u f
  plus := fun ⟨_,h⟩ ⟨_,k⟩ => ⟨_,h.add k⟩
  comp := fun ⟨_,h⟩ ⟨_,k⟩ => ⟨_,h.seq k⟩
  rat := rat
  reads S := ∃ V, Binder.Reads F (F.biproFrame (fun _ => e)) V S
  bot _ _ := ⟨_,.bot⟩
  inf := fun ⟨_,h⟩ ⟨_,k⟩ => ⟨_,h.meet k⟩
  sup := fun ⟨_,h⟩ ⟨_,k⟩ => ⟨_,h.join k⟩
  push f h _ := fun ⟨_,k⟩ => by obtain ⟨_,w⟩ := array e f h; exact ⟨_,k.push w⟩
  pull f h _ := fun ⟨_,k⟩ => by obtain ⟨_,w⟩ := array e f h; exact ⟨_,k.pull w⟩

end Swap
end OAI.NumberTheory.Langlands.Law

