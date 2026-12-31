module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program
public import OAI.CategoryTheory.Langlands.PiExact
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Programs on sequences
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open CategoryTheory.Langlands

open scoped Ac

variable {I : Type} {S : I → Ac.{0}} [∀ i, Abel (S i)]
variable {X Y : Ac.pi S}

def packSb (u : ∀ i, Sb (X i)) : Sb X :=
  have f : Mor (Ac.piObj fun i => (u i).obj) X := Ac.piMor (fun i => (u i).incl)
  f.range

def Coords (U : Sb X) (u : ∀ i, Sb (X i)) : Prop :=
  ∀ i, (Ac.eval S i).sub U = u i

lemma pack_coords (u : ∀ i, Sb (X i)) : Coords (packSb u) u := by
  intro i
  rw [packSb,(Ac.eval_exact S i).sub_range]
  exact (u i).range_incl

lemma coords_self (U : Sb X) : Coords U (fun i => (Ac.eval S i).sub U) :=
  fun _ => rfl

namespace Coords

variable {U V : Sb X} {u v : ∀ i, Sb (X i)}

lemma sup (hu : Coords U u) (hv : Coords V v) :
    Coords (U ⊔ V) (fun i => u i ⊔ v i) :=
  fun i => by rw [(Ac.eval_exact S i).sub_sup,hu i,hv i]

lemma pull (hu : Coords U u) (f : Mor Y X) :
    Coords (f.pull U) (fun i => (f.coord i).pull (u i)) :=
  fun i => by rw [(Ac.eval_exact S i).sub_pull, hu i]; rfl

lemma push (hu : Coords U u) (f : Mor X Y) :
    Coords (f.push U) (fun i => (f.coord i).push (u i)) :=
  fun i => by rw [(Ac.eval_exact S i).sub_push, hu i]; rfl

lemma range (f : Mor Y X) : Coords f.range (fun i => (f.coord i).range) :=
  fun i => (Ac.eval_exact S i).sub_range f

variable [∀ i, Tensor (S i)] [∀ i, TensorExact (S i)]

lemma left (hu : Coords U u) (Y : Ac.pi S) :
    Coords ((tLeft Y).sub U) (fun i => (tLeft (Y i)).sub (u i)) := by
  obtain ⟨W,f,rfl⟩ := U.exists_range
  intro i
  dsimp only
  rw [(tLeft_exact _).sub_range,(Ac.eval_exact S i).sub_range,
    ← hu i,(Ac.eval_exact S i).sub_range,(tLeft_exact _).sub_range]
  rfl

lemma right (hu : Coords U u) (Y : Ac.pi S) :
    Coords ((tRight Y).sub U) (fun i => (tRight (Y i)).sub (u i)) := by
  obtain ⟨W,f,rfl⟩ := U.exists_range
  intro i
  dsimp only
  rw [(tRight_exact _).sub_range,(Ac.eval_exact S i).sub_range,
    ← hu i,(Ac.eval_exact S i).sub_range,(tRight_exact _).sub_range]
  rfl

end Coords

variable [∀ i, Tensor (S i)]

/-- Pack a sequence of programs. -/
def batch (p : ∀ i, Program (X i)) : Program X where
  bat := Ac.piObj (fun i => (p i).bat)
  cut := packSb (fun i => (p i).cut)


lemma batch_coords (p : ∀ i, Program (X i)) :
    Coords (batch p).cut (fun i => (p i).cut) :=
  pack_coords _

namespace Coords

variable [∀ i, TensorExact (S i)] {b : Ac.pi S}

section
variable {U : Sb (X ⊗ₒ b)} {u : ∀ i, Sb (X i ⊗ₒ b i)}

lemma amp (hu : Coords U u) (B : Ac.pi S) :
    Coords (Pair.amp B U) (fun i => Pair.amp (B i) (u i)) :=
  (hu.left B).push (cross _ _ _).hom

lemma after (hu : Coords U u) (p : ∀ i, Program (X i)) :
    Coords ((batch p).after U) (fun i => (p i).after (u i)) :=
  ((hu.left _).pull (tAssoc _ _ _).hom).sup ((batch_coords p).right b)

end

variable {U : Sb (X ⊗ₒ Y ⊗ₒ b)} {u : ∀ i, Sb (X i ⊗ₒ Y i ⊗ₒ b i)}

lemma extendSecond (hu : Coords U u) (p : ∀ i, Program (Y i)) :
    Coords ((batch p).extendSecond U) (fun i => (p i).extendSecond (u i)) :=
  (hu.amp _).pull (X ◁ₐ (tAssoc _ _ _).hom)

lemma second (hu : Coords U u) (p : ∀ i, Program (Y i)) :
    Coords ((batch p).second U) (fun i => (p i).second (u i)) :=
  (hu.extendSecond p).sup (((batch_coords p).right b).left X)

end Coords
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
