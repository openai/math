module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Ermine
public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Tag

/-!
# Bare center charges: uniform tag set

Notice this is granularity fixed by mosaic shapes, decoupled from tags and
local geometry of the model. Useful around a chamber as donors vary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

variable {n : ℕ} {E I : Type} {w : List (Step n E)}

private lemma fin [Finite E] : Finite (Mosaic w) := by
  have : Finite (Polygon w) := by
    apply Finite.of_injective (fun x => (x.factor,x.lo,x.hi,x.forward))
    rintro x y h
    simp only [Prod.mk.injEq] at h
    exact Polygon.ext h.1 h.2.1 h.2.2.1 h.2.2.2
  let := Fintype.ofFinite (Polygon w)
  apply Finite.of_injective (Mosaic.blocks (w := w))
  rintro ⟨⟩ ⟨⟩ rfl
  rfl

variable (P : I → Profile n E)

open MvPolynomial

def bare (i : I) (a : Mosaic (P i).word) :
    Regalia ((j : I) × (P j).Panel) :=
  ⟨a.normal (fun j => if ((P i).word.get j).down then
    -X (some ⟨i,.inl j⟩) else X (some ⟨i,.inl j⟩)) (X none)⟩

/-- The possible tags over fixed profiles. -/
def tags : Set RateTag :=
  Set.range fun z : ((i : I) × Mosaic (P i).word) =>
    Subunion.tag (bare P z.1 z.2) z.2.dim

lemma finite_tags [Finite I] [Finite E] : (tags P).Finite :=
  haveI : ∀ i, Finite (Mosaic (P i).word) := fun _ => fin
  Set.finite_range _

lemma mem_tags {R : Wall.Roster} {S : Wall.Shape R} (c : S.Center) :
    Subunion.tag c.ermine c.a.dim ∈ tags S.profile :=
  ⟨⟨c.i,c.a⟩,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
