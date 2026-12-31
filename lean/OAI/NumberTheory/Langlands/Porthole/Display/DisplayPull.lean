module

public import OAI.NumberTheory.Langlands.Porthole.Display
import OAI.NumberTheory.Langlands.BiAF.BiPre

/-!
# Pull a display to another neutral category
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Porthole

open scoped Ac

variable {N D : Ac.{0}} [Tensor N] [Abel D] [Measured D] {q : AF N D} {p : Porthole q}
variable {a : BiAF D N D}
variable {M : Ac.{0}} [Tensor M]

def Display.pull (r : p.Display a) (k : TFun M N) :
    (p.pull k).Display (a.pre (AF.id D) k.toAF) where
  exact Y := by rw [BiAF.pre_right]; exact r.exact _
  into X Y := (r.into _ _).trans (q.iso (k.mul X Y))
  nat f g := by
    change a.map (q.map (k.map f)) (k.map g) ≫ₐ
      (r.into _ _).hom ≫ₐ q.map (k.mul _ _).hom =
      ((r.into _ _).hom ≫ₐ q.map (k.mul _ _).hom) ≫ₐ q.map (k.map (f ⊗ₐ g))
    rw [← Mor.seq_assoc, r.nat, Mor.seq_assoc, ← q.map_seq,
      Mor.seq_assoc, ← q.map_seq]
    exact congrArg (fun z => _ ≫ₐ q.map z) (k.mul_nat f g)
  image Y X s := by
    change ((r.into _ _).hom ≫ₐ q.map (k.mul _ _).hom).push
      (a.map s.incl (k.map (aid Y))).range = _
    rw [k.map_aid, Mor.seq_push]
    rw [p.pull_cyl, ← r.image]
    rfl

end OAI.NumberTheory.Langlands.Porthole
