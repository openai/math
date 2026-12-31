module

public import OAI.NumberTheory.Langlands.DG.DMap.DMap
public import OAI.NumberTheory.Langlands.Price.Integral
public import OAI.NumberTheory.Langlands.Heart
public import OAI.NumberTheory.Langlands.CompleteDef
public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs
public import OAI.NumberTheory.Langlands.AcToCategory
import OAI.NumberTheory.Langlands.DG.DGCat.PiStable

/-! # Coefficient bundles and a small universal-coefficients principle -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory DG
open scoped Ac

/-- Enhanced coefficients and price. -/
structure Metal where
  C : DGCat.{0}
  [stable : Stable C]
  price : Price C.triCat

attribute [instance] Metal.stable

namespace Metal

variable (M : Metal)

/-- Zero-degree part, conventional cohomological center. -/
abbrev heart := M.price.heart (-1/2)

structure Good : Prop where
  integral : M.price.IsIntegral
  complete : M.price.Complete

end Metal

/-- A realization of an abelian coefficient category in enhanced coefficients. -/
structure Mint (H : Heart) where
  metal : Metal
  lift : AF H.C metal.heart

namespace Mint

variable {H : Heart} (A : Mint H)

structure Good (r : ℝ) : Prop where
  metal : A.metal.Good
  exact : A.lift.Exact
  pos : 0 < r
  mass (X) : A.metal.price.mass (A.lift X).1 = r * len H.C X

def up : H.C ⥤ A.metal.C.Obj where
  obj X := (A.lift X).1
  map f := (A.lift.map f).unheart
  map_id X := congrArg Mor.unheart (A.lift.map_aid X)
  map_comp f g := congrArg Mor.unheart (A.lift.map_seq f g)

instance : A.up.Additive where
  map_add := fun {_ _} f g => congrArg Mor.unheart (A.lift.map_add f g)

end Mint

namespace Mint

variable {H : Heart} (A : Mint H)

/-- A weak universality convenient for comparing via shared probes, avoiding
choices of iterated ultrapowers in the statements. A possible witness:
a bounded ultrapower (e.g. on ℕ) of derived-category coefficients for H,
using Db realization pointwise toward any other Mint after extension of
that other metal to a bounded ultrapower. -/
structure Master : Prop extends A.Good 1 where
  common {B : Mint H} {r} : B.Good r →
    ∃ (N : Metal) (_ : N.Good) (f : A.metal.C ⟶ N.C) (g : B.metal.C ⟶ N.C),
      f.Shows A.metal.price N.price r ∧
      g.Shows B.metal.price N.price 1 ∧
      Nonempty (A.up ⋙ f.h ≅ B.up ⋙ g.h)

end Mint

class MintLaw : Prop where
  rich (H : Heart) : ∃ A : Mint H, A.Master

open CategoryTheory.Limits in
instance : Nonempty Metal := by
  let d : Empty → DGCat.{0} := Empty.elim
  let : ∀ i, Stable (d i) := fun i => i.elim
  let c := DGCat.pi d
  have z (x : c.Obj) : IsZero x :=
    (IsZero.iff_id_eq_zero _).2 (DGCat.pi_hom_ext (fun i => i.elim))
  exact ⟨{ C := c
           price :=
            { High := fun _ _ => True
              Low := fun _ _ => True
              high_iso := by intros; trivial
              low_iso := by intros; trivial
              high_susp := by intros; rfl
              low_susp := by intros; rfl
              high_mono := by intros; trivial
              low_mono := by intros; trivial
              orth := fun _ _ _ => DGCat.pi_hom_ext (fun i => i.elim)
              exists_cut := fun _ x => by
                obtain ⟨y,g,h⟩ := c.triCat.cone (𝟙 x)
                exact ⟨x,y,trivial,trivial,_,g,h⟩
              bounded := fun _ => ⟨0,0,trivial,trivial⟩
              Z := fun _ => 0
              add := fun _ => (zero_add _).symm
              sector := fun _ _ _ _ n => (n (z _)).elim } }⟩

instance (H : Heart) : Nonempty (Mint H) :=
  ⟨⟨Classical.ofNonempty,
    { obj := fun _ => 0
      map := fun _ => 0
      map_aid := fun _ => (Mor.aid_zero _).symm
      map_seq := by intros; simp
      map_add := fun _ _ => (zero_add _).symm }⟩⟩

/-- One choice throughout. Does not depend on any seam witnesses. -/
def Heart.mint (H : Heart) : Mint H :=
  Classical.epsilon (fun a => a.Master)

theorem Heart.master [MintLaw] (H : Heart) : H.mint.Master :=
  Classical.epsilon_spec (MintLaw.rich _)

end OAI.NumberTheory.Langlands.LatticeModifications
