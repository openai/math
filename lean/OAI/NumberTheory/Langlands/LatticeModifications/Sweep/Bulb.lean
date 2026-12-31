module

public import OAI.NumberTheory.Langlands.ActionA.ModData
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Passing through a spectator
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep
open scoped Ac

/-- Data for a gated test. -/
structure Bulb {A : Ac.{0}} [Tensor A] (sat : A) where
  lamp : A
  dress : A
  eta : Mor lamp (sat ⊗ₒ dress)

namespace Bulb
variable {A C D : Ac.{0}} [Tensor A] {sat : A} {x y z : C} (p : Bulb sat)

/-- Shoot through a gate on y after shortening. -/
def beam (S : ActionA C A) (i : Mor x y) (g : Mor (S y sat) z) :
    Mor (S x p.lamp) (S z p.dress) :=
  S.map i p.eta ≫ₐ (S.assoc y sat p.dress).inv ≫ₐ S.map g (aid _)

variable {S : ActionA C A} {T : ActionA D A} {F : AF C D}

theorem bill (M : S.ModData T F) (i : Mor x y) (g : Mor (S y sat) z) :
    p.beam T (F.map i) ((M.move y sat).hom ≫ₐ F.map g) ≫ₐ (M.move z p.dress).hom =
    (M.move x p.lamp).hom ≫ₐ F.map (p.beam S i g) := by
  let d := p.dress
  have split :
      T.map ((M.move y sat).hom ≫ₐ F.map g) (aid d) =
      T.map (M.move y sat).hom (aid d) ≫ₐ T.map (F.map g) (aid d) := by
    rw [← BiAF.map_seq, Mor.aid_seq]

  have e := congrArg (fun h =>
    (T.assoc (F y) sat d).inv ≫ₐ h ≫ₐ F.map (S.assoc y sat d).inv) (M.assoc y sat d)
  simp only [Mor.seq_assoc, ← F.map_seq, IsoA.hom_inv, F.map_aid,
    Mor.seq_aid, IsoA.inv_hom_seq] at e
  unfold beam
  rw [split, Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc,
    M.natural, ← Mor.seq_assoc (T.map (IsoA.hom _) _), ← Mor.seq_assoc (IsoA.inv _),
    e, Mor.seq_assoc (IsoA.hom _), ← Mor.seq_assoc,
    M.natural, Mor.seq_assoc, ← F.map_seq (IsoA.inv _), ← F.map_seq]


end Bulb

/-- Fractional kernel bound, invariant under isomorphic test arrows. -/
def Sight {C : Ac.{0}} [Abel C] [Measured C] (δ : ℝ)
    {x y : C} (f : Mor x y) : Prop :=
  (len C).sb f.ker ≤ δ * len C x

lemma Sight.iso {C : Ac.{0}} [Abel C] [Measured C] {δ : ℝ}
    {x y x' y' : C} {f : Mor x y} {g : Mor x' y'}
    (h : Sight δ f) (i : IsoA x x') (j : IsoA y y')
    (e : f ≫ₐ j.hom = i.hom ≫ₐ g) :
    Sight δ g := by
  have a := (len C).iso i
  have b : (len C).rk f = (len C).rk g := by
    rw [← (len C).rk_seq_monic f j.hom_monic,e,
      (len C).rk_epic_seq i.hom_epic]
  have k : (len C).sb f.ker = (len C).sb g.ker := add_right_cancel <|
    ((len C).ker_add_rk f).trans ((a.trans ((len C).ker_add_rk g).symm).trans
      (congrArg ((len C).sb g.ker + ·) b.symm))
  unfold Sight
  rw [← a, ← k]
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
