module

public import OAI.NumberTheory.Langlands.LabelCat.LabelCatBasic
import OAI.NumberTheory.Langlands.GA.SGUnit

/-!
# Inclusion into labelled category
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LabelCat

open scoped Ac SG

variable {C : Ac} [Tensor C] {G : SG} (L : LabelCat C G) [L.Law]

omit [L.Law] in
theorem single_congr {X Y : L.cat} {hX : L.Pure X} {hY : L.Pure Y}
    {g g' : GA (L.lab X) (L.lab Y)} {f f' : Mor (L.base X) (L.base Y)}
    (a : g = g') (b : f = f') :
    L.single hX hY g f = L.single hX hY g' f' := by rw [a, b]

local macro "singles" : tactic => `(tactic|
  (simp only [singleIso_hom, single_tensor, single_seq, IsoA.refl]
   apply single_congr <;>
     (try dsimp only [base_atom, lab_atom, base_tensor, lab_tensor, base_unit, lab_unit]) <;>
     simp only [GA.id_seq, GA.seq_id, GA.tensor_id, tMap_aid, Mor.aid_seq, Mor.seq_aid]))

/-- Monoidal inclusion, using the unit label. -/
@[instance_reducible]
def incl : TFun C L.cat where
  obj A := L.atom A G.one
  map f := L.single (L.pure_atom ..) (L.pure_atom ..) (.id G.one) f
  map_add _ _ := map_add _ _ _
  map_aid _ := (L.aid_eq (L.pure_atom ..)).symm
  map_seq _ _ := by singles
  mul A B := L.singleIso ((L.pure_atom ..).mul (L.pure_atom ..)) (L.pure_atom ..)
    (.rUnit G.one) (.refl (A ⊗ₒ B))
  unit := L.singleIso L.pure_unit (L.pure_atom ..) (.id G.one) (.refl (tUnit C))
  mul_nat _ _ := by
    singles
  assoc A B D := by
    rw [L.aid_eq (L.pure_atom D _), L.aid_eq (L.pure_atom A _),
      L.assoc_eq (L.pure_atom A _) (L.pure_atom B _) (L.pure_atom D _)]
    singles
    have t := GA.triangle G.one G.one
    rw [GA.lUnit_one] at t
    rw [ra₉% t]
  braid A B := by
    rw [L.braid_eq (L.pure_atom A _) (L.pure_atom B _)]
    singles
    rw [GA.braid_rUnit, GA.lUnit_one]
  lunit A := by
    rw [L.aid_eq (L.pure_atom A _), L.lunit_eq (L.pure_atom A _)]
    singles
    rw [GA.lUnit_one]
  runit A := by
    rw [L.aid_eq (L.pure_atom A _), L.runit_eq (L.pure_atom A _)]
    singles

theorem incl_obj (A : C) : L.incl A = L.atom A G.one := rfl

theorem incl_map {A B : C} (f : Mor A B) :
    L.incl.map f = L.single (L.pure_atom A _) (L.pure_atom B _) (.id G.one) f := rfl

theorem incl_map_injective (A B : C) : Function.Injective (fun f : Mor A B => L.incl.map f) :=
  L.single_injective (L.pure_atom A _) (L.pure_atom B _) (.id G.one)

end OAI.NumberTheory.Langlands.LabelCat
