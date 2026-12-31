module

public import OAI.NumberTheory.Langlands.ActionA.CoherentOn
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Radio
public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Motor
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Actors on through-fog hearts -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

open PIT Filter
open scoped Ac

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

private theorem nu (p : Film) (X) :
    p.ν X = p.factor * (len p.C X - (len p.C).rk (p.depth X)) :=
  congrArg (p.factor * ·)
    (eq_sub_of_add_eq' ((len p.C).sb_add_quot (p.depth X).range))

theorem Motor.cost {p : Film} (w : Motor p N) (a X) :
    p.ν (w.t X a) = len N a * p.ν X := by
  rw [nu,nu,← w.depth,(w.scales a).rk_mul,mul_left_comm (len N a),mul_sub (len N a),
    ← (w.scales a).len_mul]
  rfl

variable {I : Type}

abbrev Ensemble (p : I → Film) (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] :=
  ∀ i, Motor (p i) N

namespace Ensemble

variable {p : I → Film}
  (w : Ensemble p N)
  (U : UFrame I)

def key (a : N) : AnnualRelay U p U p (len N a) where
  index := id
  year i := (w i).t.right a
  exact i := ((w i).scales a).exact
  short := .of_forall fun _ _ h => Motor.clear _ h a
  nonneg := (len N).nonneg _
  scale X c h := by
    change Tendsto (fun i => (p i).ν ((w i).t (X i) a)) _ _
    simp only [Motor.cost]
    exact h.const_mul _

variable [Serre.Available.{0}]

local notation "G" => haze U p

def sound (a : N) : AF (G).world (G).world := (w.key U a).relay.af

theorem sound_map (a : N) {X Y : ∀ i, (p i).C} (f : ∀ i, Mor (X i) (Y i)) :
    (w.sound U a).map ((G).fuse.map f) = (G).fuse.map (fun i => ((w i).t.right a).map (f i)) :=
  (w.key U a).map _

def broadcast (F H : AF (G).world (G).world) (a : ∀ X, Mor (F X) (H X))
    (h : ∀ {X Y : ∀ i, (p i).C} (f : ∀ i, Mor (X i) (Y i)),
      F.map ((G).fuse.map f) ≫ₐ a _ = a _ ≫ₐ H.map ((G).fuse.map f)) : AT F H :=
  ⟨a, fun f => (G).quo.rightFrac.natural F H a (fun {X Y} f => @h X Y (fun i => (Ac.eval _ i).map f)) f⟩

def radio : Radio (G).world N where
  atKey := w.sound U
  exact a := (w.key U a).relay.exact
  tune {a b} f := broadcast U _ _
    (fun X => (G).fuse.map fun i => (w i).t.map (aid ((G).repr X i)) f)
    (by
      intro X Y g
      erw [sound_map,sound_map,← Fuse.map_seq,← Fuse.map_seq]
      apply congrArg
      exact funext fun i => ((w i).t.rightAT f).natural _)
  unit := broadcast U _ _
    (fun X => (G).fuse.map fun i => ((w i).t.unit ((G).repr X i)).hom)
    (by
      intro X Y g
      erw [sound_map,AF.id_map,← Fuse.map_seq,← Fuse.map_seq]
      apply congrArg
      exact funext fun i => (w i).t.unit_nat _)
  join a b := broadcast U _ _
    (fun X => (G).fuse.map fun i => ((w i).t.assoc ((G).repr X i) a b).hom)
    (by
      intro X Y g
      erw [AF.seq_map,sound_map,sound_map,sound_map,← Fuse.map_seq,← Fuse.map_seq]
      apply congrArg
      exact funext fun i => ((w i).t.assocAI a b).natural _)

theorem key_map (a : N) {X Y : ∀ i, (p i).C} (f : ∀ i, Mor (X i) (Y i)) :
    ((w.radio U).atKey a).map ((G).fuse.map f) =
      (G).fuse.map (fun i => ((w i).t.right a).map (f i)) :=
  sound_map ..

theorem key_cut (a : N) {X : ∀ i, (p i).C} (s : ∀ i, Sb (X i)) :
    ((w.radio U).atKey a).sub ((G).fuse.cut s) =
      (G).fuse.cut (fun i => ((w i).t.right a).sub (s i)) :=
  (w.key U a).cut s

theorem tune (X : ∀ i, (p i).C) {a b} (f : Mor a b) :
    ((w.radio U).tune f).app ((G).fuse.obj X) =
      (G).fuse.map (fun i => (w i).t.map (aid (X i)) f) := rfl

theorem unit (X : ∀ i, (p i).C) :
    (w.radio U).unit.app ((G).fuse.obj X) =
      (G).fuse.map (fun i => ((w i).t.unit (X i)).hom) := rfl

theorem join (X : ∀ i, (p i).C) (a b : N) :
    ((w.radio U).join a b).app ((G).fuse.obj X) =
      (G).fuse.map (fun i => ((w i).t.assoc (X i) a b).hom) := rfl

end Ensemble
end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
