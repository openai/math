module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.Stored.Active
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI

/-! # Tolls on the payload slot -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Filter
open scoped Ac

variable {I : Type} {M : Machine I}
variable {p q r : Batch M.N} {a b c : Grain M.N}

lemma toll_id' (p : Batch M.N) (a) :
    toll (.id M p) a = .id M (load p a) := by
  funext i
  unfold toll Shoot.fromWire
  beta_reduce
  erw [Tape.fire_id, Active.wl_aid]
  rfl

lemma toll_seq (f : Tape M p q) (g : Tape M q r) (a) :
    toll (f.seq g) a = (toll f a).seq (toll g a) := by
  funext i
  unfold toll Shoot.seq Shoot.val Shoot.fromWire
  beta_reduce
  erw [Ent.ofEq_seq, Tape.fire_seq, Active.wl_seq]
  rfl

lemma toll_add {f g h : Tape M p q} (v : ∀ i, h.val i = f.val i + g.val i) (a) :
    toll h a = toll f a + toll g a := by
  funext i
  change _ = (toll f a).val i + (toll g a).val i
  unfold toll Shoot.val Shoot.fromWire Ent.ofEq Tape.fire
  beta_reduce
  erw [v, Machine.fire_add, Active.wl_add, Car.pure_add, Car.regrade_add]

lemma toll_haul {U : UFrame I} {f : Tape M p q} (k : f.Uses U ⊥) (g : Shoot M a b) :
    ((haul p g).seq (toll f b)).Same U ((toll f a).seq (haul q g)) := by
  filter_upwards [k.fire] with i ki
  unfold haul toll Shoot.seq Shoot.val Shoot.fromWire Ent.seq Ent.ofEq
  beta_reduce
  erw [Car.thenTo_regrade, Car.regrade_thenTo, ← Car.whiskL_pure, ← Car.whiskL_pure]
  apply Car.interchange
  unfold Car.pure
  exact (ki.commute_all _).symm.seq_right (.passive_right ..)


lemma toll_same {U : UFrame I} {f g : Tape M p q} (h : f.Same U g) (a) :
    (toll f a).Same U (toll g a) := by
  filter_upwards [h.fire] with i hi
  unfold Shoot.val toll Shoot.fromWire
  beta_reduce
  rw [hi]

lemma haul_id' (p : Batch M.N) (a) :
    haul p (.id M a) = .id M (load p a) := by
  funext i
  unfold haul Shoot.val Shoot.id Ent.id Ent.ofEq
  erw [Car.whiskR_regrade, Car.whiskR_pure, Active.wr_aid]
  rfl

lemma haul_seq (p : Batch M.N) (f : Shoot M a b) (g : Shoot M b c) :
    haul p (f.seq g) = (haul p f).seq (haul p g) := by
  funext i
  exact Car.whiskR_thenTo _ _ _ _

lemma haul_add (p : Batch M.N) (f g : Shoot M a b) :
    haul p (f + g) = haul p f + haul p g := by
  funext i
  exact Car.whiskR_add _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight
