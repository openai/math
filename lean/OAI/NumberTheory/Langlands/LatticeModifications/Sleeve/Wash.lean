module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Diamond
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Curtain
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI

/-!
# Washing a wide wire into a clear meal
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open LongBridge Cuisine
variable {I : Type} {M : Machine I} [Serre.Available.{0}]

structure Wash (U : UFrame I) (p q : Lamps M) where
  S : PIT.Curtain p q
  down : S.Down U
  clear : ∀ i X, (q i).τ.app X = 0
  fac : ∀ i, (q i).factor = 1

namespace Wash
variable {U : UFrame I} {p q : Lamps M} (w : Wash U p q)

abbrev path := clearPath (films q) w.clear w.fac
abbrev F := w.down.α w.clear w.fac
abbrev relay := w.down.bridge

variable {a b : Batch M.N}

abbrev drain (a : Batch M.N) :
    Mor (wire U p a) (w.relay.af (wire U q a)) :=
  w.down.drain (M.value a)

abbrev socket (g : (plank U q).ok (glow q a)) :
    IsoA (wire U q a) (w.path.beam U (meal U q a)) :=
  (w.path.joint U (glow q a) g).iso

abbrev shift (a : Batch M.N) :=
  w.relay.comp w.path (amberPath (films p)) (meal U q a)

def slip (g : (plank U q).ok (glow q a)) :
    IsoA (w.relay.af (wire U q a)) (light U (films p) (w.F (meal U q a))) :=
  (w.relay.af.iso (w.socket g)).trans (w.shift a).symm

def copy (g : (plank U q).ok (glow q a)) :
    Mor (wire U p a) (light U (films p) (w.F (meal U q a))) :=
  w.drain a ≫ₐ (w.slip g).hom

variable (g : (plank U q).ok (glow q a)) (h : (plank U q).ok (glow q b))

lemma copy_epic : (w.copy g).Epic :=
  w.down.epic.seq (w.slip g).hom_epic

lemma copy_ker : (w.copy g).ker = ((wheel U p).depth _).range := by
  rw [copy,(w.slip g).hom_monic.ker_seq]
  exact w.down.ker

lemma socket_comm (f : Tape M a b) :
    wireMap U q f ≫ₐ (w.socket h).hom =
      (w.socket g).hom ≫ₐ (w.path.beam U).map (mealMap U q f) :=
  (w.path.joint_arrow U (glow q a) (glow q b) g h (f.map q)).comm

lemma shift_comm (f : Tape M a b) :
    (light U (films p)).map (w.F.map (mealMap U q f)) ≫ₐ (w.shift b).hom =
      (w.shift a).hom ≫ₐ w.relay.af.map ((w.path.beam U).map (mealMap U q f)) :=
  w.relay.comp_natural _ _ _

lemma copy_shift :
    w.copy g ≫ₐ (w.shift a).hom = w.drain a ≫ₐ w.relay.af.map (w.socket g).hom := by
  change (_ ≫ₐ _ ≫ₐ (w.shift a).inv) ≫ₐ _ = _
  rw [Mor.seq_assoc,Mor.seq_assoc,(w.shift a).inv_hom, Mor.seq_aid]
  rfl

lemma drain_natural (f : Tape M a b) :
    w.drain a ≫ₐ w.relay.af.map (wireMap U q f) = wireMap U p f ≫ₐ w.drain b :=
  w.down.natural (fun i => M.fire i (f i))

lemma natural (f : Tape M a b) :
    w.copy g ≫ₐ (light U (films p)).map (w.F.map (mealMap U q f)) =
      wireMap U p f ≫ₐ w.copy h := by
  apply (w.shift b).hom_monic.cancel.mp
  rw [Mor.seq_assoc,Mor.seq_assoc,w.shift_comm,← Mor.seq_assoc,w.copy_shift,w.copy_shift,
    Mor.seq_assoc,← AF.map_seq, ← w.socket_comm,AF.map_seq,← Mor.seq_assoc,
    w.drain_natural,Mor.seq_assoc]

/-- A source cut for a horizontally priced meal entry. -/
def Prints (S : Sb (wire U p a)) (T : Sb (meal U q a)) :=
  (w.copy g).push S = (light U (films p)).sub (w.F.sub T)

variable {w g} {S : Sb (wire U p a)} {T : Sb (meal U q a)}

lemma Prints.post (k : w.Prints g S T) (f : Tape M a b) :
    w.Prints h ((wireMap U p f).push S) ((mealMap U q f).push T) := by
  unfold Prints
  rw [w.relay.step_exact w.path (amberPath (films p)) |>.sub_push,
    (light_sat U (films p)).exact.sub_push,
    ← Mor.seq_push,← w.natural g h,Mor.seq_push,k]

variable (w g)

/-- A comparison of readings at a vault. -/

def Mirror (v : Vault p) (r : Ready U v a) (t : Mor (v.cash U a) (w.F (meal U q a))) :=
  r.sq.Square (Sq.refl _) (w.copy g) ((light U (films p)).map t)

variable {w g}

abbrev stamp (w : Wash U p q) (T : Sb (meal U q a)) :=
  (light U (films p)).sub (w.F.sub T)

lemma Mirror.image {v : Vault p} {r : Ready U v a} {t}
    (k : w.Mirror g v r t) :
    (light U (films p)).sub t.range = (w.copy g).push (v.cut U a false) := by
  rw [(light_sat U (films p)).exact.sub_range, ← Mor.push_top, k.push, Sq.refl_push,
      Sq.pull_top,r.sq_hi]
  rfl

lemma id_wire : wireMap U p (Tape.id M a) = aid _ := by
  unfold wireMap
  rw [← Fuse.map_aid]
  refine Fog.map_congr _ (Eventually.of_forall fun i => ?_)
  change (p i).eye.map ((Tape.id M a).fire i) = _
  rw [Tape.fire_id,Bench.Eye.map_aid]

lemma Mirror.compose {v v' : Vault p} {r : Ready U v a} {r' : Ready U v' a} {t}
    (k : w.Mirror g v r t) (pay : v'.Earns v U (Tape.id M a)) :
    w.Mirror g v' r' (v'.map v U (Tape.id M a) ≫ₐ t) := by
  have z := (square r' r pay).seq k
  erw [id_wire,Mor.aid_seq,← AF.map_seq] at z
  exact z
