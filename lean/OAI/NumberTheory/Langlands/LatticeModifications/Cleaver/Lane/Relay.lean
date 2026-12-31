module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Highway
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plant
import OAI.NumberTheory.Langlands.Stored.Active
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-! # Arithmetic in transit -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}

variable {U : UFrame I}

set_option backward.isDefEq.respectTransparency.types false in
theorem relay_id (a : Bay w x y c j d) :
    relay a a (.id _ _) (.id _ _) = .id _ _ := by
  cases j
  · simp only [relay, stackY, haul_id', Shoot.id_seq, MX.wl_id]
    exact toll_id' ..
  · simp only [relay,stackX,Shoot.mx_id,MX.wl_id,MX.wr_id,MX.id_seq]
    exact toll_id' ..

variable (a b c' : Bay w x y c j d)

theorem relay_glint {f g} (k) (h : Glint U w.viewer f g) :
    Glint U w.viewer (relay a b f k) (relay a b g k) := by
  cases j
  · exact (h.to_haul _).seq (.refl _)
  · exact (((h.flare.wl _).wr _).seq (.of_forall fun _ _ _ _ => rfl)).glint _ _

theorem relay_same (f) {k l} (h : MX.Same U k l) :
    (relay a b f k).Same U (relay a b f l) := by
  cases j
  · exact Shoot.Same.seq (.refl ..) (toll_same (Tape.same_cut (h.wl _) _) _)
  · exact toll_same (Tape.same_cut (.seq (.refl _) (h.wl _)) _) _

private theorem stack_add {p q : Batch M.N} (k l : MX M p q) (m) (v) :
    toll ((k + l).tape m) v = toll (k.tape m) v + toll (l.tape m) v :=
  toll_add (fun _ => rfl) _

theorem relay_add_1 (f g k) :
    relay a b (f+g) k = relay a b f k + relay a b g k := by
  cases j
  · simp only [relay,haul_add]
    exact funext fun _ => Ent.add_seq ..
  · simp only [relay,stackX,Shoot.mx_add,MX.wl_add,MX.wr_add,MX.add_seq]
    exact stack_add ..

theorem relay_add_2 (f k l) :
    relay a b f (k+l) = relay a b f k + relay a b f l := by
  cases j
  · simp only [relay,stackY,MX.wl_add,stack_add]
    exact funext fun _ => Ent.seq_add ..
  · simp only [relay,stackX,MX.wl_add,MX.seq_add]
    exact stack_add ..

private theorem seq_X (w : Kiosk M) {u v z : Grain M.N}
    {p q r : Batch M.N} (f : Shoot M u v) (g : Shoot M v z)
    (k : MX M p q) (l : MX M q r) (hk : k.Uses U ⊥) :
    (stackX w (f.seq g) (k.seq l)).Same U ((stackX w f k).seq (stackX w g l)) := by
  rw [stackX,stackX,stackX,Shoot.mx_seq,MX.wl_seq,MX.wr_seq,MX.wl_seq,MX.assoc,MX.assoc]
  refine MX.Same.seq (.refl _) ?_
  have hh : (g.mx.wl w.left.batch).Uses U (fun _ => ⊤) :=
    .of_forall fun _ _ _ _ => Stored.supports_top ..
  rw [← MX.assoc, ← MX.assoc (k.wl _)]
  exact .seq (hh.interchange hk (.of_forall fun _ => disjoint_bot_right)) (.refl _)

private theorem stack_toll {p q r : Batch M.N} (k : MX M p q) (l : MX M q r) (m) (v) :
    toll ((k.seq l).tape m) v = (toll (k.tape m) v).seq (toll (l.tape m) v) :=
  toll_seq ..

private theorem swing {u v z : Grain M.N} {p q r : Batch M.N}
    (f : Shoot M u v) (g : Shoot M v z) (k : Tape M p q) (l : Tape M q r)
    (hk : k.Uses U ⊥) :
    ((haul p (f.seq g)).seq (toll (k.seq l) z)).Same U
      (((haul p f).seq (toll k v)).seq ((haul q g).seq (toll l z))) := by
  rw [haul_seq,toll_seq,Shoot.seq_assoc,Shoot.seq_assoc]
  refine Shoot.Same.seq (.refl ..) ?_
  rw [←Shoot.seq_assoc, ←Shoot.seq_assoc (toll k _)]
  exact .seq (toll_haul hk g) (.refl ..)

theorem relay_seq (f g k l) (hk : MX.Uses U ⊥ k) :
    (relay a c' (Shoot.seq f g) (MX.seq k l)).Same U
      ((relay a b f k).seq (relay b c' g l)) := by
  cases j
  · simp only [relay,stackY,MX.wl_seq]
    exact swing f g _ _ (Tape.uses_cut (hk.wl _) _)
  · simp only [relay]
    erw [←stack_toll]
    exact toll_same (Tape.same_cut (seq_X w f g k l hk) _) _

end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
