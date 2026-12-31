module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Crate
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeNat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteSupport
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoot.ShootTapeOps

/-! # Invoice conjugation through the cube -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}


section
variable {U : UFrame I} {p q s a b : Batch M.N} {u v : Grain M.N}

private theorem through (g : Tape M p q) (f : Tape M a b)
    (d : Bool) :
    (cube d p s v a).seq ((static d g _).seq (dyn d q (f.wl (s.mul v.box)))) =
    ((((toll g v).tape.wl s).wr a).seq (f.wl _)).seq (cube d q s v b) := by
  rw [←Tape.assoc, cube_p, Tape.assoc, cube_x, ←Tape.assoc]

private theorem patch {s t q : Batch M.N}
    {p r z : Batch M.N} {x y : Batch M.N}
    {c : Tape M s t} {v : Tape M t q} {h : Tape M s p} {k : Tape M p q}
    {g : Tape M p r} {f : Tape M r z}
    {f' : Tape M q x} {g' : Tape M x y} {m : Tape M q y} {e : Tape M z y}
    (l : c.seq v = h.seq k)
    (r : k.seq m = (g.seq f).seq e)
    (s : (f'.seq g').Same U m) :
    (c.seq ((v.seq f').seq g')).Same U ((((h.seq g).seq f).seq e)) := by
  rw [Tape.assoc, ←Tape.assoc, l, Tape.assoc, Tape.assoc (h.seq g),
    Tape.assoc h g, ←Tape.assoc g, ←r]
  exact .seq (.refl _) (.seq (.refl _) s)

private theorem push_y (g : Tape M p q) (f : Tape M a b) (r : Shoot M u v)
    (hg : g.Uses U ⊥) :
    ((cube true p s u a).seq
      (((((r.tape.wl s).wr a).seq (f.wl (s.mul v.box))).wr p).seq (g.wl _))).Same U
    (((((((haul p r).seq (toll g v)).tape.wl s).wr a).seq (f.wl _))).seq
      (cube true q s v b)) := by
  rw [Tape.wr_seq, Shoot.tape_seq, Tape.wl_seq, Tape.wr_seq]
  exact patch (cube_v true r p s a) (through (s := s) (v := v) g f true)
    ((f.wl _).uses_top.interchange hg (.of_forall fun _ => disjoint_bot_right))

end

theorem crate_same {U} (a b : TripLog w x y c j d)
    (σ : SeedRun a b) (f : Run a b) (k : Idle a b) (hk : k.Uses U ⊥) :
    ((crate a).seq (invoice a b σ f k)).Same U
      ((pick a b (relay a.s b.s σ.shoot k) f).seq (crate b)) := by
  cases j
  · exact push_y (s := w.left.batch) ((stackY w k).tape w.mask) (f.tape w.mask) σ.shoot
      ((Tape.uses_cut hk w.mask).wl _)
  · have h := through (s := w.right.batch) (v := w.satellite)
      ((stackX w σ.shoot k).tape w.mask) (f.tape w.mask) false
    exact .of_forall fun _ => congrFun h _

theorem crate_canonical {U} (a b : TripLog w x y c j d)
    (σ : SeedRun a b) (f : Run a b) (k l : Idle a b)
    (e : k.Same U l) (hl : l.Uses U ⊥) :
    ((crate a).seq (invoice a b σ f k)).Same U
      ((pick a b (relay a.s b.s σ.shoot l) f).seq (crate b)) := by
  have t : (invoice a b σ f k).Same U (invoice a b σ f l) := by
    cases j
    · exact Tape.same_cut (.seq (.refl _) ((e.wl _).wl _)) _
    · exact Tape.same_cut (.seq (MX.Same.wr (.seq (.refl _) (e.wl _)) _) (.refl _)) _
  exact (Tape.Same.seq (.refl _) t).trans (crate_same a b σ f l hl)

end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
