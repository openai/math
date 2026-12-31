module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Kite
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.Analysis.Langlands.Growth.Tropical
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel.PixelOps

/-!
# Positive plain pad and gates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


namespace Kite

variable {p : c.Plan} {w : f.Paint p} {y : YKit c.r} {V : Alphabet}

variable (d : Kite F C w y V)

def aim : S.Flag d.tape := C.tag (.right _ _) p.u

lemma final_eq (k : p.Swatches) :
    S.run (.left _ _) d.warm + C.tag (d.bar k) p.u +
      S.run (.left _ _) d.cool + S.run (.left _ _) d.warm = d.aim := by
  let r := (d.bar k).piece
  have hr : r.port = d.bar k := Port.piece_port _
  have h : S.run (.left _ _) d.warm = C.tag r.compl.port p.u := by
    refine d.jig.climate.tag_eq_hot (p := .left p.mask V) d.jig.u_pos.le ?_
    intro x y
    rw [EN.Piece.get_port, EN.Piece.get_port, ← r.port_orbit, hr]
    obtain ⟨a,v⟩ := x
    obtain ⟨b,z⟩ := y
    change a = b ↔ _
    refine ⟨?_, fun he ↦ congrArg Prod.fst he⟩
    rintro rfl
    simp [bar,Port.Orbit]
  have hs : S.run (.left _ _) d.warm + C.tag (d.bar k) p.u = C.thermal d.tape p.u := by
    rw [h, add_comm, ← hr, ← d.jig.climate.tag_joint r.apart, r.apart_pair]
    exact d.jig.climate.run_thermal_gate ..
  rw [hs, cool, warm]

  rw [← stack_thermal d.jig.climate,
    ← stack_left, ← stack_left, ← d.jig.climate.thermal_add,
    ← d.jig.climate.thermal_add, show p.u + -(p.u+p.u) + p.u = 0 by ring,
    d.jig.climate.thermal_zero, zero_stack]
  rfl

def fuel (t : Bool) : f.Fire f.positive S p.mask :=
  fun i => d.burst t (w.packet _ _ i).β

def beacon (t : Bool) := d.jig.echo (d.fuel t)

def plain (t : Bool) (s : Side) (b : Band) : (F.slot (f.X s b)).Flag d.tape :=
  let Z := F.slot (f.X s b)
  let extend := Z.run (.left p.mask V)
  extend ((F.reduce _).flag (d.beacon t)) +
    (f.pix s b).paint F (d.code t 1) +
    extend (Z.play d.cool) + extend (Z.play d.warm)

def tri (b : Band) : Tri f f.positive b S d.tape where
  fire i := S.run (.left _ _) (d.fuel false i)
  q i := d.buzz false (w.packet _ _ i).β
  t := S.run (.left _ _) d.cool

lemma code_one (t) :
    d.code t 1 = fun i : f.Pane s b => d.buzz t (w.packet _ _ i).β := by
  funext i
  rw [code,one_mul]

lemma plain_eq (b : Band) :
    d.plain false f.positive b =
      (d.tri b).pad d.jig.toSetup 0 + (F.slot _).play (S.run (.left _ _) d.warm) := by
  simp only [plain,code_one,beacon,tri,Tri.pad,Setup.echo_run,
    Beam.flag_run,spin_zero,Screen.play_run]


section
variable [Noise.Channels]

lemma plain_bias (t s b) :
    dist (d.plain t s b) ((F.slot _).play d.aim) ≤ 2 * (c.M^20 * p.error) := by
  let Z := F.slot (f.X s b)
  have h : dist ((F.reduce _).flag (d.beacon t)) (Z.play d.warm) ≤ c.M^20 * p.error := by
    rw [show Z.play d.warm = (F.reduce _).flag (F.board.play d.warm)
      from (Beam.flag_play ..).symm, ← d.jig.echo_const f.positive]
    exact ((d.jig.slot.reduction (f.X s b)).dist_le ..).trans
      (d.jig.dist_echo (fun _ ↦ d.burst_bias ..))
  let a := S.run (.left _ V) d.warm
  let q := fun i : f.Pane s b ↦ C.tag (d.bar (w.packet _ _ i).β) p.u
  have h1 : dist
      (Z.run (.left _ _) ((F.reduce _).flag (d.beacon t)) +
        (f.pix s b).paint F (d.code t 1))
      ((f.pix s b).paint F (fun i => a + q i)) ≤ 2 * (c.M^20 * p.error) := by
    rw [code_one, Pixel.paint_add _ d.jig.slot, Pixel.paint_const _ d.jig.slot]
    apply (dist_sum_le ..).trans
    rw [Screen.play_run,Rack.dist_run,two_mul]
    exact add_le_add h (Pixel.dist_paint_le _ d.jig.slot fun _ ↦ d.buzz_bias ..)
  have hh := finish_close d.jig.slot _
    (finish_close d.jig.slot _ h1 (S.run (.left ..) d.cool)) a
  simp only [q,a,d.final_eq,Pixel.paint_const _ d.jig.slot,Screen.play_run] at hh
  exact hh

lemma paid (hb : FitsBand c.T b) {R} (hr : Radius c R) :
    ∃ u, (d.tri b).Paid R (c.M^300) (F := F) u := by
  have h := d.circuit (s := f.positive) (b := b) false 1
  rw [d.code_one] at h
  exact d.jig.paid hb hr _ h
    (fun _ ↦ (Tail.run_iff _).mpr
      ((d.burst_tail ..).mono (by tropical [d.jig.big.start])))
    ((Tail.run_iff _).mpr (d.cool_tail.mono (by tropical [d.jig.big.start])))

lemma ticket {lit : f.Pane f.positive b → Equiv.Perm d.roll}
    (hb : FitsBand c.T b) {R} (hr : Radius c R)
    (hp : (d.tri b).Produces 0 w lit)
    (hf : let a := S.run (.left d.tape d.grid) (S.run (.left _ _) d.warm)
      ∀ i, rename (lit i) a = a) :
    Ticket f.positive R (1+1)
      (pivot (f.pix _ b) 0 lit (d.plain false _ b)) := by
  obtain ⟨u,h⟩ := d.paid hb hr
  let v := d.jig.venue hb
  rw [plain_eq]
  refine Ticket.pivot_add v hr (hp.ticket v hr d.jig.paint ?_ h)
    ((Tail.run_iff _).mpr d.warm_tail) (by tropical [d.jig.big.start]) hf
  rw [← d.jig.climate.embed_zero d.grid]
  apply (tail_embed d.jig.climate _).mono
  rw [d.jig.climate.embed_zero,dist_self,mul_zero]
  tropical [d.jig.big.start]

end

def swing (z : d.grid → Z p.N p.J) : Equiv.Perm d.roll where
  toFun x := ((x.1.1, d.encode.symm (d.encode x.1.2 + z x.2)), x.2)
  invFun x := ((x.1.1, d.encode.symm (d.encode x.1.2 - z x.2)), x.2)
  left_inv _ := by simp
  right_inv _ := by simp

def shift (a : d.grid → W p.N c.d p.J) : Equiv.Perm d.roll where
  toFun x := (((x.1.1 : W p.N c.d p.J) + a x.2, x.1.2), x.2)
  invFun x := (((x.1.1 : W p.N c.d p.J) - a x.2, x.1.2), x.2)
  left_inv _ := by simp
  right_inv _ := by simp

def turn (U : Vec c.r → Vec c.r) : Equiv.Perm d.roll :=
  Equiv.prodCongr (.refl _) (y.rot U).symm

lemma swing_keeps (z) (x : S.Flag p.mask) :
    rename (d.swing z) (S.run (.left _ _) (S.run (.left _ _) x)) =
      S.run (.left _ _) (S.run (.left _ _) x) := by
  simp only [rename, ← Rack.run_trans]
  congr 1
  ext

  apply (d.swing z).injective
  change (d.swing z) ((d.swing z).symm _) = _
  rw [Equiv.apply_symm_apply]
  rfl

lemma turn_keeps (U) (x : S.Flag d.tape) :
    rename (d.turn U) (S.run (.left _ _) x) = S.run (.left _ _) x := by
  rw [rename, ← Rack.run_trans]
  congr 1
  ext
  apply (d.turn U).injective
  change (d.turn U) ((d.turn U).symm _) = _
  rw [Equiv.apply_symm_apply]
  rfl

lemma shift_cool (a) :
    rename (d.shift a) (S.run (.left _ _) (S.run (.left _ _) d.cool)) =
      S.run (.left _ _) (S.run (.left _ _) d.cool) := by
  let r := (Port.left p.mask V).trans (.left _ d.grid)
  simp only [← Rack.run_trans]
  change rename _ (C.tag r (-(p.u+p.u))) = C.tag r _
  rw [rename_tag]
  refine d.jig.climate.tag_eq_cold (neg_nonpos.mpr (add_nonneg d.jig.u_pos.le d.jig.u_pos.le)) ?_
  intro x y
  simp only [r, Port.orbit_trans, Port.orbit_left]

  exact ⟨And.right, fun h ↦ ⟨(d.shift a).symm_apply_apply y,h⟩⟩

lemma shift_cool_stack (a) :
    let x := stack (S.run (.left p.mask V) d.cool) (C.thermal d.grid (-(p.u+p.u)))
    rename (d.shift a) x = x := by
  let r := (Port.left p.mask V).trans (.left _ d.grid)
  have hp : r.Apart (.right _ _) := (Port.apart _ _).pre_left _
  have hi (x y) : hp.pair.Orbit x y ↔ x.1.2 = y.1.2 :=
    show ((y.1.1,x.1.2),y.2) = y ↔ _ from
      (by rcases y with ⟨⟨_,_⟩,_⟩; simp)
  dsimp only
  rw [stack, ← Rack.run_trans]
  let t := -(p.u+p.u)
  change rename _ (C.tag r t + C.tag _ t) = C.tag r t + C.tag _ t
  rw [← d.jig.climate.tag_joint hp, rename_tag]
  refine d.jig.climate.tag_eq_cold (neg_nonpos.mpr (add_nonneg d.jig.u_pos.le d.jig.u_pos.le)) ?_
  intro x y
  rw [Port.orbit_trans,hi,hi]
  exact ⟨And.right, fun h ↦ ⟨(d.shift a).symm_apply_apply y,h⟩⟩

end Kite

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
