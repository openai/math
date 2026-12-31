module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Terrace.Quad

/-!
# Cylinders
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Glaze
open scoped Ac
open ArithmeticIntersections Spindle Filter _root_.Topology

variable {I J : Type} [Serre.Available.{0}]
variable {V : UFrame J} {U : UFrame I} {R : Arith} [R.NeutralTensor]
  {X Y Z W : double V U R} {A B C D : Raw (last V U) R}

private lemma Tray.thread_assoc_inv (h : Tray X A) (k : Tray Y B) (l : Tray Z C) :
    (h.tensor (k.tensor l)).thread ((h.tensor k).tensor l)
      (fun _ => (tAssoc ..).inv) = (tAssoc ..).inv :=
  Tray.map_inv ((h.tensor k).tensor l) (h.tensor (k.tensor l))
    (fun j => tAssoc (X.rep j) (Y.rep j) (Z.rep j)) _ (Tray.map_assoc h k l)

lemma Tray.thread_cross (h : Tray X A) (k : Tray Y B) (l : Tray Z C) (m : Tray W D) :
    ((h.tensor k).tensor (l.tensor m)).thread ((h.tensor l).tensor (k.tensor m))
      (fun _ => (tInterchange ..).hom) = (tInterchange ..).hom := by
  let g := l.tensor m
  let e := k.tensor m
  simp only [tInterchange, IsoA.trans_hom, IsoA.symm_hom, IsoA.tensor, IsoA.refl_hom]
  rw [Tray.seq _ (h.tensor (k.tensor g)), Tray.seq _ (h.tensor (l.tensor e)),
    Tray.map_tensor h (k.tensor g) h (l.tensor e),
    Tray.seq _ ((k.tensor l).tensor m), Tray.seq _ ((l.tensor k).tensor m),
    Tray.map_tensor (k.tensor l) m (l.tensor k) m]
  erw [Tray.map_assoc h k g, Tray.thread_assoc_inv k l m, Tray.map_braid k l,
    Tray.aid_eq h, Tray.aid_eq m,
    Tray.thread_assoc_inv h l e, Tray.map_assoc l k m]
end Glaze

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender Filter _root_.Topology Glaze
open Matrix

variable {I J : Type} {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}
  {Q : Vault D L} {g : Gallery L}

namespace Terrace
variable (P : Terrace Q g V)
variable {m n : Machine L.P} {w v : Ctx Noise} {E F : Clear U R}

private lemma thread_weave (w v E F) :
    ((P.emblazon w E).tensor (P.emblazon v F)).thread
      (P.emblazon (w.pair v) (E ⊗ₒ F)) (fun _ => (tInterchange ..).hom) =
      (tInterchange ..).hom :=
  Tray.thread_cross (P.clay w) (P.enamel E) (P.clay v) (P.enamel F)

/-- Left cylinder iso on coefficients. -/
def lc (L : Arc M (Clear U R)) (w v : Ctx Noise) (E F) :
    IsoA ((coins L w ⊗ₒ E) ⊗ₒ coins L v ⊗ₒ F) (coins L (w.pair v) ⊗ₒ E ⊗ₒ F) :=
  tInterchange ..

lemma see_left (b : Book g w.pos m) {T : Rule m (coins L w ⊗ₒ E)} (ht : L.Formula T)
    (v F) :
    P.see (w.pair v) (E ⊗ₒ F) (b.reindex .inl)
      (Rule.push (lc L w v E F).hom (Rule.amplify T ⊤)) =
    P.box (P.see w E b T) ⊤ := by
  rw [see, box, see, ← (P.emblazon v F).top, ← Tray.paint_tensor, ← P.thread_weave]
  erw [← Tray.push]
  apply Tray.congr
  filter_upwards [P.sees b] with j hj
  rw [← Pack.read_left ((P.S j).pack w E) ((P.S j).pack v F) hj ht]
  exact (Pack.amp_pair ((P.S j).slotPack w) ((P.S j).slotPack v) E F).push
    (hj.left ((P.S j).session v)) (.amplify ht ⊤)

def rc (L : Arc M (Clear U R)) (w v : Ctx Noise) (E F) :
    IsoA ((coins L v ⊗ₒ F) ⊗ₒ coins L w ⊗ₒ E) (coins L (w.pair v) ⊗ₒ E ⊗ₒ F) :=
  (tBraid ..).trans (tInterchange ..)

lemma see_right (b : Book g v.pos m) {T : Rule m (coins L v ⊗ₒ F)} (ht : L.Formula T)
    (w E) :
    P.see (w.pair v) (E ⊗ₒ F) (b.reindex .inr)
      (Rule.push (rc L w v E F).hom (Rule.amplify T ⊤)) =
    P.box ⊤ (P.see v F b T) := by
  have e : (Rule.push (rc L w v E F).hom (Rule.amplify T ⊤)) =
      Rule.push (lc L w v E F).hom (Rule.push (tBraid ..).hom (Rule.amplify T ⊤)) := by
    funext n i
    simp only [Rule.push, rc, lc, IsoA.trans_hom, wl_seq, Mor.seq_push]
  rw [e, see, box, see, ← (P.emblazon w E).top, ← Tray.paint_tensor, ← P.thread_weave]
  erw [← Tray.push]
  apply Tray.congr
  filter_upwards [P.sees b] with j hj
  rw [← Pack.read_right ((P.S j).pack w E) ((P.S j).pack v F) hj ht]
  exact (Pack.amp_pair ((P.S j).slotPack w) ((P.S j).slotPack v) E F).push
    (hj.right ((P.S j).session w)) (.push (.amplify ht ⊤) _)

end Terrace
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
