module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Fuse
public import OAI.NumberTheory.Langlands.LatticeModifications.LucentCord
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Cord pulse and the star product
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open CategoryTheory.Langlands

open Filter Set
open scoped Topology

section

open scoped Ac
open Depths
variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] {d : ℝ}

variable {X Y Z : C}

lemma starLeft (E : C) : (sRight E).LeftExact :=
  (WindowTensor.leftExact E).of_iso {
    app X := sBraid E X
    natural f := sBraid_nat (aid E) f
  }

lemma playStar (hx : Killed d X) (E : FB C) (x : Sb X) :
    (winComp d X _).push (speaker d E x) = (sRight (win d E)).sub x := by
  rw [speaker, Sb.tensor_top]
  change Mor.push _ (x.incl ▷ₐ _).range = (x.incl ▷ₛ _).range
  rw [← Mor.range_seq,
    ← winComp_nat (hx.sub x) (killed_win ..) hx (killed_win ..),
    Mor.range_seq, (isIso_winComp_win_right (hx.sub x) E).epic.range,
    Mor.push_top]

lemma speakerStar (hx : Killed d X) (E : FB C) (x : Sb X) :
    speaker d E x = (winComp d X _).pull ((sRight (win d E)).sub x) := by
  rw [← playStar hx, (isIso_winComp_win_right hx E).monic.pull_push]

lemma speaker_pull (hx : Killed d X) (hy : Killed d Y) (E : FB C)
    (f : Mor X Y) (y : Sb Y) :
    speaker d E (f.pull y) = (f ▷ₐ _).pull (speaker d E y) := by
  rw [speakerStar hx, speakerStar hy, (starLeft _).sub_pull]
  change Mor.pull _ ((f ▷ₛ _).pull _) = _
  rw [← Mor.seq_pull, winComp_nat hx (killed_win ..) hy (killed_win ..), Mor.seq_pull]

omit [Abel C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [WindowTensor C] [TauDepth C] in
lemma swap_nat {A B D E A' B' D' E' : C}
    (a : Mor A A') (b : Mor B B') (c : Mor D D') (e : Mor E E') :
    (swap ..).hom ≫ₐ (a ⋆ₐ c) ⋆ₐ (b ⋆ₐ e) =
      (a ⋆ₐ b) ⋆ₐ (c ⋆ₐ e) ≫ₐ (swap ..).hom :=
  (@tInterchange_nat _ StarTensor.alt _ _ _ _ _ _ _ _ a b c e).symm

lemma powersTest (f : Mor Z (X ⋆ₒ Y)) {E F G : C} (h : Mor G (E ⋆ₒ F))
    (x : Sb X) (y : Sb Y) (z : Sb Z) (ht : f.staram.rel x y z) :
    (f ⋆ₐ h ≫ₐ (swap ..).hom).staram.rel
      ((sRight E).sub x) ((sRight F).sub y) ((sRight G).sub z) := by
  rw [(starLeft _).sub_eq_ker_proj x, (starLeft _).sub_eq_ker_proj y, Mor.staram_rel]
  change (z.incl ▷ₛ G).range ≤ Mor.pull _ (Sb.fence (x.proj ▷ₛ E).ker (y.proj ▷ₛ F).ker)
  rw [← Mor.pull_bot, ← Mor.pull_bot, ← Sb.fence_pull, ← Mor.seq_pull,
    ← Mor.push_le_iff, ← Mor.range_seq, Mor.seq_assoc (f ⋆ₐ _),
    swap_nat, ← Mor.seq_assoc (f ⋆ₐ _), ← Mor.seq_assoc, ← sMap_seq (f),
    ← sMap_seq, Mor.staram_zero .. |>.mp ht]
  simp [sMap]

end

open scoped Ac
open Depths
universe u
variable {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {X Y Z : Aerial C}
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

variable {v : Viewport U}

namespace Cord

variable {a : X.Watt} {b : Y.Watt} {c : Z.Watt}
  (x : Cord v a) (y : Cord v b) (z : Cord v c)

/-- Pulse coordinate change to the star product. -/
def jack (i) : Mor (x.tgt i) (x.src i ⋆ₒ win (v.W i) (a.gain.bundle i)) :=
  (x.link i).inv ≫ₐ winComp (v.W i) _ _

lemma jackIso (i) : (x.jack i).IsIso :=
  (x.link i).inv_isIso.seq (isIso_winComp_win_right (x.killed i) _)

lemma jack_push (i) (p : Sb (x.src i)) :
    (x.jack i).push (x.pulse i p) = (sRight _).sub p := by
  rw [jack, pulse, ← Mor.seq_push, ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq,
    playStar (x.killed i)]

lemma jack_pull (i) (p : Sb (x.src i)) :
    (x.jack i).pull ((sRight _).sub p) = x.pulse i p := by
  rw [← jack_push, (x.jackIso _).monic.pull_push]

def Plugged (feed : a.gain.Feeds b.gain c.gain)
    (i) (f : Mor (z.src i) (x.src i ⋆ₒ y.src i)) (g : Mor (z.tgt i) (x.tgt i ⋆ₒ y.tgt i)) :=
  g ≫ₐ x.jack i ⋆ₐ y.jack i =
    z.jack i ≫ₐ f ⋆ₐ prefArrow (v.W i) (feed.feed i).hom ≫ₐ (swap ..).hom

variable {x y z}

lemma Plugged.rel {feed i f g} (h : x.Plugged y z feed i f g)
    {p : Sb (x.src i)} {q : Sb (y.src i)} {r : Sb (z.src i)}
    (hr : f.staram.rel p q r) :
    g.staram.rel (x.pulse i p) (y.pulse i q) (z.pulse i r) := by
  erw [← jack_pull x, ← jack_pull y, g.staram_compat _ h, jack_push]
  exact powersTest _ _ _ _ _ hr

end Cord

variable (v)
set_option backward.isDefEq.respectTransparency.types false in
lemma line_plugged (s : Aerial.Sends X Y Z) (a : X.Watt) (b : Y.Watt) (c : Z.Watt)
    (feed : a.gain.Feeds b.gain c.gain) (i) :
    (a.line v).Plugged (b.line v) (c.line v) feed i (prefArrow (v.W i) (s.send i))
      (prefArrow (v.W i) ((s.watt a b c feed).send i)) := by
  apply Join.amp _ _ _ _ (a.plug i).inv (b.plug i).inv (c.plug i).inv
  simp only [Aerial.Sends.watt, Aerial.Sends.boost, Mor.seq_assoc]
  erw [← tMap_seq, IsoA.hom_inv, IsoA.hom_inv, tMap_aid, Mor.seq_aid]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
