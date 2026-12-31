module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Terrace.Window

/-!
# Reindex and passive motion in windows
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender Filter Topology Glaze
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

def rotate (e : w.Iso v) (E) : IsoA (P.rack.rawRoom w E) (P.rack.rawRoom v E) :=
  (e.coh P.rack.rawSlot).tensor (.refl _)

def pass (w : Ctx Noise) (f : Mor E F) : Mor (P.rack.rawRoom w E) (P.rack.rawRoom w F) :=
  w.eval P.rack.rawSlot ◁ₐ P.rack.rawAmp.map f

lemma thread_pass (w : Ctx Noise) (f : Mor E F) :
    (P.emblazon w E).thread (P.emblazon w F) (fun j => w.eval (P.S j).rack.slot ◁ₐ f) =
      P.pass w f := by
  have h := Tray.map_tensor (P.clay w) (P.enamel E) (P.clay w) (P.enamel F)
    (fun _ => aid _) (fun _ => f)
  rw [Tray.aid_eq, P.thread_amp] at h
  exact h

lemma see_rotate (e : w.Iso v) (b : Book g w.pos m)
    {T : Rule m (coins L w ⊗ₒ E)} (ht : L.Formula T) :
    P.see v E (b.reindex e.equiv.toEmbedding)
      (Rule.push ((e.coh (fun _ => L.B.coin)).hom ▷ₐ E) T) =
    (P.rotate e E).hom.push (P.see w E b T) := by
  have h : (P.emblazon w E).thread (P.emblazon v E)
      (fun j => (e.coh (P.S j).rack.slot).hom ▷ₐ E) = (P.rotate e E).hom := by
    have h := Tray.map_tensor (P.clay w) (P.enamel E) (P.clay v) (P.enamel E)
      (fun j => (e.coh (P.S j).rack.slot).hom) (fun _ => aid _)
    rw [Tray.aid_eq, P.thread_coh] at h
    exact h
  rw [see, see, ← h, ← Tray.push]
  apply Tray.congr
  filter_upwards [P.sees b] with j hj
  exact ((Pack.route (fun _ => Q.chairPack (P.S j).single) e).amp E).read hj ht

lemma see_sortLo (b : Book g w.pos m) (f : Mor E F)
    {T : Rule m (coins L w ⊗ₒ E)} {T' : Rule m (coins L w ⊗ₒ F)}
    (ht : L.Formula T) (ht' : L.Formula T') :
    P.see w E b (Rule.sortLo (_ ◁ₐ f) T T') =
    low (P.pass w f) (P.see w E b T) (P.see w F b T') := by
  rw [low, see, see, see, ← P.thread_pass, ← Tray.pull, ← Tray.inf]
  apply Tray.congr
  filter_upwards [P.sees b] with j hj
  exact (((P.S j).slotPack w).amp_slides f).sortLo hj ht ht'

lemma see_sortHi (b : Book g w.pos m) (f : Mor E F)
    {T : Rule m (coins L w ⊗ₒ E)} {T' : Rule m (coins L w ⊗ₒ F)}
    (ht : L.Formula T) (ht' : L.Formula T') :
    P.see w F b (Rule.sortHi (_ ◁ₐ f) T T') =
    high (P.pass w f) (P.see w E b T) (P.see w F b T') := by
  rw [high, see, see, see, ← P.thread_pass, ← Tray.push, ← Tray.sup]
  apply Tray.congr
  filter_upwards [P.sees b] with j hj
  exact (((P.S j).slotPack w).amp_slides f).sortHi hj ht ht'

lemma see_push (b : Book g w.pos m) (f : Mor E F)
    {T : Rule m (coins L w ⊗ₒ E)} (ht : L.Formula T) :
    P.see w F b (Rule.push (_ ◁ₐ f) T) = (P.pass w f).push (P.see w E b T) := by
  rw [see, see, ← P.thread_pass, ← Tray.push]
  apply Tray.congr
  filter_upwards [P.sees b] with j hj
  exact (((P.S j).slotPack w).amp_slides f).push hj ht

lemma paint_range (f : Mor E F) :
    (P.enamel F).paint (fun _ => f.range) = (P.rack.rawAmp.map f).range := by
  have h := Tray.push (P.enamel E) (P.enamel F) (fun _ => f) (fun _ => ⊤)
  simpa only [Mor.push_top, Tray.top, thread_amp] using h

lemma paint_fixed (s : Sb E) :
    (P.enamel E).paint (fun _ => s) = P.rack.rawAmp.toAF.sub s := by
  have h := P.paint_range s.incl
  rw [Sb.range_incl] at h
  exact h

lemma see_amp (b : Book g w.pos m) (s : Sb E)
    {T : Rule m (coins L w)} (ht : L.Formula T) :
    P.see w E b (Rule.amplify T s) =
      (P.seeSlots w b T).tensor (P.rack.rawAmp.toAF.sub s) := by
  rw [see, seeSlots, ← P.paint_fixed, ← Tray.paint_tensor]
  apply Tray.congr
  filter_upwards [P.sees b] with j hj
  exact ((P.S j).slotPack w).read_amplify hj ht s

end Terrace
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
