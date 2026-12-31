module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Duel
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectSwap
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PadRect
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Active.ActiveMore

/-!
# Reading wires after active line changes

If we can get from one passive kernel to another by an active iso
in one side, _then_ the other, with a passive kernel halfway, we can
transform coefficients in an MS-style passive way: after two openings,
the independent **passive** slot isos literally carry the old padded
kernel to the new one. The openings can be any, in particular simultaneous
ones (see below).
-/

@[expose] public noncomputable section



namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open CategoryTheory.Langlands

open scoped Ac

set_option autoImplicit false

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Abel E]
  {F : AF S E} (A : Active F)
  {X X' Y Y' : S}

def ReadsLeft (a : IsoA (F X) (F X')) (p : Sb (X ⊗ₒ Y)) (q : Sb (X' ⊗ₒ Y)) :=
  (A.wr a.hom Y).push (F.sub p) = F.sub q

def ReadsRight (b : IsoA (F Y) (F Y')) (q : Sb (X ⊗ₒ Y)) (r : Sb (X ⊗ₒ Y')) :=
  (A.wl X b.hom).push (F.sub q) = F.sub r

omit [Abel S] in
/-- The passive left-slot iso: braid to put the battery on the left. -/
def flipReader {B : S} (f : IsoA (X ⊗ₒ B) (X' ⊗ₒ B)) :
    IsoA (B ⊗ₒ X) (B ⊗ₒ X') :=
  (tBraid ..).trans (f.trans (tBraid ..))

variable {A}
  {a : IsoA (F X) (F X')} {b : IsoA (F Y) (F Y')}
  (ex : F.Exact) (faith : F.Faithful)
  {B C : S} (u : IsoA (F (tUnit S)) (F B)) (v : IsoA (F (tUnit S)) (F C))
include ex

lemma ReadsLeft.swap {p q} (h : ReadsLeft A a p q) :
    ReadsRight A a ((tBraid X Y).hom.push p) ((tBraid X' Y).hom.push q) := by
  unfold ReadsRight
  rw [ex.sub_push, ex.sub_push, ← h, ← Mor.seq_push, ← Mor.seq_push, A.wr_braid]

include faith

lemma ReadsRight.opening {p : Sb (X ⊗ₒ Y)} {q}
    (h : ReadsRight A b p q)
    {g : IsoA (Y ⊗ₒ C) (Y' ⊗ₒ C)}
    (hg : F.map g.hom = A.openR v b.hom) :
    (X ◁ₐ g.hom).push (padR C p) = padR C q := by
  apply faith.sub_injective
  have slot : F.map (X ◁ₐ g.hom) = A.wl X (A.openR v b.hom) := by
    rw [← hg, A.wl_passive]
  unfold ReadsRight at h
  simp only [padR, ex.sub_push, pushed_battery A v ex, F.map_seq, slot, ← h, ← Mor.seq_push]
  rw [Mor.seq_assoc, ← open_slot]
  simp [Active.openR]

variable [TensorExact S]
lemma ReadsLeft.opening {p : Sb (X ⊗ₒ Y)} {q}
    (h : ReadsLeft A a p q)
    {f : IsoA (X ⊗ₒ B) (X' ⊗ₒ B)}
    (hf : F.map f.hom = A.openR u a.hom) :
    ((flipReader f).hom ▷ₐ Y).push (padL B p) = padL B q := by
  have t := (h.swap ex).opening ex faith u hf
  rw [right_swap, right_swap] at t
  suffices m : (tBraid ..).hom.push (((flipReader f).hom ▷ₐ Y).push (padL B p)) =
      (tBraid ..).hom.push (padL B q) by
    have m' := congrArg (tBraid ..).hom.push m
    rwa [← Mor.seq_push, ← Mor.seq_push (tBraid ..).hom, tSymmetry, Mor.aid_push, Mor.aid_push] at m'
  rw [braid_push_push]
  have z := congrArg (Y ◁ₐ (tBraid X' B).hom).push t
  simpa [flipReader, ← Mor.seq_push, ← tMap_seq, tSymmetry] using z

theorem read_open {p : Sb (X ⊗ₒ Y)} {q r}
    (l : ReadsLeft A a p q) (k : ReadsRight A b q r)
    {f : IsoA (X ⊗ₒ B) (X' ⊗ₒ B)}
    {g : IsoA (Y ⊗ₒ C) (Y' ⊗ₒ C)}
    (hf : F.map f.hom = A.openR u a.hom)
    (hg : F.map g.hom = A.openR v b.hom) :
    ((flipReader f).hom ⊗ₐ g.hom).push (padR C (padL B p)) = padR C (padL B r) := by
  have i := congrArg (padR C) (l.opening ex faith u hf)
  have j := congrArg (padL B) (k.opening ex faith v hg)
  rw [padR_push, tMap_aid] at i
  rw [padL_push, tMap_aid, ← pad_comm, ← pad_comm, ← i,
      ← Mor.seq_push, ← tMap_seq, Mor.aid_seq, Mor.seq_aid] at j
  exact j

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
