module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Encore
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Playbill
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Duet
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Chamber to Table Precursor

Selection, local opposition and return are abstracted into `Encore`.
Yield table laws on the baked slots.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Frame U}
open Table

namespace Choir

variable {ι : Type} [Fintype ι] (z : Choir m s ι)

variable [DecidableEq ι]

lemma interact {j} (hc : s.Center j) (X : Crumb) {W : Window} (hw : W.p ∈ z.S) (l : ℤ)
    {k r : ι} (ne : k ≠ r) (w : ι → m.R) (one : w k = 1)
    (code : w r = z.c W.p l) :
    ∃ v : (z.wet j X W).b.Line k, v.Lifts w ∧
      (z.wet j X W).b.PairLower (v.endpoint (z.wRow j X W (fun _ => l)))
        ((z.wet j X W).b.col r (z.wKick j X W)) 0 := by
  refine (z.wet j X W).b.duet k r ne _ _ (fun i => Channel.broad.cost (s i)) z.error w one ?_ ?_

  · filter_upwards [z.valid] with i v using ⟨v.bound,v.mass⟩
  · have p : ∀ᶠ i in U.f, logPrime W.p ≤ (s i).M := by growth [s.huge]
    have b : ∀ᶠ i in U.f, |(l:ℝ)| ≤ (s i).M := by growth [s.huge]
    filter_upwards [p,b,z.page_mid hc X,z.valid] with i low ba mid v
    obtain ⟨x,e,f⟩ := v.play.interact W.p hw low mid l ba
    exact ⟨x,e.trans code.symm, fun a => f _ ((z.ap_sound j hw X i).attested a)⟩

end Choir


variable [Gr.VelocityKit]
variable {k : ℕ} {z : Choir m s (Pen k)}

namespace Gala
variable {j : I → ℕ} {b : I → Bins} (a : Gala z j b)

abbrev preview : Precursor z.terrain a.t (z.rig (fun _ => Unit)) where
  d i := {
    pane := (z.dry j i.box).pane
    V := (a.dry i.broad).voice
    u := fun _ => z.dRow j i.box
    q := z.dKick j i.box }
  w i W := {
    pane := (z.wet j i.box (scopeWin W)).pane
    V := (a.wet (live z W) i.broad).voice
    u := fun l => z.wRow j i.box (scopeWin W) (fun _ => l)
    q := z.wKick j i.box (scopeWin W) }

lemma preview_dry (d : a.Dry) (i) : (a.preview.d i).Dry m.d :=
  ⟨d.tuned _,d.hidden _,d.row _ _,d.col _ _⟩

lemma preview_wet (d : a.Wet) (i W) : (a.preview.w i W).Wet m.d (z.c W.p) z.terrain.N := by
  refine ⟨d.tuned _ _, fun l => d.row _ _ _ l, a.wet_ok _ _ _,
    fun l => d.cycle _ _ _ l, fun l x h => ?_⟩
  exact z.interact a.center _ (live z W) l (by simp) _
    (by cases h <;> simp [Table.mark, wav, nib])
    (by cases h <;> simp [Table.mark, wav, nib])


variable (g : z.Auto)

omit [Gr.VelocityKit] in
private lemma letter_eq {x y : Letter z.terrain a.t}
    (h : ∀ i, x.g i = y.g i) (k : ∀ i W l, x.l i W l = y.l i W l) : x = y := by
  have hd := funext h
  have hw := funext fun i => funext fun W => funext (k i W)
  cases x; cases y; simp only at hd hw; cases hd; cases hw; rfl

lemma preview_row (t) :
    a.preview.row g t = a.letter (z.shift g (z.aria .z .low)) t := by
  apply a.letter_eq
  · intro i
    exact congrArg
      (fun D => ((a.dry i.broad).voice.out ((z.dry j i.box).b.move g D)).ge t)
      (z.d_row .z _ _)
  · intro i W l
    exact congrArg
      (fun D => ((a.wet (live z W) i.broad).voice.out
        ((z.wet j i.box (scopeWin W)).b.move g D)).ge t)
      (z.w_row .z _ _ _ l)

lemma preview_col (t) :
    a.preview.col g t = a.still (z.shift g (z.aria .u .high)) t := by
  apply a.letter_eq
  · intro i
    exact congrArg
      (fun D => ((a.dry i.broad).voice.out ((z.dry j i.box).b.move g D)).ge t)
      (z.d_col .u _ _)
  · intro i W _
    exact congrArg
      (fun D => ((a.wet (live z W) i.broad).voice.out
        ((z.wet j i.box (scopeWin W)).b.move g D)).ge t)
      (z.w_col .u _ _ _)


lemma preview_laws (d : a.Dry) (w : a.Wet) : a.preview.Laws m.d z.c where
  dry := a.preview_dry d
  wet := a.preview_wet w
  backed h hp t := a.backed h hp t
  row_bill g t := by rw [a.preview_row]; exact a.bill (z.shift_sung _ a.center _ _) _
  col_bill g t := by rw [a.preview_col]; exact a.still_bill (z.shift_sung _ a.center _ _) _
  row_travels g t := by rw [a.preview_row]; exact a.travels (z.shift_sung _ a.center _ _) _
  col_travels g t := by rw [a.preview_col]; exact a.still_travels (z.shift_sung _ a.center _ _) _
  currents g t := by rw [a.preview_row]; exact a.currents (z.shift_sung _ a.center _ _) _
  moves g t := by rw [a.preview_row]; exact a.moves (z.shift_sung _ a.center _ _) _

lemma loads (d : a.Dry) (w : a.Wet) : Loads z.terrain m.d z.c k :=
  ⟨_,_,_,_,a.valid,
    (show 2 * (crumb/2) ≤ crumb by linarith),
    a.good.tape,a.good.mult,_,_,_,a.preview,a.preview_laws d w⟩

end Gala

theorem concert (h : Encore) : Concert Bake := by
  intro I U E _ _ m s f v bake
  refine ⟨f.terrain,rfl,rfl, fun r => ?_⟩
  let k := max r (2*f.n)
  let z : Choir m s (Pen k) := ⟨f,v⟩
  have size : k ≤ Fintype.card (Pen k) := by
    simpa using Fintype.card_le_of_injective (Pen.w (k := k)) (by intro i j e; cases e; rfl)
  obtain ⟨j,b,a,d,w⟩ := h z ((le_max_right ..).trans size) bake
  exact ⟨k,le_max_left ..,a.loads d w⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

