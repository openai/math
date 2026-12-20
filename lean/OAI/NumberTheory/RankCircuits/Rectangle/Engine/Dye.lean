/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Fair

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) {p : HPrime}
open Filter
variable {o : Obs z.G} {x y : z.Bit o}

/-- Germ vector representative. -/
abbrev Dye (p) (o) := ∀ ω : z.Sample p o, z.yarn ω.cell

/-- Color of representative on hot wire. -/
def dyeHot (p) (x : z.Bit o) : z.Dye p o := fun ω => ω.color x

variable {z} {K L : z.soil p} {a b c : z.Dye p o}

def _root_.OAI.NumberTheory.RankCircuits.Square.Params.Rod.paint (r : z.Pen p) (a : z.Dye p o) : z.Dye p o :=
  fun ω => r.hit (a ω)

/-- Membership color semantics. -/
def Hue (a : z.Dye p o) (L : z.soil p) := ∀ᶠ ω in z.germ p o, a ω ∈ₗ L

lemma Hue.mono (h : Hue a K) (l : K ≤ L) : Hue a L :=
  Filter.Eventually.mono h (fun _ m => m.mono l)

lemma Hue.add (h : Hue a K) (k : Hue b K) : Hue (a+b) K :=
  Filter.Eventually.mono (Filter.Eventually.and h k) (fun _ m => m.1.add m.2)
lemma Hue.sub (h : Hue a K) (k : Hue b K) : Hue (a-b) K :=
  Filter.Eventually.mono (Filter.Eventually.and h k) (fun _ m => m.1.sub m.2)

lemma hue_zero : Hue (0 : z.Dye p o) K := Eventually.of_forall (fun _ => Land.holds_zero)

lemma hue_inf : Hue a (K ⊓ L) ↔ Hue a K ∧ Hue a L := by simp [Hue,eventually_and]

lemma hue_pull (r : z.Pen p) : Hue a (r.pull L) ↔ Hue (r.paint a) L := by
  simp [Hue,Rod.paint]

/-- Agreement of colors modulo land. -/
def Tint (K : z.soil p) (a b : z.Dye p o) := Hue (a-b) K

lemma Tint.mono (h : Tint K a b) (l : K ≤ L) : Tint L a b := Hue.mono h l

lemma tint_zero : Tint K a 0 ↔ Hue a K := by rw [Tint,sub_zero]

lemma tint_refl : Tint K a a := by rw [Tint,sub_self]; exact hue_zero

lemma Tint.symm (h : Tint K a b) : Tint K b a := by
  simpa [Tint] using hue_zero.sub h

lemma Tint.trans (h : Tint K a b) (g : Tint K b c) : Tint K a c := by
  simpa [Tint] using Hue.add h g

lemma Tint.iff (h : Tint K a b) : Hue a K ↔ Hue b K :=
  tint_zero.symm.trans ((Iff.intro h.symm.trans h.trans).trans tint_zero)

lemma Tint.iff_right (h : Tint K a b) (c) : Tint K c a ↔ Tint K c b :=
  ⟨fun t => t.trans h,fun t => t.trans h.symm⟩

lemma Tint.add {d} (h : Tint K a b) (g : Tint K c d) : Tint K (a+c) (b+d) := by
  rw [Tint,add_sub_add_comm]; exact Hue.add h g

lemma Tint.sub {d} (h : Tint K a b) (g : Tint K c d) : Tint K (a-c) (b-d) := by
  rw [Tint,sub_sub_sub_comm]; exact Hue.sub h g

section
open Rod
variable (r t : z.Pen p)

section
lemma _root_.OAI.NumberTheory.RankCircuits.Square.Params.Rod.paint_zero : r.paint (0 : z.Dye p o) = 0 := funext (fun _ => r.hit_zero)
lemma _root_.OAI.NumberTheory.RankCircuits.Square.Params.Rod.paint_add (a b : z.Dye p o) : r.paint (a+b) = r.paint a + r.paint b :=
  funext (fun _ => r.hit_add ..)

variable (a b)
lemma _root_.OAI.NumberTheory.RankCircuits.Square.Params.Rod.paint_sub : r.paint (a-b) = r.paint a - r.paint b :=
  funext (fun _ => r.hit_sub ..)
lemma _root_.OAI.NumberTheory.RankCircuits.Square.Params.Rod.comp_paint : (t.comp r).paint a = t.paint (r.paint a) :=
  funext (fun _ => r.comp_hit ..)
lemma _root_.OAI.NumberTheory.RankCircuits.Square.Params.Rod.id_paint : id.paint a = a := funext (fun _ => id_hit ..)
lemma _root_.OAI.NumberTheory.RankCircuits.Square.Params.Rod.zero_paint : (0 : z.Pen p).paint a = 0 := funext (fun _ => zero_hit ..)
lemma _root_.OAI.NumberTheory.RankCircuits.Square.Params.Rod.add_paint : (r+t).paint a = r.paint a + t.paint a := funext (fun _ => r.add_hit ..)
lemma _root_.OAI.NumberTheory.RankCircuits.Square.Params.Rod.sub_paint : (r-t).paint a = r.paint a - t.paint a := funext (fun _ => r.sub_hit ..)
end

variable {r}
lemma _root_.OAI.NumberTheory.RankCircuits.Square.Params.Rod.Sends.hue (h : r.Sends K L) (m : Hue a K) : Hue (r.paint a) L :=
  (hue_pull _).mp (m.mono h.pull)

lemma _root_.OAI.NumberTheory.RankCircuits.Square.Params.Rod.Sends.tint (h : r.Sends K L) (e : Tint K a b) : Tint L (r.paint a) (r.paint b) := by
  rw [Tint, ← paint_sub]; exact h.hue e

end

variable (z) [Fair z]
lemma dyeHot_truth (hp : z.Has p) (h : z.sea ≤ L) (m : x ∈ₕ z.master p) :
    x ∈ₕ z.hot L ↔ Hue (z.dyeHot p x) L := z.color_iff hp h m

lemma dyeHot_member (hp : z.Has p) (h : z.sea ≤ L) (m : x ∈ₕ z.hot L) :
    Hue (z.dyeHot p x) L := (z.dyeHot_truth hp h (z.hot_le _ m)).mp m

lemma dyeHot_zero (hp : z.Has p) : Tint z.sea (z.dyeHot p (0 : z.Bit o)) 0 :=
  tint_zero.mpr (z.color_zero hp)

lemma dyeHot_sub (hp : z.Has p) (m : x ∈ₕ z.master p) (n : y ∈ₕ z.master p) :
    Tint z.sea (z.dyeHot p (x-y)) (z.dyeHot p x - z.dyeHot p y) := z.color_sub hp m n

lemma dyeHot_add (hp : z.Has p) (m : x ∈ₕ z.master p) (n : y ∈ₕ z.master p) :
    Tint z.sea (z.dyeHot p (x+y)) (z.dyeHot p x + z.dyeHot p y) := z.color_add hp m n

lemma dyeHot_tint (hp : z.Has p) (h : z.sea ≤ L) (m : x ∈ₕ z.master p) (n : y ∈ₕ z.master p) :
    Tint L (z.dyeHot p x) (z.dyeHot p y) ↔ x-y ∈ₕ z.hot L :=
  (((z.dyeHot_sub hp m n).mono h).iff.symm).trans (z.dyeHot_truth hp h (Zone.sub_mem _ m n)).symm

end Boat
end OAI.NumberTheory.RankCircuits.Square
