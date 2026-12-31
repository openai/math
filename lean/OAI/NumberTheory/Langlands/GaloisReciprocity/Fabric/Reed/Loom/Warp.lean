module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Mirror
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampAction
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.LossRad

/-!
# Vocabulary for envelopes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

abbrev tag (s : Side) (X : Shape c.sky) :=
  inflate c.q (s.form X.thick)

omit [Kit] [B.Valid] [House T] [c.Valid] in
theorem mass_tag (X : Shape c.sky) : (tag s X).mass = s.mass X.thick := by
  rw [tag,mass_inflate,Side.mass_form]

omit [Kit] [B.Valid] [House T] [c.Valid] in
theorem apart_tag (h : X.Apart Y) : (tag s X ⊓ tag s Y).mass = 0 := by
  rw [tag,tag,← inflate_inf,mass_inflate,← Side.form_inf, Side.mass_form,
    s.mass_eq_zero_iff]
  filter_upwards [h] with z hz
  rcases hz with e|e <;> simp [e]

abbrev dye (x : L.Cut X i) (w : NNReal) :=
  (L.r s).stamp w (L.facet s x)

abbrev answer (x : L.Cut X i) (t : ℝ) :=
  raw ((L.flash x).ge t)

theorem mono_answer (x : L.Cut X i) :
    Monotone (L.answer x) := fun _ _ h => (L.flash x).ge_antitone h

theorem dye_const (x : L.Cut X i) (w : NNReal) :
    (T.const (L.r s).y).mem (L.dye s x w) :=
  (L.r s).stamp_const _ (L.ready s x).woven

abbrev Marked (w : NNReal)
    (p : (duo T).pred (A.tapeWire w ⊗ₒ b.spark i))
    (u : (c.seat A).Ecut (b.r.tile i) w) :=
  Stroke c (L.r s).x w p u

variable {w : NNReal} {p : (duo T).pred (A.tapeWire w ⊗ₒ b.spark i)}
  {u : (c.seat A).Ecut (b.r.tile i) w}

theorem read_dye (x : L.Cut X i) (hw : s.mass X.thick < w) :
    L.Marked s w (L.dye s x w) ((L.deck s).read x w) :=
  L.stroke s x hw

omit [c.Valid] [Braced b] in
theorem mass_ink (A : T.Atlas) [Loft A] (b : MountOp S B.R) (w : NNReal) (i : Alphabet) :
    (duo T).mass (A.tapeWire w ⊗ₒ b.spark i) = w := by
  rw [WireSys.mass_tensor,mass_tape,mass_spark,mul_one]

variable {L s} in
theorem Marked.rank (h : L.Marked s w p u) : rk u = w - rk p := by
  rw [h.rk_eq,mass_ink]

theorem rk_dye (x : L.Cut X i) (hw : s.mass X.thick ≤ w) :
    rk (L.dye s x w) = w - (L.facet s x).colen := by
  have hw' : (tag s X).mass ≤ w := by rw [mass_tag]; exact hw
  rw [dye,(L.r s).stamped.rank hw' (L.fits s x),mass_spark,mul_one]

theorem swap_y : (L.r s.flip).y = (L.r s).x := by
  have h := L.ne s
  have k := (L.r s).ne
  revert h k
  cases (L.r s.flip).y <;> cases (L.r s).x <;> cases (L.r s).y <;> simp

theorem swap_x : (L.r s.flip).x = (L.r s).y := by rw [← swap_y, Side.flip_flip]

def inkOf (f : ∀ w : NNReal, (duo T).pred (A.tapeWire w ⊗ₒ b.spark i)) :
    (c.seat A).Ink (b.r.tile i) :=
  fun w => if hw : 0 ≤ w then paint c (L.r s).x ⟨w,hw⟩ (f _) else ⊥

set_option backward.isDefEq.respectTransparency.types false in
theorem inkOf_marked (f : ∀ w : NNReal, (duo T).pred (A.tapeWire w ⊗ₒ b.spark i))
    (hf : (T.const (L.r s).y).mem (f w)) :
    L.Marked s w (f w) (L.inkOf s f w) := by
  rw [inkOf]
  split
  · exact paint_stroke c (L.r s).ne hf
  · rename_i h
    exact False.elim (h w.prop)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
