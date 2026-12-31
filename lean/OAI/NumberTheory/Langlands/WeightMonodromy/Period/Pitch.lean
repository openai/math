module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Weighed
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Liquid
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Scaled

@[expose] public section

noncomputable section

/-!
# Period columns

The display column formed with a face action and a period matrix.
A pitch uses these on both sides, with input suffixes and panel
trimming.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Ink

open OpMat PageMatrix

variable {r : Run} {M : ℕ → Type} {R : Type} [Ring R] (z : Ink r M R)

def medium (b : Bool) : Liquid z.post b where
  A := r.Wash M b
  base := r.washOf M b
  ev := z.wash b
  compat := z.ofO b

def tan (b : Bool) : r.Dye b →+* (z.medium b).A := r.tint M b

theorem ev_tan (b : Bool) (x) : (z.medium b).ev (z.tan b x) = z.dye b x := rfl

theorem medium_prefix (x) :
    z.post.fringe * (z.medium false).ev x * z.post.fringe =
    z.post.fringe * (z.medium false).ev x := by
  have h := z.prefix_first x
  rw [mul_sub, mul_one] at h
  exact (sub_eq_zero.mp h).symm

def Honest (w : Window) : Prop := ∀ b, r.TrueDye w (z.dye b)

variable {b : Bool}

def tone : r.Pigment b →+* BoxMat r.C.d (z.medium b).A := (z.tan b).mapMatrix

theorem tone_eval (U : r.Pigment b) :
    (z.medium b).ev.mapMatrix (z.tone U) = (z.dye b).mapMatrix U := rfl

theorem plain_dye (U : r.Pigment b) :
    Plain z.post.proj ((z.dye b).mapMatrix U) :=
  Plain.mk fun _ _ => z.proj_dye ..

variable {z} in
theorem Honest.good {w} (h : z.Honest w) {U : r.Pigment b}
    (hu : r.UnitAt w U) : (z.medium b).Good (z.tone U) :=
  ⟨z.plain_dye _, (hu _ (h _)).1, (hu _ (h _)).2⟩

theorem tone_coeff (V : BoxMat r.C.d (r.P.sheet b).O) :
    z.tone (r.coeffDye b (fun _ => V)) = (z.medium b).dry.mapMatrix V := rfl

theorem tone_jump (k) :
    z.tone (r.coeffDye b (fun i => (r.P.sheet b).power (r.shift i k))) =
      (z.medium b).jump k := rfl

theorem tone_sail (h) : z.tone (r.sailDye b h) = (z.medium b).act (r.breeze M h) := rfl

theorem tone_proj (s) : z.tone (b := b) (proj s) = proj s := mapMatrix_proj ..

theorem tone_smul (x) (U : r.Pigment b) :
    z.tone (x • U) = z.tan b x • z.tone U := by
  ext i j
  exact map_mul (z.tan b) x (U i j)

def line (g : r.Face M) (U : r.Pigment b) : Matrix r.C.Ax Unit R :=
  (z.medium b).stroke (z.tone U * (z.medium b).act g)

variable (g : r.Face M) (U V : r.Pigment b)

theorem line_eq :
    z.line g U =
      onRow ((z.dye b).mapMatrix U) * (z.medium b).stroke ((z.medium b).act g) := by
  rw [line, Liquid.stroke_mul, tone_eval]

theorem line_zero : z.line g (0 : r.Pigment b) = 0 := by simp [z.line_eq]

theorem line_proj (s) :
    z.line g (proj s * U) = pane s (1 : R) * z.line g U := by
  rw [line_eq, line_eq, map_mul, mapMatrix_proj, map_mul, Matrix.mul_assoc, pane_one]

theorem line_sum {I : Type*} (s : Finset I) (f : I → r.Pigment b) :
    z.line g (∑ i ∈ s, f i) = ∑ i ∈ s, z.line g (f i) := by
  simp only [line_eq, map_sum, Matrix.sum_mul]

theorem line_smul (c : r.Dye b) :
    z.line g (c • U) = z.line g U * knob (z.dye b c) := by
  rw [line, tone_smul, smul_mul_assoc, Liquid.stroke_smul, ev_tan]
  rfl

variable {z U V} in
theorem Honest.match_line {w} (h : z.Honest w) (he : r.EqAt w U V) :
    z.line g U = z.line g V := by
  rw [line_eq, line_eq, he _ (h _)]

theorem line_sail (h) :
    z.line g (U * r.sailDye b h) = z.line (r.breeze M h * g) U := by
  rw [line, line, map_mul, tone_sail, Liquid.act_mul, Matrix.mul_assoc]

/-- Hermite correction terms land entirely in the first ND strip.
In that strip, after trimming, one can insert a suffix on input. -/
theorem line_suffix {W : r.Pigment false} (h : proj r.P.first.co * W = 0) :
    z.post.panel r.initialCrop false * z.line g W * knob z.post.fringe =
      z.post.panel r.initialCrop false * z.line g W := by
  rw [Postal.panel_initial, ite_eq_right (by decide), Matrix.add_mul, ← line_proj, h,
    line_zero, zero_add]
  exact suffix_pane_flat _ z.medium_prefix _ _

variable (P : ∀ b, r.Pigment b)

/-- Trimmed column. -/
def pitch (c : r.Crop) (k : r.C.Tags) : Matrix r.C.Out Unit R :=
  z.post.crop c * r.C.stack (fun b => z.line g (P b) * knob (z.post.cap k b))

theorem pitch_part (c k b) :
    prj (R := R) (r.C.out b) * z.pitch g P c k =
    z.post.panel c b * z.line g (P b) * knob (z.post.cap k b) := by
  rw [pitch, Postal.crop_mul, Canvas.prj_stack, Matrix.mul_assoc]

theorem crop_pitch (k) :
    z.post.crop r.coCrop * z.pitch g P r.initialCrop k =
      z.pitch g P r.coCrop k := by
  rw [pitch, ← Matrix.mul_assoc, Postal.crop_co_initial]
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Ink

/-!
# Feeding recipe probes

First stamp gate applies the marker-dependent representation matrix
and a tag-specific digit operation; last stamp gate trims. This lets
us make recipes whose columns have given pitches.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open OpMat PageMatrix

variable {r : Run} {M : ℕ → Type}

namespace Run

abbrev Mute (r : Run) (M : ℕ → Type) := r.C.Tags → Bool → r.Dab M

def feed (g : r.Face M) (m : r.Mute M) (c : r.Crop) : Harness r M where
  f := Matrix.of fun ((b,i),k) j =>
    if k = j then
      let a := r.kit.coef b (r.acting b g i.2 i.1)
      (r.kit.dye false false a).mul (m k b)
    else 0
  h := c.stamps M

variable (r M)

def allCrop : r.Crop := r.rowsCrop (fun _ => Finset.univ)

def slits : r.Mute M :=
  fun k b =>
    if b then (if r.c.rank then 1 else 0)
    else r.kit.high false (fun i => r.cut i k)

def hermMute : r.Mute M :=
  fun k b => if k = 0 then r.slits M 0 b else 1

variable {r M}

def ferryFeed (g : r.Face M) : Harness r M := feed g (r.slits M) r.initialCrop

def hermFeed (g : r.Face M) : Harness r M := feed g (r.hermMute M) r.initialCrop

def finishFeed (g : r.Face M) : Harness r M := feed g (r.slits M) r.allCrop

end Run

variable {R : Type} [Ring R]

namespace Postal

variable (p : Postal r.kit M R)

theorem panel_all (b) : p.panel r.allCrop b = 1 := by
  rw [Run.allCrop, panel_rows, pane_univ, map_one]

theorem slits (k b) : p.ev (r.slits M k b) = p.cap k b := by
  rw [Run.slits, cap]
  split
  · split
    · exact p.ev_one _
    · rw [map_zero]
  · rfl

theorem hermMute_zero (b) : p.ev (r.hermMute M 0 b) = p.cap 0 b := by
  rw [Run.hermMute, ite_eq_left rfl, slits]

theorem hermMute_ne_zero {k} (h : k ≠ 0) (b) : p.ev (r.hermMute M k b) = 1 := by
  rw [Run.hermMute, ite_eq_right h, p.ev_one]

end Postal

namespace Ink

variable (z : Ink r M R) (g : r.Face M) (m : r.Mute M) (c : r.Crop)
    (G : r.Palette) (k : r.C.Tags) (b : Bool)

private theorem f_apply (i j) :
    (Run.feed g m c).f.map z.post.ev ((b,i),j) k =
    if j = k then (z.wash b).mapMatrix ((r.washOf M b).mapMatrix (r.acting b g)) i.2 i.1 *
      z.post.ev (m k b)
    else 0 := by
  simp only [Matrix.map_apply, Run.feed, Matrix.of_apply]
  split
  · next h =>
      subst j
      rw [Postal.ev_mul, Postal.ev_dye, ← Postal.coeff_apply, ← z.ofO]
      rfl
  · rw [map_zero]

theorem feed_part :
    prj (R := R) (r.C.out b) * (z.gate (Run.feed g m c) G * r.C.button k) =
    z.post.panel c b * z.line g (G b k) * knob (z.post.ev (m k b)) := by
  have h : (Run.feed g m c).h.map z.post.ev = z.post.crop c := z.post.crop_stamps _
  rw [gate, Canvas.recipe, h, Matrix.mul_assoc (z.post.crop _),
    Matrix.mul_assoc (z.post.crop _), Postal.crop_mul, Matrix.mul_assoc (z.post.panel c b)]
  congr 1
  rw [line, Liquid.stroke, map_mul, tone_eval]
  ext ⟨d,i⟩ u
  rw [prj_mul, Matrix.submatrix_apply, Canvas.out_apply, Canvas.mul_button,
    mul_sc_apply, flat_apply]
  rw [Canvas.varnish_mul_apply, Matrix.mul_apply]
  simp only [f_apply, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul, mul_assoc]
  rfl

theorem ferry (U : ∀ b, r.Pigment b) :
    z.gate (Run.ferryFeed g) (fun b _ => U b) * r.C.button k =
    z.pitch g U r.initialCrop k := by
  apply r.C.out_ext
  intro b
  rw [Run.ferryFeed, feed_part, Postal.slits, pitch_part]

theorem finish_part :
    prj (R := R) (r.C.out b) * (z.gate (Run.finishFeed g) G * r.C.button k) =
    z.line g (G b k) * knob (z.post.cap k b) := by
  rw [Run.finishFeed, feed_part, Postal.slits, Postal.panel_all, Matrix.one_mul]

theorem herm_zero :
    prj (R := R) (r.C.out b) * (z.gate (Run.hermFeed g) G * r.C.button 0) =
    z.post.panel r.initialCrop b * z.line g (G b 0) * knob (z.post.cap 0 b) := by
  rw [Run.hermFeed, feed_part, Postal.hermMute_zero]

theorem herm_high (hk : k ≠ 0) :
    prj (R := R) (r.C.out b) * (z.gate (Run.hermFeed g) G * r.C.button k) =
    z.post.panel r.initialCrop b * z.line g (G b k) := by
  rw [Run.hermFeed, feed_part, Postal.hermMute_ne_zero _ hk, map_one, Matrix.mul_one]

end Ink

end OAI.NumberTheory.Langlands.WeightMonodromy.Period

/-!
# Source refrain

For Hermite and for final probes, the recipe output column on the
source input is the corresponding pitch. This is the first use of
the pen identities.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open PageMatrix OpMat

variable {r : Run} {M : ℕ → Type} {R : Type} [Ring R]

namespace Ink

variable (z : Ink r M R) (P : Pens r)

theorem echo_mix (s : P.H) :
    z.echo (P.u s) =
    ∑ k : r.C.Tags, r.C.button k * knob (z.dye false (P.dye s ^ k.val)) := by
  ext j i
  simp only [echo_apply, Matrix.sum_apply, mul_sc_apply, Canvas.button_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, map_pow (z.dye _)]
  rfl

private def note (g : r.Face M) (s : P.H) (b : Bool) (k : r.C.Tags) :
    Matrix r.C.Ax Unit R :=
  (prj (R := R) (r.C.out b) * (z.gate (Run.hermFeed g) (P.h s) * r.C.button k)) *
    knob (z.dye false (P.dye s ^ k.val))

private theorem note_sum (g : r.Face M) (s : P.H) (b : Bool) :
    prj (R := R) (r.C.out b) * (z.gate (Run.hermFeed g) (P.h s) * z.echo (P.u s)) =
    ∑ k : r.C.Tags, z.note P g s b k := by
  rw [z.echo_mix P]
  simp only [Matrix.mul_sum, note, Matrix.mul_assoc]

variable {P} (h : P.Valid)
include h

private theorem note_first (g : r.Face M) (s : P.H) (k) :
    z.note P g s false k =
    z.post.panel r.initialCrop false * z.line g (P.dye s ^ k.val • P.h s false k) *
      knob (z.post.cap 0 false) := by
  rw [note]
  by_cases hk : k = 0
  · subst k
    rw [herm_zero, Fin.val_zero, pow_zero, one_smul, map_one, map_one, Matrix.mul_one]
  · rw [herm_high _ _ _ _ _ hk, Matrix.mul_assoc, ← line_smul, Postal.cap_zero]
    exact (z.line_suffix g (by rw [mul_smul_comm, h.h_high _ _ hk, smul_zero])).symm

private theorem note_second (g : r.Face M) (s : P.H) :
    (∑ k, z.note P g s true k) =
    z.post.panel r.initialCrop true * z.line g (P.h s true 0) *
      knob (z.post.cap 0 true) := by
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [note, herm_zero, Fin.val_zero, pow_zero, map_one, map_one, Matrix.mul_one]
  · intro k _ hk
    rw [note, herm_high _ _ _ _ _ hk, h.h_zero _ _ hk, line_zero,
      Matrix.mul_zero, Matrix.zero_mul]

theorem herm_source (hz : z.Honest .first) (g : r.Face M) (s : P.H) :
    z.gate (Run.hermFeed g) (P.h s) * z.echo (P.u s) =
    z.pitch (r.breeze M (P.hSail s) * g) P.U r.initialCrop 0 := by
  apply r.C.out_ext
  intro b
  rw [note_sum, pitch_part, ← line_sail]
  cases b with
  | false =>
    rw [← Honest.match_line _ hz (h.h_first s), line_sum, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => z.note_first h ..
  | true =>
    rw [note_second _ h, Honest.match_line _ hz (h.h_second s),
      Matrix.mul_assoc (proj _), line_proj,
      Postal.panel_initial, ite_eq_left rfl, add_zero]
    rw [← Matrix.mul_assoc (pane _ _), pane_mul, Finset.inter_self, one_mul]

theorem finish_source (hz : z.Honest .second) (g : r.Face M) (k) (s : P.F k) :
    z.gate (Run.finishFeed g) (P.f k s) * r.C.button k =
    z.pitch (r.breeze M (P.fSail k s) * g) P.U r.coCrop k := by
  apply r.C.out_ext
  intro b
  rw [pitch_part, Postal.panel_co, finish_part, Honest.match_line _ hz (h.f_source k s b),
    Matrix.mul_assoc (proj _), line_proj, line_sail]

end Ink

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
