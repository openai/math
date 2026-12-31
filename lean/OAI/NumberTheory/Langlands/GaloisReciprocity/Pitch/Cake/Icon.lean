module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Patch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.ExactAPI

/-!
# Cake icon criterion

Emit an icon in the sense of the forward delivery interface, by using a script.
Velocity directions (and their final playback) are supplied at all sites, with
visibility via patching. Travels and bills carry over.

Validity of the Ferry here (for this final tape) is a separate translation fact.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections Fwd.Delivery
open scoped Ac

variable {I : Type} {U : UFrame I} {g : I → Geo} {κ : ∀ i, Skyview (g i)}
    {R : Arith} [R.Full] {P : PrimePlaces R} {r : Recipe U g κ} {t : ETape P crumb}
    {c : Cake r t} {b : I → Bins} {w : ℝ} {X : Crumb} {W : Window} {m : r.Script}

namespace Cake

/-- Ferry by window translation. -/
def ferry (t : ETape P crumb) : Ferry t where
  move w p a b e f :=
    if h : Arith.width a b = Arith.width e f then
      (P.place p).translate h (t.T w).obj
    else fun _ => ⊥

omit [R.Full] in
lemma ferry_move {w p a b e f} (h : Arith.width a b = Arith.width e f) :
    (ferry t).move w p a b e f = (P.place p).translate h (t.T w).obj :=
  dite_eq_left h

variable (c)

/-- The script generates an icon for primes in `V`. -/
structure Emblem (V : Set Nat.Primes) (m : r.Script) : Prop where
  dry (X : Crumb) : UnitNormal U (r.dRead X m)
  wet (X : Crumb) (W : Window) : W.p ∈ V → ∀ j, UnitNormal U (r.wRead X W j m)
  patches (z) : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ w (X : Crumb), X.mass < w → ∃ m',
      c.Patch w X m m' z δ C ∧
      ∀ W : Window, W.p ∈ V → c.Matches w X W m m' δ

def icon (m : r.Script) : Icon t where
  dry w X := c.dPlay w X m
  wet w X p a b j :=
    if h : a < b then c.wPlay w X ⟨p,a,b,h⟩ j m else 0

lemma icon_dry (m w X) : (c.icon m).dry w X = c.dPlay w X m := rfl

lemma icon_wet (m w X p) {a b} (hab : a < b) (j) :
    (c.icon m).wet w X p a b j = c.wPlay w X ⟨p,a,b,hab⟩ j m :=
  dite_eq_left hab

variable {c}

omit [R.Full] in
/-- Travel across any delivery lens (the cross law followed by enlargement). -/
theorem Travels.lens {z} (q : c.Travels m z) {Y : Crumb} {j}
    (hp : openSky U g W.p) (hx : X.mass < w) (hy : Y.mass < w)
    (h : Fwd.Lens W.p j X Y W.len) :
    (c.wLevel w X W j m z).val ≤ (c.wLevel w Y W 0 m z).val := by
  let Z := Y.withBand (Fwd.shifted W.p j X.band)
  have le : Z ≤ Y := ⟨h.band,le_rfl⟩
  have hz : Z.mass < w :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub le.1.2 le.1.1) Y.pos.le) hy
  have e : Cross W.p (-j) Z X W.a W.b := by
    refine ⟨?_,h.age,W.lt.le,h.le.trans_eq ?_⟩
    · simp [Z, Fwd.shifted, ← FBand.shift_add]
    · unfold Fwd.aperture crossDepth
      rw [min_comm,mul_right_comm]; rfl
  apply (q.cross W j hp hx hz e).trans
  rw [add_neg_cancel]
  exact q.largerWet W 0 hp hz hy le

namespace Valid

variable [Gr.VelocityKit] {V : Set Nat.Primes}
    (h : c.Valid b) (q : c.Emblem V m) (cov : ∀ p ∈ V, openSky U g p)
include h q

theorem ready (hw : X.mass < w) : c.Ready w X m := by
  apply h.ready_patch hw (q.dry X)
  intro z δ hδ
  obtain ⟨C,hC,ha⟩ := q.patches z δ hδ
  exact ⟨C,hC,(ha w X hw).imp fun _ => And.left⟩

include cov

private lemma bill (z) : Bill t V
    ((c.icon m).ge z).dry
    (fun w X p a b => ((c.icon m).ge z).wet w X p a b 0) := by
  intro ε he
  obtain ⟨δ,hd,r⟩ := h.bill_patch z he
  obtain ⟨C,hC,ha⟩ := q.patches z δ hd
  refine ⟨_,h.factor hC,?_⟩
  intro w X hw p hp a b hab
  obtain ⟨m',k,k'⟩ := ha w X hw
  dsimp only [Icon.ge]
  rw [icon_wet _ _ _ _ _ hab]
  exact r hw (W := ⟨p,a,b,hab⟩) (cov p hp) hC (q.dry _) (q.wet _ _ hp _)
    (h.ready q hw) k (k' _ hp)

private lemma travel (z) :
    Fwd.Delivery.Travels V (ferry t) ((c.icon m).ge z) := by
  have d {X : Crumb} {w} (hw : X.mass < w) : c.DLevel w X m z ((c.dPlay w X m).ge z) :=
    h.dryLevel hw (q.dry X) (h.ready q hw) z
  have l {p a b w} {X : Crumb} (hp : p ∈ V) (hab : a < b) (hw : X.mass < w) (j) :
      ((c.icon m).ge z).wet w X p a b j = (c.wLevel w X ⟨p,a,b,hab⟩ j m z).val := by
    dsimp only [Icon.ge]
    rw [icon_wet _ _ _ _ _ hab, h.wetLevel hw (cov p hp) (q.wet _ ⟨p,a,b,hab⟩ hp j) z]
  have tr := h.travels m z
  constructor
  · exact fun hx hy le => tr.larger hx hy le (d hx) (d hy)
  · intro p u w X hu e
    exact tr.rad p hu e (d (hu.trans_le e)) (d hu)
  · intro w X Y p len j hx hy hp e
    rw [l hp e.pos hx, l hp e.pos hy]
    refine tr.lens (cov p hp) hx hy ?_
    simpa only [Window.len, sub_zero] using e
  · intro w X p a b s t hw hp hab hst ha hb
    rw [l hp hab hw, l hp hst hw]
    exact tr.slide hab hst _ (cov p hp) hw ha hb
  · intro w X p a b s t hw hp hab e
    have hst : s < t := sub_pos.mp (e.symm ▸ sub_pos.mpr hab)
    have j : Arith.width a b = Arith.width s t := by rw [Arith.width, Arith.width, e]
    rw [ferry_move j, l hp hab hw, l hp hst hw]
    exact tr.move hab hst _ j (cov p hp) hw

open ProbabilityTheory

theorem valid_icon : (c.icon m).Valid V (ferry t) := by
  have W (w X p a b j) (hw : (X : Crumb).mass < w) (hp : p ∈ V) (hab : a < b) :
      ((c.icon m).wet w X p a b j).law = gaussianReal 0 1 := by
    rw [icon_wet _ _ _ _ _ hab]
    exact (q.wet X ⟨p,a,b,hab⟩ hp j).law_play (h.wet hw (cov p hp)).toValid (c.ready_wet ..)
  exact ⟨⟨fun _ X hw => (q.dry X).law_play (h.dry hw).toValid (h.ready q hw),
    fun w X p a b => W w X p a b 0, h.bill q cov⟩,
    W, h.travel q cov⟩

end Valid
end Cake

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
