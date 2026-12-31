module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Sponge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.EnvelopeSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Narrow
import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Transmission.Travel
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Box

/-!
# After grading a sponge

Narrow the graded tape and extract the slot access. Graded
transmission of the sponge envelope implies the tape laws,
velocity tuning and travel, and transmits proxies and static cuts.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

namespace Sponge

open Gr ArithmeticIntersections Fwd.Delivery
open scoped Ac

variable {I : Type} {U : UFrame I} {g : I → Geo} {κ : ∀ i, Skyview (g i)}
    {r : Recipe U g κ} {A : I → Base} [∀ i, (A i).Valid]
    {V : ∀ i, View (A i)}
    {s : Sponge r V} {B : Base} [B.Valid]
    {Z : Target V B} {b : I → Bins}
    {w : ℝ} {X : Crumb} {W : Window}

/-- Cake for a given Gr target. -/
@[instance_reducible]
def cake (s : Sponge r V) (Z : Target V B) :
    Cake r (Z.t.narrow crumb_small) where
  factor C := 2 * s.k C
  dry w X := Z.drySlot w (wideCrumb X) (s.dry w X)
  glaze w X W := (Z.wetSlot w W.p W.a W.b (wideCrumb X) (s.wet w X W)).gut

structure Out (s : Sponge r V) (Z : Target V B) (b : I → Bins) : Prop where
  valid : s.Valid
  places : B.P.Valid
  sel : s.E.Selected U r.Y b
  tr : Transmission U (s.E.source r.Y b) Z
  translate : Translate Z

theorem fit_nonneg (hw : X.mass < w) : 0 ≤ w := (X.mass_pos.trans hw).le

namespace Out

open Combinatorics.Langlands

variable (h : s.Out Z b)
include h

omit [B.Valid] in
theorem tape : (Z.t.narrow crumb_small).Valid :=
  ⟨h.tr.tape.narrow _ crumb_pos,h.places⟩

omit [B.Valid] in
theorem mult : (Z.t.narrow crumb_small).mult = 1 := h.tr.mult

theorem drySlot (hw : X.mass < w) :
    SlotTuned (Z.dryAccess w) U (r.dBase X) b
      (Z.box w (wideCrumb X)) (Z.finalBox w (wideCrumb X)) (s.dry w X) :=
  h.tr.dryTuned h.sel hw (h.valid.dry hw)

theorem wetSlot (hw : X.mass < w) (hp : openSky U g W.p) :
    SlotTuned (Z.wetAccess w W.p W.a W.b) U (r.wBase X W) b
      (Z.aperture w W.p W.a W.b (wideCrumb X))
      (Z.aperture w W.p W.a W.b (wideCrumb X)) (s.wet w X W) :=
  h.tr.wetTuned h.sel hw W.lt (h.valid.wet hw hp)

theorem dry (hw : X.mass < w) :
    ((s.cake Z).dry w X).Tuned U (r.dBase X) b :=
  (h.drySlot hw).toTuned

theorem wet (hw : X.mass < w) (hp : openSky U g W.p) :
    ((s.cake Z).wet w X W).Tuned U (r.wBase X W) b :=
  { (h.wetSlot hw hp).toTuned with
    toValid := ⟨GradeAccess.total_sound _, (h.wetSlot hw hp).grader⟩ }

/-- Slot reads to/from ambient. -/
theorem dryRead (hw : X.mass < w) (x v) :
    ((s.cake Z).dry w X).Read x v ↔ Z.DryRead w (s.D w X x) v.val :=
  (h.drySlot hw).toSlotOK.read_iff x v

theorem wetRead (hw : X.mass < w) (hp : openSky U g W.p) (x) :
    Z.WetRead w W.p W.a W.b (s.G w X W x) ((s.cake Z).glaze w X W x).val :=
  (h.wetSlot hw hp).slot_val x |>.symm

private theorem wetLe {p a e}
    {x y : ∀ i, (V i).Win w p a e} {x' y' : Z.Win w p a e}
    (hw : 0 ≤ w) (hx : Z.WetRead w p a e x x') (hy : Z.WetRead w p a e y y')
    (le : ∀ᶠ i in U.f, x i ≤ y i) : x' ≤ y' := by
  obtain ⟨_,v,-⟩ := h.tr.wetAccess hw p a e
  exact v.le hx hy le

theorem travels (m z) : (s.cake Z).Travels m z := by
  have t := h.valid.travel m z
  have d {w} {X : Crumb} {v} (hw : X.mass < w) (hv : (s.cake Z).DLevel w X m z v) :
      Z.DryRead w (s.row w X m z) v.val := (h.dryRead hw _ _).mp hv
  have l {w} {X : Crumb} (hw : X.mass < w) (W : Window) (hp : openSky U g W.p) (j) :
      Z.WetRead w W.p W.a W.b (s.reel w X W j m z)
        ((s.cake Z).wLevel w X W j m z).val := h.wetRead hw hp _
  constructor
  · intro w X Y x y hx hy le i k
    exact (h.tr.dryAccess (fit_nonneg hx)).le (d hx i) (d hy k) (t.larger hx hy le)
  · intro p u w X x y hu le i k
    exact h.tr.dryRad p (fit_nonneg hu) le
      (d (hu.trans_le le) i) (d hu k) (t.rad p hu le)
  · intro w X Y W j hp hx hy le
    exact h.wetLe (fit_nonneg hx) (l hx W hp _) (l hy W hp _) (t.largerWet W j hp hx hy le)
  · intro w X Y W j k hp hx hy e
    exact h.wetLe (fit_nonneg hx) (l hx W hp _) (l hy W hp _) (t.cross W j hp hx hy e)
  · intro q u w X W j hp hu le ne
    exact h.tr.wetRad q (fit_nonneg hu) le
      (l (hu.trans_le le) W hp j) (l hu W hp j) (t.away W j hp hu le ne)
  · intro w X p a b e f i k j hp hx le le'
    exact h.tr.wetSlide (fit_nonneg hx) le le'
      (l hx ⟨p,a,b,i⟩ hp j) (l hx ⟨p,e,f,k⟩ hp j) (t.slide i k j hp hx le le')
  · intro w X p a b e f i k j eq hp hx
    let W : Window := ⟨p,a,b,i⟩
    have hr : Z.WetRead w p e f
        (fun i => ((A i).prime p).translate eq ((V i).T w).obj (s.reel w X W j m z i))
        ((B.prime p).translate eq (Z.t.T w).obj ((s.cake Z).wLevel w X W j m z).val) := by
      rw [Target.WetRead, ← h.translate.translate_wet (fit_nonneg hx)]
      exact congrArg _ (l hx W hp j)
    exact h.wetLe (fit_nonneg hx) hr (l hx ⟨p,e,f,k⟩ hp j) (t.move i k j eq hp hx)

/-- Bounded fee on dry slots gives visible reading. -/
theorem exists_read (hw : X.mass < w) {y C}
    (he : Ceiling U V w (s.D w X y) C) :
    ∃ v, ((s.cake Z).dry w X).Read y v := by
  obtain ⟨v,hv⟩ := Target.DryRead.exists_of_visible (h.tr.visible (fit_nonneg hw) he)
  have vle : v ≤ Z.finalBox w (wideCrumb X) := by
    apply (hv.le_iff (h.tr.dryBox (fit_nonneg hw) (wideCrumb X))).mpr
    exact ((h.drySlot hw).slot_val y).symm.trans_le (RankUnit.le _)
  exact ⟨⟨v,vle⟩,(h.dryRead hw y _).mpr hv⟩

theorem factor {C} (hc : 0 < C) : 0 < (s.cake Z).factor C :=
  mul_pos zero_lt_two (h.valid.pos hc)

theorem proxy (hw : X.mass < w) {m z ε C} (hc : 0 < C) (hy : r.Stub X m z ε C) :
    (s.cake Z).Proxy w X m z ε ((s.cake Z).factor C * tariff w X) := by
  obtain ⟨y,k⟩ := h.valid.cheap hw hc hy
  obtain ⟨v,hv⟩ := h.exists_read hw k.ceiling
  have dry := (h.dryRead hw y v).mp hv
  have eq : (s.cake Z).factor C * tariff w X = 2 * (s.k C * tariff w X) := mul_assoc ..
  rw [eq]
  refine ⟨_,v,hv,?_,?_,?_⟩
  · apply (h.dry hw).rdist_le
    intro u hu
    filter_upwards [k.near] with i hi
    rw [Pi.one_apply, one_mul]
    exact hi.trans hu.le
  · refine (h.tr.fee (fit_nonneg hw) dry k.ceiling).trans (EReal.coe_le_coe ?_)
    have ht := tariff_pos crumb_small X (fit_nonneg hw)
    exact le_mul_of_one_le_left (mul_pos (h.valid.pos hc) ht).le one_le_two
  · intro W hp
    obtain ⟨_,wa,-⟩ := h.tr.wetAccess (fit_nonneg hw) W.p W.a W.b
    let q := Z.wet w W.p W.a W.b
      fun i => (V i).sp w W.p W.a W.b (s.D w X y i)
    have read : Z.WetRead w W.p W.a W.b (s.reel w X W 0 m z)
        ((s.cake Z).wLevel w X W 0 m z).val := h.wetRead hw hp _
    refine (rdist_triangle _ q _).trans (add_le_add ?_ ?_)
    · exact wa.read_rdist read (by exact rfl) fun u hu =>
        (k.wet W hp).mono fun _ hi => hi.trans hu.le
    · rw [rdist_comm]
      exact h.tr.sweep (fit_nonneg hw) dry k.ceiling W.p W.a W.b

theorem plinth (d) : ∃ x, (s.cake Z).Plinth d x := by
  obtain ⟨a,k⟩ := h.valid.backs d
  let x (w) := (Z.span w).send (Z.gut w (a w))
  have read {w} (hw : 0 ≤ w) : Z.DryRead w (a w) (x w) :=
    ⟨h.tr.visible hw (k.clear hw),rfl⟩
  refine ⟨x,?_⟩
  constructor
  · intro w hw
    refine le_antisymm ((h.tr.tape.neutral hw).nonpos _) (EReal.neg_le_neg_iff.mp ?_)
    rw [neg_zero]
    exact h.tr.fee hw (read hw) (k.clear hw)
  · intro w hw
    exact ((h.tr.dryAccess hw).rank (read hw)).congr' (k.rank hw)
  · intro p u w hu le
    exact h.tr.dryRad p hu le (read (hu.trans le)) (read hu) (k.rad p hu le)
  · intro w X hw
    obtain ⟨_,hc⟩ := k.finite hw
    obtain ⟨v,hv⟩ := h.exists_read hw hc
    exact ⟨v,hv,(h.tr.dryAccess (fit_nonneg hw)).le
      ((h.dryRead hw _ _).mp hv) (read (fit_nonneg hw)) (k.dry hw)⟩
  · intro w X W hp hw
    have nw := fit_nonneg hw
    have wetx := h.tr.sweep nw (read nw) (k.clear nw) W.p W.a W.b
    rw [mul_zero] at wetx
    have hx : Z.WetRead w W.p W.a W.b (fun i => (V i).sp w W.p W.a W.b (a w i))
        (Z.sp w W.p W.a W.b (x w)) :=
      (rdist_eq_zero.mp (le_antisymm wetx (rdist_nonneg ..))).symm
    exact h.wetLe nw (h.wetRead hw hp _) hx (k.wet hw hp)

end Out
end Sponge

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
