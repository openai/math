module

public import OAI.NumberTheory.Langlands.EN.Patchbay.Cast
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sampler
public import OAI.NumberTheory.Langlands.WeightMonodromy.Exchange
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Paint.Truth.PaintTruth

/-!
# Macro scalar laws

These do not involve markers. Paint/dye on both sides, stripes
on the first. See `Period.Binder` for abstract interface; here the
concrete statements on the macro horizontal category.
-/

open OAI.ArithmeticGeometry.Langlands

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open EN Period
open scoped Ac

variable [Env] {r : Run} {W u : ℕ → PosReal}

namespace Well

/-- Micro action. -/
abbrev color (w : r.Spring W) (b : Bool) (i : ℕ) :=
  (w.chip i).palette (r.P.sheet b) (r.height i b)

namespace Tank

variable {w : r.Spring W} (t : w.Tank u)

abbrev axis (b : Bool) := t.patchbay.tgt (t.X b)

variable [PatchTheorem]

def shade (b : Bool) :
    (ℕ → Paint r.P.p (r.P.sheet b)) →+* Mor (t.axis b) (t.axis b) :=
  (t.patchbay.liftEnd (t.X b)).comp
    (RingHom.pi fun i => (w.color b i).comp (Pi.evalRingHom _ i))

theorem shade_apply (b) (x) :
    t.shade b x = t.patchbay.lift (t.X b) (t.X b) (fun i => w.color b i (x i)) := by rfl

def hue : r.Stripe →+* Mor (t.axis false) (t.axis false) :=
  (t.patchbay.liftEnd (t.X false)).comp (RingHom.pi w.swatch)

theorem hue_apply (z) :
    t.hue z = t.patchbay.lift (t.X false) (t.X false) (fun i => w.swatch i z) := by rfl

theorem hue_num (z : ℕ → ℕ) :
    t.hue (Run.Stripe.num r z) = t.shade false (fun i => z i) := by
  rw [hue_apply, shade_apply]
  exact t.patchbay.lift_congr _ _ (.of_forall fun i =>
    (w.swatch_num i z).trans (map_natCast (w.color false i) (z i)).symm)

structure Pigment : Prop where
  truth (b) : Paint.Truth UFrame.omega.f (fun i => r.height i b)
    (r.fuel W u) (t.shade b)
  soft {z} : Run.Stripe.Soft r (r.fuel W u) z → IsUnit (t.hue z)
  nil {z} : Run.Stripe.Nil r (r.fuel W u) z → (t.patchbay.mac 1).map (t.hue z) = 0
  teich {z c} : 0 ≤ c → Run.Stripe.Teich r (r.fuel W u) c z → ∀ h,
    ((t.patchbay.mac h).map (t.hue z)).range =
      t.patchbay.S.W.drop h h c ⊤

end Tank
end Well

/-- Concrete scalar calibration theorem. -/
class PigmentTheorem : Prop where
  pigment [Env] [PatchTheorem] {r : Run} {W u} {w : r.Spring W} (t : w.Tank u) : t.Pigment

theorem Well.Tank.pigment [PatchTheorem] [PigmentTheorem] {w : r.Spring W} (t : w.Tank u) :
    t.Pigment := PigmentTheorem.pigment t

end OAI.NumberTheory.Langlands.WeightMonodromy

end
end

/-!
# The prefix
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run

variable (r : Run)

public abbrev Header (i : ℕ) := Word r.P.first.K (r.b i)

public abbrev cutHead (i : ℕ) : r.First i →ₗ[r.P.first.O] r.Header i :=
  (Word.reduce (r.c.b_le _)).toLinearMap

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run


namespace OAI.NumberTheory.Langlands.WeightMonodromy.Well.Tank

open EN Period
open scoped Ac

variable [Env] {r : Run} {W u : ℕ → PosReal} {w : r.Spring W}
  (t : w.Tank u) (M : ℕ → Type)

@[expose, implicit_reducible] public def YHead : t.patchbay.C :=
  t.patchbay.cable r.prefixReplica

def cut : t.patchbay.Letters M t.YHead (t.X false) :=
  Post.exact (fun i _ => r.cutHead i) fun i _ => map_add (r.cutHead i)

def paste : t.patchbay.Letters M (t.X false) t.YHead where
  val i _ := r.P.first.codec.shift _
  few := by
    obtain ⟨k, h⟩ := r.c.few false
    exact ⟨k, .of_forall fun i _ => (h _).postcomp (r.P.first.codec.red _)⟩

public section

variable [SortTheorem] [UltraResults]

def enter : Mor (t.patchbay.port M t.YHead) (t.port M false) :=
  t.patchbay.deliver M t.YHead (t.X false) (t.cut M)

def leave : Mor (t.port M false) (t.patchbay.port M t.YHead) :=
  t.patchbay.deliver M (t.X false) t.YHead (t.paste M)

theorem enter_leave : t.enter M ≫ₐ t.leave M = aid _ := by
  have e : (t.paste M).mul (t.cut M) = 1 :=
    Post.ext fun i _ => r.P.first.codec.reduce_shift (r.c.b_le (r.t i))
  rw [enter, leave, ← Patchbay.deliver_mul, e, Patchbay.deliver_one]

theorem leave_enter (p : ∀ i, M i) :
    t.leave M ≫ₐ t.enter M = 1 - (t.postal M p).hi false r.b := by
  have e : (t.cut M).mul (t.paste M) = 1 - r.kit.high false r.b := by
    ext i m x
    rw [Post.sub_apply, Post.one_apply, Kit.high_apply _ (r.c.b_le _),
      Codec.high, sub_sub_cancel]
    rfl
  rw [leave, enter, ← Patchbay.deliver_mul, e, map_sub, Patchbay.deliver_one, Postal.hi,
    postal_ev, value_false]
  rfl

/-- Any horizontal operator preserving the prefix maps there after `enter`. -/
theorem stable_head (x : t.R M) (y)
    (h : t.enter M ≫ₐ x = y ≫ₐ t.enter M)
    (p : ∀ i, M i) :
    (t.postal M p).hi false r.b * x * (1 - (t.postal M p).hi false r.b) = 0 := by
  have e' : (t.postal M p).hi false r.b = aid _ - t.leave M ≫ₐ t.enter M := by
    rw [leave_enter t M p, Mor.one_def, sub_sub_cancel]
  rw [← t.leave_enter M p, Mor.mul_def, Mor.mul_def, Mor.seq_assoc, ← Mor.seq_assoc (t.enter M),
    h, e', Mor.seq_assoc y, Mor.seq_sub, Mor.seq_aid, ← Mor.seq_assoc (t.enter M), enter_leave]
  simp

theorem enter_eq [PatchTheorem] :
    t.enter M = t.patchbay.load M t.YHead (t.X false)
      (fun i _ => (w.geo i).socket.castMap (r.cutHead i)) := by
  exact t.patchbay.deliver_cast M r.prefixReplica (r.chipReplica false) (t.cut M)
    (fun i _ => (r.cutHead i).toAddMonoidHom) (fun _ _ _ => rfl)

end
end OAI.NumberTheory.Langlands.WeightMonodromy.Well.Tank

end

/-!
# Marked pigments
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Well.Tank

open EN Period
open scoped Ac

variable [Env] {r : Run} {W u : ℕ → PosReal} {w : r.Spring W}
  (t : w.Tank u) (M : ℕ → Type)

variable [SortTheorem] [UltraResults] [PatchTheorem]

/-- Marker-dependent paint. -/
def swash (b : Bool) : (∀ i, M i → Paint r.P.p (r.P.sheet b)) →+* t.R M :=
  ((t.valueEnd M b).comp (t.patchbay.loadEnd M (t.X b))).comp
    (RingHom.pi fun i => (RingHom.pi fun m => (w.color b i).comp
      (Pi.evalRingHom _ m)).comp (Pi.evalRingHom _ i))

theorem swash_apply (b) (x) :
    t.swash M b x = t.value M b b
      (t.patchbay.load M (t.X b) (t.X b) (fun i m => w.color b i (x i m))) := by rfl

theorem swash_plain (b) (x) :
    t.swash M b (fun i _ => x i) =
      t.value M b b ((t.patchbay.const M).map (t.shade b x)) := by
  rw [swash_apply, shade_apply,
    t.patchbay.load_const M (t.X b) (t.X b) (fun i => w.color b i (x i))]

theorem proj_swash (p : ∀ i, M i) (b) (x : ℕ → Paint r.P.p (r.P.sheet b)) :
    t.proj M p (t.swash M b (fun i _ => x i)) = t.swash M b (fun i _ => x i) := by
  rw [swash_plain, proj_value, Patchbay.path_map_const]

theorem swash_ofO (p : ∀ i, M i) (b) (x) :
    t.swash M b (fun i m => Paint.ofO _ _ (x i m)) = (t.postal M p).coeff b x := by
  rw [swash_apply, Postal.coeff_apply, postal_ev]
  apply congrArg (t.value M b b)
  let g i m : r.Chip i b →+ r.Chip i b := DistribSMul.toAddMonoidHom _ (x i m)
  have he : t.send M b b (r.kit.coef b x) = t.patchbay.load M (t.X b) (t.X b)
      (fun i m => (w.geo i).socket.castMap (g i m)) :=
    t.patchbay.deliver_cast M (r.chipReplica b) (r.chipReplica b) _ g
      (fun i m y => (r.kit.coef_apply ..).trans (Word.smul_eq (x i m) y).symm)
  rw [he]
  exact t.patchbay.load_congr M _ _ (.of_forall fun i m =>
    (w.chip i).palette_ofO (r.P.sheet b) _ (x i m))

theorem swash_away (p : ∀ i, M i) (b) (ha : (r.P.sheet b).ell ≠ r.P.p) (x) :
    t.swash M b x = (t.postal M p).coeff b (fun i m => Paint.away (x i m)) := by
  rw [← swash_ofO, swash_apply, swash_apply]
  apply congrArg (t.value M b b)
  refine t.patchbay.load_congr M _ _ (.of_forall fun i m => ?_)
  unfold color
  rw [WChip.palette_away _ _ _ ha, WChip.palette_away _ _ _ ha, Paint.away_ofO]

theorem swash_head (p : ∀ i, M i) (x) :
    (t.postal M p).hi false r.b * t.swash M false x *
      (1 - (t.postal M p).hi false r.b) = 0 := by
  rw [swash_apply, value_false]
  refine t.stable_head M _ (t.patchbay.load M t.YHead t.YHead
    (fun i m => (w.chip i).palette r.P.first (r.b i) (x i m))) ?_ p
  rw [enter_eq, ← Patchbay.load_seq, ← Patchbay.load_seq]
  exact t.patchbay.load_congr M _ _ (.of_forall fun i m =>
    ((w.chip i).palette_natural r.P.first _ _ (r.cutHead i) (x i m)).symm)

/-- Stripe. -/
@[expose] def ribbon : r.Stripe →+* t.R M :=
  ((t.patchbay.const M).endHom _).comp t.hue

theorem ribbon_apply (z) : t.ribbon M z = (t.patchbay.const M).map (t.hue z) := rfl

theorem ribbon_load (z) :
    t.ribbon M z = t.patchbay.load M (t.X false) (t.X false) (fun i _ => w.swatch i z) := by
  rw [ribbon_apply, hue_apply]
  exact (t.patchbay.load_const ..).symm

theorem ribbon_num (z : ℕ → ℕ) :
    t.ribbon M (Run.Stripe.num r z) = t.swash M false (fun i _ => z i) := by
  rw [ribbon_apply, hue_num, t.swash_plain M false (fun i => z i), value_false]

end OAI.NumberTheory.Langlands.WeightMonodromy.Well.Tank
