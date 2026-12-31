module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.FlavorCross
public import OAI.NumberTheory.Langlands.CastPass
public import OAI.NumberTheory.Langlands.TensorPP.TripleLaws

/-!
# Deep tests

At an actual outpost, sweetness guarantees simultaneous control of
all individual lot losses deep enough. Make flavors by ultralimiting
such tests. The lot may vary arbitrarily with depth; only the two
fixed cuts in a submodularity test need have stabilized relative
positions in deep reductions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter _root_.Topology Point
open scoped Ac

variable [GenericKit.{0}] {B : Backdrop}

namespace Outpost

open CategoryTheory.Langlands

variable (o : Outpost B) {a b : B.N} {d : ℝ}

def frost (d : ℝ) (x y : o.sys.pred a) :=
  gap (genRed d x) (genRed d y) / d

lemma frost_cyl (d : ℝ) (x y : o.sys.pred a) (b) :
    o.frost d (o.sys.ten.cyl b x) (o.sys.ten.cyl b y) =
      o.frost d x y * o.sys.mass b := by
  erw [frost,frost,o.cyl_ray,o.cyl_ray,Wheel.genRed_ray,Wheel.genRed_ray]
  change gap (Wheel.mirror (o.cast.mul ..) d _) (Wheel.mirror (o.cast.mul ..) d _) / d = _
  rw [RankHom.gap_apply,o.weight_width,mul_comm, mul_div_right_comm]
  rfl

lemma frost_iso (d : ℝ) (j : IsoA a b) (x y : o.sys.pred a) :
    o.frost d (o.sys.map j.hom x) (o.sys.map j.hom y) = o.frost d x y := by
  let g := (o.cast.iso j).hom
  have h : g.StrictMono := (o.cast.iso j).hom_isIso.strictMono
  change gap (genRed d (((gen _).map g).push _)) (genRed d (((gen _).map g).push _)) / d = _
  rw [genRed_push h,genRed_push h,Mor.gap_gc,(h d).pull_push,frost]

lemma frost_le (hd : 0 < d) (x y : o.sys.pred a) :
    o.frost d x y ≤ gap x y := by
  rw [frost,div_le_iff₀' hd]
  have g := (genRedMono d (o.cast a)).gap_le x y
  rw [genRedMono_scale,max_eq_left hd.le] at g
  exact g

lemma frost_bound (hd : 0 < d) (x y : o.sys.pred a) :
    o.frost d x y ∈ Set.Icc 0 (o.sys.mass a) :=
  ⟨div_nonneg (gap_nonneg ..) hd.le, (o.frost_le hd ..).trans
    ((sub_le_self _ (o.sys.rk_nonneg _)).trans (o.sys.rk_le_mass _))⟩

lemma frost_mono (hd : 0 < d) (s x y : o.sys.pred a) :
    o.frost d s y ≤ o.frost d s x + gap x y := by
  apply le_trans _ (add_le_add le_rfl (o.frost_le hd ..))
  rw [frost,frost,frost,← add_div]
  exact div_le_div_of_nonneg_right (gap_triangle ..) hd.le

lemma frost_subm (hd : 0 < d) (s x y : o.sys.pred a) :
    o.frost d s (x ⊔ y) + o.frost d s (x ⊓ y) ≤
      o.frost d s x + o.frost d s y + (gap x y - o.frost d x y) := by
  have low : genRed d (x ⊓ y) ≤ genRed d x ⊓ genRed d y :=
    le_inf (genRed_mono d inf_le_left) (genRed_mono d inf_le_right)
  have high : genRed d x ⊔ genRed d y ≤ genRed d (x ⊔ y) :=
    sup_le (genRed_mono d le_sup_left) (genRed_mono d le_sup_right)
  have err : gap x y - o.frost d x y =
      gap (genRed d x ⊓ genRed d y) (genRed d (x ⊓ y))/d := by
    erw [frost,gap,gap,gap,inf_eq_right.mpr low,rk_genRed,rk_genRed,
      max_eq_left hd.le,sub_eq_iff_eq_add,← add_div,eq_div_iff hd.ne']
    ring
  rw [err]
  unfold frost
  rw [← add_div, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ hd.le
  apply (add_le_add (gap_anti_right high _) (gap_triangle _ (genRed d x ⊓ genRed d y) _)).trans
  rw [← add_assoc]
  have h := gap_sup_add_gap_inf (genRed d s) (genRed d s) (genRed d x) (genRed d y)
  rw [sup_idem,inf_idem] at h
  exact add_le_add h le_rfl

lemma frost_left (d : ℝ) (s : o.sys.pred a) (x : o.sys.pred (a ⊗ₒ b)) (r) :
    o.frost d (o.sys.ten.cyl _ s) (o.sys.ten.cyl12 r x) =
      o.frost d (o.sys.ten.cyl b s) x * o.sys.mass r := by
  rw [← o.sys.ten.cyl12_cyl,TensorPP.cyl12,TensorPP.cyl12,o.frost_iso,o.frost_cyl]

lemma frost_right (d : ℝ) (s : o.sys.pred a) (x : o.sys.pred (a ⊗ₒ b)) (r) :
    o.frost d (o.sys.ten.cyl _ s) (o.sys.ten.cyl13 r x) =
      o.frost d (o.sys.ten.cyl b s) x * o.sys.mass r := by
  rw [← o.sys.ten.cyl13_cyl,TensorPP.cyl13,TensorPP.cyl13]
  apply (o.frost_iso d ((tLeft a).iso (tBraid b r)) _ _).trans
  rw [o.sys.ten.cyl12_cyl,o.frost_left]

namespace Frost

variable {o} {U : UFrame ℝ} (h : U.f ≤ atTop) (s : ℝ → o.sys.pred a)
include h

lemma conv (x : o.sys.pred (a ⊗ₒ b)) :
    let g := fun d => o.frost d (o.sys.ten.cyl b (s d)) x
    Tendsto g U.f (𝓝 (U.f.limUnder g)) :=
  tight_lim (((eventually_gt_atTop 0).filter_mono h).mono fun _ hd => o.frost_bound hd ..)

def taste : Flavor o.sys a where
  loss x := U.f.limUnder fun d => o.frost d (o.sys.ten.cyl _ (s d)) x
  bound x := isClosed_Icc.mem_of_tendsto (conv h s x)
    (((eventually_gt_atTop 0).filter_mono h).mono fun _ hd => o.frost_bound hd ..)
  mono x y := le_of_tendsto_of_tendsto (conv h s y) ((conv h s x).add_const _)
    (((eventually_gt_atTop 0).filter_mono h).mono fun _ hd => o.frost_mono hd ..)
  subm x y := by
    have e : Tendsto (fun d => gap x y - o.frost d x y) U.f (𝓝 0) := by
      rw [← sub_self (gap x y)]
      exact tendsto_const_nhds.sub ((tendsto_gap_genRed x y).mono_left h)
    have t := ((conv h s x).add (conv h s y)).add e
    rw [add_zero] at t
    exact le_of_tendsto_of_tendsto ((conv h s _).add (conv h s _)) t
      (((eventually_gt_atTop 0).filter_mono h).mono fun _ hd => o.frost_subm hd ..)
  left x r := tendsto_nhds_unique (conv h s _)
    (((conv h s x).mul_const _).congr (fun _ => (o.frost_left ..).symm))
  right x r := tendsto_nhds_unique (conv h s _)
    (((conv h s x).mul_const _).congr (fun _ => (o.frost_right ..).symm))

lemma plain (x : o.sys.pred a) :
    Tendsto (fun d => o.frost d (s d) x) U.f (𝓝 ((taste h s).plain x)) :=
  (conv h s _).congr (fun _ => by rw [o.frost_cyl,o.sys.mass_unit,mul_one])

end Frost

lemma frost_deep {p : o.sys.pred (a ⊗ₒ b)} {x c ε δ}
    (h : Sweet o.sys p x c ε) (slack : ε < δ) :
    ∀ᶠ d in atTop, ∀ s : o.sys.pred a,
      c/2 * gap (genRed d s) (genRed d x) ≤
        gap (genRed d (o.sys.ten.cyl b s)) (genRed d p) + δ*d := by
  apply mem_iff_ultrafilter.mpr
  intro u hu
  let U : UFrame ℝ := ⟨u⟩
  change U.f ≤ atTop at hu
  apply U.eventually_forall.mpr
  intro s
  have i := ((Frost.plain hu s x).const_mul _).eventually_lt ((Frost.conv hu s p).add_const δ)
    ((h.test (Frost.taste hu s)).trans_lt (add_lt_add_of_le_of_lt le_rfl slack))
  filter_upwards [i,(eventually_gt_atTop 0).filter_mono hu] with d hd pos
  rw [frost,frost,← mul_div_assoc,(div_lt_iff₀ pos), add_mul,div_mul_cancel₀ _ pos.ne'] at hd
  exact hd.le

end Outpost
end OAI.NumberTheory.Langlands.LatticeModifications
