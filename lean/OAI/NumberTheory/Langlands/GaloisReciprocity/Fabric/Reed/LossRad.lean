module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveValid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loss
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.RedExact
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
public import OAI.NumberTheory.Langlands.WireSys.ArithModel.ModelPre
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Loss and radial restrictions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r s : Reed A) {X : B.R.N}

open Filter Topology

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] {w v : NNReal}

section

variable [HaveVertical] (A) {J : Type} [Finite J]

theorem pre_kernel (i : J) {p : Profile T.K} (hp : p.mass ≤ w) (h : w ≤ v) (j) :
    (T.prod J).pre (A.rad j w.prop v.prop) (A.kernel i v.prop p) =
      A.kernel i w.prop p := by
  have l := HaveVertical.verticalLaws A i
  have e := (l.transport hp h j).den_pre (l.ready hp).toPacket
    (l.ready (hp.trans h)).toPacket (tUnit _)
  rw [Arc.den, Arc.den, ← (T.prod J).ten.lcyl_pre, l.kernel, l.kernel] at e
  have k := dist_eq_zero.mpr e
  rw [WireSys.dist_lcyl, WireSys.mass_unit, one_mul] at k
  exact dist_eq_zero.mp k

theorem mass_tape [A.Unit] (w : NNReal) :
    (duo T).mass (A.tapeWire w) = w := by
  have l := HaveVertical.verticalLaws A true
  have h : (0 : Profile T.K).mass ≤ w := by simp
  have e := (l.ready h).mass
  rwa [l.mult, A.mult, one_mul] at e

end

variable [A.Unit] [LevelSourceAPI] {f : Profile T.K}

theorem cork_gauze [HaveVertical] (hf : f.mass ≤ w) :
    (duo T).mass (A.tapeWire w) - rk (r.gauze w f) = f.mass := by
  rw [mass_tape, gauze, A.rk_kernel_of_le r.y w.prop hf, A.mult, one_mul]
  exact sub_sub_cancel _ _

variable [HaveDiagLength] [T.ProductLaws] [s.e.Valid] [s.M.R.IsDense] [s.M.R.FormComplete] [s.DL]
  {p : Profile T.K} {y : s.Pan X}

theorem pre_target (hf : f.mass ≤ w) (h : w ≤ v) (i)
    (hy : s.slot p X ≤ y) :
    s.M.prePan (A.rad i w.prop v.prop ▷ₐ X) (r.targetPan s v f y) =
      r.targetPan s w f y := by
  refine s.M.prePan_cagePan _ ?_ ?_ hy
  · have hc := A.kernel_const r.ne.symm v.prop f
    have ht := s.red_pre p s.e.toRealization.neutral_bundle (A.rad i w.prop v.prop) hc
    rw [pre_kernel A r.y hf h] at ht
    exact ht
  · exact (r.cork_gauze hf).trans (r.cork_gauze (hf.trans h)).symm

variable [r.Stamped] {x : r.Pan X}

theorem loss_mono (hf : f.mass ≤ w) (h : w ≤ v)
    (hx : r.Woven x) (hy : s.slot p X ≤ y) :
    r.loss s w f x y ≤ r.loss s v f x y := by
  let i := Classical.arbitrary Nat.Primes
  have hb := (s.L.bound_slot ..).mono hy
  rw [loss, ← r.pre_target s hf h i hy, ← r.stamped.rad h i hx]
  exact s.M.cost_prePan (s.M.cagePan_bound hb _) _ _

variable {r s}

theorem Dry.of_le (hx : r.Woven x) (hy : s.slot p X ≤ y)
    (hw : (0 : ℝ) < w) (h : w ≤ v) (hv : r.Dry s v x y) :
    r.Dry s w x y := by
  refine dry_of_le ((s.L.bound_slot ..).mono hy) hv ?_
  filter_upwards [small A hw] with f hf
  exact div_le_div_of_nonneg_right (r.loss_mono s hf h hx hy) f.mass_nonneg

theorem clean_of_broad (hx : r.Woven x) (hy : s.slot p X ≤ y)
    (c : ℝ) (h : ∀ w : NNReal, c < w → r.Dry s w x y) :
    r.Clean s x y := by
  intro w hw
  obtain ⟨v,hv⟩ := exists_gt (max c (w : ℝ))
  obtain ⟨hv,hvw⟩ := max_lt_iff.mp hv
  let v' : NNReal := ⟨v, (hw.trans hvw).le⟩
  exact Dry.of_le hx hy hw (show w ≤ v' from hvw.le) (h v' hv)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
