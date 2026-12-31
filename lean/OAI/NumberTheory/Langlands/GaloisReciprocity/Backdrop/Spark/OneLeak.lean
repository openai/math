module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal.Patch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Horizontal
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# One-shot leak bound
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Spark

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.Valid] [B.R.Ambient] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {c : Backdrop T} [c.Valid]
    [KernelAPI] [ActiveTapeAPI] [PenaltyAPI] [RakeAPI]
    {e d : ℝ} (s : c.Spark e)
    (A : T.Atlas) [A.Valid] [A.Unit] (h : e ≤ d)
    {x y : Bool} {r : T.Active y} [r.Valid] [r.R.Ambient]
    (δ : r.Diagonal) [δ.Good] (hne : x ≠ y)

theorem leak_le {F H : Profile c.sky.G} (hf : (F + H).mass ≤ d)
    (hr : (r.F.bundle (A.wire s.width.le)).Rational (r.cut (A.kernel y s.width.le s.f)))
    {b b' : Profile T.K} (hb : b ≤ s.g.pull c.q.proj) (hb' : b' ≤ H.pull c.q.proj)
    (hg : δ.Through x hne A (s.g.pull c.q.proj) b s.f s.width.le)
    (hh : δ.Through x hne A (H.pull c.q.proj) b' s.f s.width.le) :
    (s.seam A h).leak F H ≤
      -((A.tape.T e).d (A.label.kernel e s.f)).toReal / s.m +
      d * (s.f.mass / s.m - 1) - b.mass + (H.mass - b'.mass) := by
  let u := F.pull c.q.proj + b' + b
  have hu : u ≤ (F + H).pull c.q.proj + b := by
    change _ ≤ F.pull c.q.proj + H.pull c.q.proj + b
    exact add_le_add (add_le_add le_rfl hb') le_rfl
  have hu' : u ≤ (s.g + F).pull c.q.proj + b' := by
    change F.pull c.q.proj + b' + b ≤ s.g.pull c.q.proj + F.pull c.q.proj + b'
    rw [add_comm, add_assoc (s.g.pull c.q.proj)]
    exact add_le_add hb le_rfl
  have Hpatch := δ.patch hne A (s.width.trans_le h) hr
    (A.kernel_const hne _ _) (A.kernel_const hne _ _)
    (s.transversality A hne) (hg hr) (hh hr)
    (((F+H).mass_pull _ c.q.proj_surjective).trans_le hf) hu hu'
  rw [← s.read_leak A h x y F H hf, A.d_kernel, ← A.kernel_zero y s.width.le,
    A.rk_kernel, A.rk_kernel, A.rk_kernel, A.mult, one_mul, one_mul, one_mul,
    Profile.mass_zero, sub_zero, max_eq_left s.width.le,
    s.g.mass_pull _ c.q.proj_surjective, s.mass, sub_sub_cancel, max_eq_left s.pos.le,
    Profile.mass_add] at Hpatch
  unfold u at Hpatch
  rw [Profile.mass_add, Profile.mass_add, F.mass_pull _ c.q.proj_surjective] at Hpatch
  have hm := mul_le_mul_of_nonneg_left (le_max_left (e - s.f.mass) 0) (s.width.le.trans h)
  rw [← mul_le_mul_iff_of_pos_right s.pos, add_mul, sub_mul, add_mul,
    div_mul_cancel₀ _ s.pos.ne', mul_assoc d, sub_mul, div_mul_cancel₀ _ s.pos.ne']
  linarith only [Hpatch, hm]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Spark
