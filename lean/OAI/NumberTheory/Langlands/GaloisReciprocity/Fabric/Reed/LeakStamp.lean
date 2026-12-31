module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampGamma
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.LossOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.WovenMap
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.Combinatorics.Langlands.GapSup

/-!
# Generic leakage and reduction generators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open Combinatorics.Langlands

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  (r s : Reed A) {X : B.R.N}

open Arith.Bundle.Panel
open Filter Topology

variable [T.ProductLaws] [s.M.R.IsDense] [s.M.R.FormComplete]

theorem red_cross (p : Profile T.K) {Y : B.R.N} (a : (duo T).pred Y) (d : (duo T).pred X) :
    s.red p ((duo T).ten.lcyl Y d ⊔ (duo T).ten.cyl X a) = s.M.cagePan a (s.red p d) := by
  have h := s.fits_red p d
  refine (eq_of_le_of_rk_ge ?_ ?_).symm
  · rw [s.M.cagePan_eq h.le, ← s.red_lcyl]
    apply sup_le _ (s.mono_red p le_sup_left)
    exact (s.red_cyl p a X).symm.le.trans (s.mono_red p le_sup_right)
  · suffices e : (s.red p ((duo T).ten.lcyl Y d ⊔ (duo T).ten.cyl X a)).colen =
          (s.M.cagePan a (s.red p d)).colen by
      unfold colen at e
      linarith
    have z := rk_sup_add_rk_inf ((duo T).ten.cyl X a) ((duo T).ten.lcyl Y d)
    rw [← TensorPP.rect, WireSys.rk_rect, WireSys.rk_cyl, WireSys.rk_lcyl] at z
    rw [colen_red, s.M.colen_cagePan h.bound, colen_red, WireSys.mass_tensor, sup_comm,
      eq_sub_of_add_eq z]
    ring

variable [A.Valid] (w : NNReal)

theorem gap_hatch (f p : Profile T.K) (d : (duo T).pred X)
    (z : (duo T).pred (A.tapeWire w ⊗ₒ X)) :
    gap (s.red p z) (r.targetPan s w f (s.red p d)) ≤
      p.mass * gap z (A.hatch r.y w.prop d f) := by
  rw [targetPan, ← s.red_cross]
  exact s.gap_red_le ..

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [r.Stamped] [r.M.R.IsDense] [r.M.R.FormComplete] [s.DL]
  {p : Profile T.K} {d : (duo T).pred X}

theorem loss_red_le (h : p.mass ≤ w) {k : ℝ} (hd : T.SlopeLower r.y d k)
    (hk : p.mass ≤ w + k) (q f : Profile T.K) :
    r.loss s w f (r.red p d) (s.red q d) ≤
      q.mass * gap (r.sec w d) (A.hatch r.y w.prop d f) +
      r.loss s w f (r.slot p X) (s.slot q X) := by
  have g : (T.const r.y).mem (r.sec w d) := A.Γ_const _ _ d
  have t := r.stamp_const w (r.woven_slot p X)
  have le := (s.fits_red q d).le
  rw [r.loss_eq s w f _ le, r.loss_eq s w f _ le_rfl,
    r.stamp_generated h hd hk, s.red_sup q g t]
  exact (gap_sup₂_left ..).trans (add_le_add (r.gap_hatch ..)
    (gap_anti_right (s.M.cagePan_mono (s.L.bound_slot ..) le _) _))

variable [GammaAPI]

omit [T.ProductLaws] [HaveDiagLength] [r.Stamped] [r.M.R.IsDense] [r.M.R.FormComplete] in
theorem tendsto_gap_hatch (d : (duo T).pred X) :
    Tendsto (fun f => gap (r.sec w d) (A.hatch r.y w.prop d f) / f.mass)
      (drain A) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ he => Eventually.of_forall (fun f =>
    he.trans_le (div_nonneg (gap_nonneg ..) f.mass_nonneg)), fun ε he => ?_⟩
  filter_upwards [((A.gammaLaws r.y w.prop).leak d (half_pos he)).filter_mono
    (drain_le_thin A), pos A] with f h hf
  apply (div_lt_iff₀ hf).mpr
  rw [mul_comm ε]
  exact h.trans_lt (by gcongr; exact half_lt_self he)

variable [A.Unit] [LevelSourceAPI] [s.e.Valid]

theorem clean_red_lower (q : Profile T.K) (hc : r.Clean s (r.slot p X) (s.slot q X))
    {k : ℝ} (hd : T.SlopeLower r.y d k) :
    r.Clean s (r.red p d) (s.red q d) := by
  refine clean_of_broad (r.woven_red p d) (s.fits_red q d).le
    (max p.mass (p.mass-k)) (fun w hw => ?_)
  obtain ⟨hw,hk⟩ := max_lt_iff.mp hw
  have l := ((r.tendsto_gap_hatch w d).const_mul q.mass).add (hc w (p.mass_nonneg.trans_lt hw))
  rw [mul_zero, add_zero] at l
  refine dry_of_le (s.fits_red q d).bound l (Eventually.of_forall ?_)
  intro f
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (r.loss_red_le s w hw.le hd (sub_le_iff_le_add.mp hk.le) q f)
    f.mass_nonneg

variable [r.Score s] {q : LieQuotient T.K}

theorem clean_red (hp : Native q p)
    (hc : r.Clean s (r.slot p X) (s.slot (r.turn s p) X)) (d : (duo T).pred X) :
    r.Clean s (r.red p d) (s.red (r.turn s p) d) := by
  obtain ⟨a,l,_,slope,_⟩ := HaveVertical.canSmooth T r.y X
  have k (d : (duo T).pred X) := r.paired_red s (G := ⊤) (x := d) hp trivial
  refine clean_limit (a := fun n => r.red p (a n d)) (b := fun n => s.red (r.turn s p) (a n d))
    (k d) (fun n => k (a n d)) ?_ ?_
    (fun n => r.clean_red_lower s _ hc (slope n d))
  · have t := (r.continuous_red.tendsto (p,d)).comp (tendsto_const_nhds.prodMk_nhds (l d))
    exact t
  · have t := (s.continuous_red.tendsto (r.turn s p,d)).comp (tendsto_const_nhds.prodMk_nhds (l d))
    exact t

theorem leak_of_slot
    (h : ∀ {q p}, Native q p → ∀ X, r.Clean s (r.slot p X) (s.slot (r.turn s p) X)) :
    r.Leak s :=
  leak_of_red fun hp => r.clean_red s hp (h hp _)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
