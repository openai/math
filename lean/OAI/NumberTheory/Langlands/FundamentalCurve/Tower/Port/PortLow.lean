module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Porthole
import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.AddressMark
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat

import OAI.NumberTheory.Langlands.BaseAmbient

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal


namespace Port

variable [StageCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
variable (P : T.Port y i) (A : T.Atlas) [A.Valid]
    {w u : NNReal} {d : T.Z → ℝ} {f : Profile T.K}
open Ledger WireSys


/-- Transmission to a chamber mark. -/
private theorem through (ζ : P.Pt) (s : ℝ) (b : Profile T.K)
    {x u : (T.prod J).pred X}
    (hx : (T.const y).mem x)
    (hy : (P.e.F.bundle X).Rational (P.e.cut u))
    (h : (P.e.F.bundle X).sat (P.e.cut x) ≤
      (P.e.F.bundle X).sat (P.e.cut u) ⊔ P.lines.mask b (P.e.F.bundle X)) :
    (P.read ζ s).sp x ≤ (P.read ζ s).mark (P.lines.depth ζ b) X ⊔ (P.read ζ s).sp u := by
  have hx' := (P.e.clear_iff _).mpr hx
  have xr := Bundle.d_ne_bot.mp (hx' ▸ (by simp) : (P.e.F.bundle X).d (P.e.cut x) ≠ ⊥)
  let cutSp := P.v.canSpec.sp (-s) 0 (P.e.F.bundle X)
  let M := (P.v.reduce (-s) 0).sub (P.lines.mask b (P.e.F.bundle X))
  have incl : cutSp (P.e.cut x) ≤ M ⊔ cutSp (P.e.cut u) := by
    unfold M cutSp
    rw [sup_comm, Specialization.sp_of_sat _ _ _ xr, Specialization.sp_of_sat _ _ _ hy,
      ← (P.v.reduce_rightExact ..).sub_sup]
    exact (P.v.reduce ..).sub_mono h
  apply ((ζ.Q (-s) 0).toHom.mono incl).trans
  exact ((ζ.Q ..).app_sup ..).trans_le
    (sup_le_sup (P.lines.Q_mask P.address ζ _ _ b _).le le_rfl)

omit [B.Valid] [T.Valid] in
private theorem shift (f b : Profile T.K) :
    Integrable (fun ζ => |b (P.addr ζ) - f (P.addr ζ)|) P.law ∧
    ∫ ζ, |b (P.addr ζ) - f (P.addr ζ)| ∂P.law ≤ dist b f := by
  let a z := |b z - f z|
  have hi : Integrable a (kappa T.K) := (b.integrable.sub f.integrable).abs
  refine ⟨(P.mp.integrable_comp hi.restrict.aestronglyMeasurable).mpr hi.restrict, ?_⟩
  change ∫ ζ, a (P.addr ζ) ∂P.law ≤ _
  rw [← integral_map P.mp.measurable.aemeasurable, P.mp.map_eq]
  · rw [Profile.dist_eq]
    exact setIntegral_le_integral hi (Eventually.of_forall fun _ => abs_nonneg _)
  · rw [P.mp.map_eq]; exact hi.restrict.aestronglyMeasurable

attribute [local instance] Realization.atlas_valid

theorem low (q : Nat.Primes) (d : T.Z → ℝ) (hf : f.Jordan) :
    (P.e.focusPath A q).Low P.law (P.castRead d) (fun ζ => f (P.addr ζ))
      (fun u => A.kernel i u.property f) := by
  intro ε he
  obtain ⟨b, hb, cost, leak⟩ := P.d.leaks_jordan i P.hi A f hf 1 one_pos ε he
  obtain ⟨U,hU,c,hc,l⟩ := Profile.eventually_thin.mp leak
  filter_upwards [(P.e.focusPath_realized A q).frames, eventually_ge_atTop 1] with u fr hu
  have fix := A.kernel_const P.hi u.property f
  refine ⟨fix, ?_⟩
  filter_upwards [fr, (P.e.atlas A).label.source.eventually_focus u hU hc] with a ha thin
  have sent := l a (Profile.thin_one.mpr ⟨thin.support, thin.le⟩) _ hu u.property ha.rat
  rw [← Profile.dist_of_le hb] at cost
  refine ⟨_, (P.shift f b).1, (P.shift f b).2.trans cost, ?_⟩
  have ae : ∀ᵐ ζ ∂P.law, P.lines.depth ζ b = b (P.addr ζ) :=
    (P.address.depth_ae b).filter_mono (Measure.ae_smul_measure_le _)
  filter_upwards [ae] with ζ hz
  rw [← hz]
  exact P.through ζ _ b fix ha.rat sent

end Port
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
