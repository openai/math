module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Port.PortLow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.VerticalBook
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.ArcCov
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcMetric
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.Transport.ArcTransport
import OAI.NumberTheory.Langlands.Profile.ConvDense
import OAI.NumberTheory.Langlands.Profile.Conv
import OAI.NumberTheory.Langlands.WireSys.Estimates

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


variable (q : Nat.Primes) (fit : P.Fits w d)

/-- Upgrade by profile continuity. -/
private theorem close (hf : f.mass ≤ w)
    (j : Profile T.K → (T.prod J).pred (X ⊗ₒ A.tapeWire w)) (x : (T.prod J).pred X)
    (C D : ℝ) (est : ∀ g : Profile T.K, g.mass ≤ w →
      dist (j g) (j f) ≤ C * dist g f * D)
    (hj : ∀ g : Profile T.K, g.mass ≤ w → g.Jordan →
      (P.lit A q fit).Drop (j g) g x) :
    (P.lit A q fit).Drop (j f) f x := by
  obtain ⟨k,hk,_,_,_,lim,_⟩ := Profile.exists_approx_identity (G := T.K)
  let g (n) := (k n).convolve f
  have le n : (g n).mass ≤ w := by simpa [g, hk] using hf
  have δ := tendsto_iff_dist_tendsto_zero.mp (lim f)
  refine (P.lit A q fit).drop_limit
    (fun n => hj _ (le n) (Eventually.of_forall fun _ =>
      (Profile.continuous_convolve ..).continuousAt))
    ?_ tendsto_const_nhds (fun _ => (g _).integrable.sub f.integrable) ?_
  · have v := (δ.const_mul C).mul_const D
    rw [mul_zero, zero_mul] at v
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => est _ (le n)) v)
  · simpa only [Profile.dist_eq, Real.norm_eq_abs] using δ

private theorem book_drop {a : J} (bj : Atlas.Book i (A.page a i)) (hf : f.mass ≤ w)
    (x y' : (T.prod J).pred X)
    (h : ∀ g : Profile T.K, g.mass ≤ w →
      (P.e.focusPath A q).Low P.law (P.castRead d) (fun ζ => g (P.addr ζ)) (A.page a i g).K →
      (P.lit A q fit).Drop ((A.arc a i).wCut w g x) g y') :
    (P.lit A q fit).Drop ((A.arc a i).wCut w f x) f y' :=
  P.close A q fit hf (fun g => (A.arc a i).wCut w g x) y'
    (A.arc a i).mult ((T.prod J).mass X - rk x)
    (fun g hg => by
      simpa only [Profile.dist_eq, Real.norm_eq_abs] using
        (bj.valid.ready hg).dist_wCut_date_le (bj.valid.ready hf) x)
    fun g hg j => h g hg (by
      rw [funext (bj.kernel g)]
      exact P.low A q d j)

/-- Full incidence after the diagonal page has been constructed. -/
theorem drop_all (bj : Atlas.Book i (A.page y i)) (hf : f.mass ≤ w)
    (x : (T.prod J).pred X) :
    (P.lit A q fit).Drop ((A.arc y i).wCut w f x) f x :=
  P.book_drop A q fit bj hf x x fun _ hg lo =>
    (P.lit A q fit).drop_all (bj.holds _) (bj.travels _ q) hg rfl lo
      (P.e.focusPath_thin A q) x

theorem drop_const (hf : f.mass ≤ w) {x : (T.prod J).pred X} (hx : (T.const y).mem x) :
    (P.lit A q fit).Drop ((T.prod J).ten.cyl (A.tapeWire w) x) f x := by
  let c u := (T.prod J).ten.cyl (A.tapeWire u) x
  refine P.close A q fit hf (fun _ => c w) x 0 0 (by simp) fun g hg j => ?_
  refine (P.lit A q fit).opened.arrives (a := c) ?_ (P.low A q d j) ?_ ?_
  · intro ε he
    exact Eventually.of_forall fun _ => ⟨(T.const y).cyl _ hx, Eventually.of_forall fun _ =>
      (gap_eq_zero.mpr le_sup_left).trans_le
        (mul_nonneg (sub_nonneg.mpr ((T.prod J).rk_le_mass _)) he.le)⟩
  · filter_upwards [eventually_ge_atTop w] with u hu
    have v := (A.vertical_book i).valid
    rw [← v.kernel]
    apply top_unique (((T.prod J).lcyl_le_lcyl_iff (by rw [mass_unit]; exact zero_lt_one) ..).mp _)
    rw [TensorPP.lcyl_sup, TensorPP.lcyl_map, TensorPP.lcyl_top, TensorPP.lcyl_top]
    exact ((v.transport hg hu q).fills _).ge
  · refine Eventually.of_forall fun _ => le_sup_of_le_left ?_
    exact ((T.prod J).ten.map_cyl_le ..).trans (by simp [c])

theorem complete (hf : P.Fits w f) : (P.lit A q hf).Complete :=
  fun _ => ⟨_, P.drop_const A q hf hf.1.fits (T.const y).bot⟩

end Port
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
