module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Spark.OneLeak
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Deep
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Ignite
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CoverSlab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# From the vertical construction to a peeling sequence
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Ignites

open ArithmeticIntersections FundamentalCurve Filter
open scoped Topology

variable {B : Base} {T : Tower B}
    {c : Backdrop T} {A : T.Atlas}
    {e d : ℝ} {s : ℕ → c.Spark e} (h : c.Ignites A e s)

include h

theorem thin : Tendsto (fun n => (s n).f) atTop (Profile.thin T.K) :=
  (KernelSource.aims_const.mp h.aim).mono_right (A.label.source.focusing_one_le_thin _)

variable [B.Valid] [B.R.Ambient] [T.Valid] [SecondCountableTopology T.K]
    [A.Valid] [A.Unit] [ActiveTapeAPI]

omit [B.R.Ambient] in
private theorem bill (d : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, -((A.tape.T e).d (A.label.kernel e (s n).f)).toReal / (s n).m +
      d * ((s n).f.mass / (s n).m - 1) < e + η := by
  have hm := h.aim.moment_div_mass
  rw [TimeGroup.scale_one] at hm
  have ht := (((hm.const_mul e).add_const (η/2)).mul h.ratio).add
    ((h.ratio.sub_const 1).const_mul d)
  simp only [mul_one, sub_self, mul_zero, add_zero] at ht

  filter_upwards [h.aim.cheap (half_pos hη), h.aim.mass_pos, h.aim.moment_pos,
    ht.eventually (gt_mem_nhds (add_lt_add_right (half_lt_self hη) e))]
    with n hc hp hp' hn
  refine lt_of_le_of_lt (add_le_add ?_ le_rfl) hn
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (s n).pos.le
  change -((A.label.source.T e).d _).toReal ≤ _
  have hmu : A.label.source.mult = 1 := A.mult
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hp.ne',
    A.isTape.source_good.d_ker (s n).width.le, hmu, EReal.coe_one, one_mul,
    EReal.toReal_neg_eq, neg_neg, EReal.toReal_coe_ennreal]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans ?_
  rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (s n).width.le hp'.le)
    (mul_nonneg (half_pos hη).le hp.le))]

variable [c.Valid] [DeepDiagonalAPI]
    {x y : Bool} {r : T.Active y} [r.Valid]
    (δ : r.Diagonal) [δ.Good] (hne : x ≠ y)

private theorem catalyst {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ b ≤ (s n).g.pull c.q.proj, e - ε ≤ b.mass ∧
      δ.Through x hne A ((s n).g.pull c.q.proj) b (s n).f (s n).width.le := by
  obtain ⟨t, ht, hm, hu, hc⟩ := (Tower.Level.lie c.q).kiln_slab (s 0).width hε
  filter_upwards [h.thin.eventually hu, h.small.eventually (ge_mem_nhds ht)]
    with n hn hn'
  obtain ⟨a,ha⟩ := h.slab n
  obtain ⟨b,hb,hb',he⟩ := hc a _ hn'
  rw [ha]
  exact ⟨b, hb', he, c.kiln_deep A δ hne _ hb (c.slabLaw.regular ..) hm hn⟩

variable [KernelAPI] [PenaltyAPI] [RakeAPI] [r.R.Ambient]

include δ hne

theorem leak (hd : e ≤ d) {F H : Profile c.sky.G} (hf : F.mass ≤ d - e) (hh : H.mass < e)
    (hj : H.Jordan) :
    Tendsto (fun n => ((s n).seam A hd).leak F H) atTop (𝓝 0) := by
  have he := (s 0).width
  have hfh : (F + H).mass ≤ d := by rw [Profile.mass_add]; linarith only [hf,hh]
  have hj' : (H.pull c.q.proj).Jordan := by
    filter_upwards [(TimeGroup.kappa_preserving _ c.q.proj_surjective).quasiMeasurePreserving.ae hj]
      with z hz
    exact hz.comp (TimeGroup.map c.q.proj).continuous.continuousAt
  refine tendsto_order.mpr ⟨fun _ hx => .of_forall fun n =>
    hx.trans_le (div_nonneg (gap_nonneg ..) (s n).pos.le), fun ε hε => ?_⟩
  have heps : 0 < ε/3 := by positivity
  obtain ⟨b', hb', hm', hg'⟩ := δ.leaks_jordan x hne A _ hj' e he _ heps
  rw [H.mass_pull _ c.q.proj_surjective] at hm'
  filter_upwards [h.catalyst δ hne heps, h.thin.eventually hg', h.aim.height_ne_top,
    h.bill d heps] with n hn ht hr hen
  obtain ⟨_, hb, hm, hg⟩ := hn
  apply lt_of_le_of_lt ((s n).leak_le A hd δ hne hfh
    ((r.rational_kernel A he.le _).mpr hr) hb hb' hg (ht _ le_rfl _))
  linarith only [hm, hm', hen]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Ignites
