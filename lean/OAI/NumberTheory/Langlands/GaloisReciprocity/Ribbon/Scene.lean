module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon.Lineup
public import OAI.NumberTheory.Langlands.BlochKato.Phi.Formula
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots.SlotLattice
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Moments
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse.LongPulse
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# One scene and the price quoted
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Langlands.BlochKato

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon

open _root_.MeasureTheory ArithmeticIntersections Price Phi Probe Pressure
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}
variable {K : GField} {D : Hub} {b : Glimmer D}

open ProbabilityTheory

/-- Clipped second moment and all pair laws accurate. -/
structure Accurate (f : ℝ → ℝ) (δ : ℝ) : Prop where
  sq : |m2 f - 1| ≤ δ
  pair (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] :
    MeasurePreserving Prod.fst μ (gaussianReal 0 1) →
    MeasurePreserving Prod.snd μ (gaussianReal 0 1) →
    |(∫ z, f z.1 * f z.2 ∂μ) - ∫ z, z.1 * z.2 ∂μ| ≤ δ

open Filter in
lemma eventually_accurate {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop,
      ∀ η ≤ R⁻¹, ∀ {f}, Clip f R η → Accurate f δ := by
  filter_upwards [eventually_m2 hδ,
    eventually_covariance (Ω := ℝ × ℝ) 1 hδ] with R hs hp η he f hf
  exact ⟨hs _ he hf, fun _ _ hx hy => hp _ he hf hx hy le_rfl le_rfl⟩

variable {B : Base} [B.R.Full]

def Tagged (P : Panel B.R b.J) (K : GField) : Prop :=
  ∀ {i j : b.J}, label K i = label K j → P.raw i = P.raw j

lemma Tagged.mono {P : Panel B.R b.J} (h : Tagged P F) (inc : F ≤ K) : Tagged P K := by
  intro i j e
  exact h (by rw [← label_res inc, e, label_res])

structure Scene (B : Base) [B.R.Full] (b : Glimmer D) (K : GField) where
  L : Lineup b K
  S : Mixed.Spindle B.R
  P : Panel B.R b.J
  f : ℝ → ℝ
  R : ℝ
  η : ℝ
  T : ℝ
  N : ℕ
  r : ℝ
  w : ℝ
  δ : ℝ

namespace Scene
variable (s : Scene B b K)

abbrev W : Wheel B K :=
  ⟨s.S.X s.w, s.P.E, s.S.slot s.w K, s.w⟩

def θ (k : Fin s.N) := Annuli.Baseline.shift s.T s.N k

def cap : ℝ := s.r * (2 * s.T + s.R)

def ticket (k : Fin s.N) (f : ℝ → ℝ) (g : K.G) : Ticket s.W.Y :=
  ⟨s.P.raw (s.L.j g), fun t => s.r * (s.θ k + f t)⟩

def price (k : Fin s.N) (f : ℝ → ℝ) : ℝ :=
  (s.W.Z.height (s.W.total s.L.lane (s.ticket k f))).toReal

structure Good : Prop where
  lineup : s.L.Good
  spindle : s.S.Valid B.pal Set.univ 1
  basic : s.P.Basic
  tagged : Tagged s.P K
  clip : Clip s.f s.R s.η
  fin : (Set.range s.f).Finite
  accurate : Accurate s.f s.δ
  size : s.R ≤ s.T
  num : 0 < s.N
  pos : 0 < s.r
  fit : s.cap * ∑ g, (s.L.lane g).mass < s.w

namespace Good
variable {s} (G : s.Good)
include G

lemma nonneg : 0 ≤ s.R := (abs_nonneg _).trans (G.clip.le 0)

lemma error : 0 ≤ s.δ := (abs_nonneg _).trans G.accurate.sq

lemma T_nonneg : 0 ≤ s.T := G.nonneg.trans G.size

lemma bounds (k : Fin s.N) : s.R ≤ s.θ k ∧ s.θ k ≤ 2 * s.T := by
  unfold θ Annuli.Baseline.shift
  have ht := G.T_nonneg
  have hn : (0 : ℝ) < s.N := by exact_mod_cast G.num
  refine ⟨G.size.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  rw [two_mul]
  refine add_le_add le_rfl ?_
  rw [← mul_div_assoc, div_le_iff₀ hn, mul_comm s.T]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) ht

lemma shape : Phi.Shape s.L.lane s.W.w s.cap where
  trackGood g := (G.lineup.step g).trackGood
  label hz := (G.lineup.occupied hz).1
  nonneg := mul_nonneg G.pos.le (add_nonneg (by linarith [G.T_nonneg]) G.nonneg)
  fit := G.fit

lemma width : 0 ≤ s.w := G.shape.pos.le

lemma wheel : s.W.Good :=
  ⟨(G.spindle.holds G.width).active (Set.mem_univ K), G.basic.neutral, G.basic.unit⟩

lemma ramp {x : ℝ} (hx : |x| ≤ s.R) (k : Fin s.N) :
    s.r * (s.θ k + x) ∈ Set.Icc 0 s.cap :=
  ⟨mul_nonneg G.pos.le (by linarith [(abs_le.mp hx).1, (G.bounds k).1]),
    mul_le_mul_of_nonneg_left (add_le_add (G.bounds k).2 (abs_le.mp hx).2) G.pos.le⟩

lemma tickets (k) : Tickets s.cap (s.ticket k s.f) := by
  intro g
  refine ⟨G.basic.clear _, fun _ _ h => mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (G.clip.mono h)) G.pos.le, ?_, fun t => G.ramp (G.clip.le t) k⟩
  exact (G.fin.image (fun t => s.r * (s.θ k + t))).subset
    (by rintro _ ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩)

lemma base_bounds (k : Fin s.N) :
    Bounds s.cap (fun _ : K.G => s.r * (s.θ k + 0)) :=
  fun _ => G.ramp (by simpa using G.nonneg) k

lemma base (k) : Tickets s.cap (s.ticket k 0) :=
  fun g => ⟨G.basic.clear _, fun _ _ _ => le_rfl,
    (show (Set.range (fun _ : ℝ => s.r * (s.θ k + 0))).Finite from Set.finite_range_const),
    fun _ => G.base_bounds k g⟩

open scoped Classical

def Fiber (s : Scene B b K) (h : F ≤ K) (i : b.J) :=
  Finset.univ.filter (fun g => GField.res h g = label F i ∧ s.L.u g ≠ 0)

variable {M : GField} {n : ℕ} (inc : M ≤ F) (desc : b.Descends M F n) (h : F ≤ K)
  {a : b.J → Profile F.G} (pat : b.Pattern a)
include inc desc pat

lemma refine_lane (i : b.J) (u : ℝ≥0) :
    Mixed.refineSlot h (u • a i) =
      (Fiber s h i).sup (fun g => u • s.L.lane g) := by
  have e z :
      Mixed.refineSlot h (u • a i) z =
        if GField.res h z.2 = label F i then (u • s.L.lane z.2) z else 0 := by
    rw [Mixed.refineSlot_apply, Profile.smul_apply, pat i,
      Profile.smul_apply, G.lineup.lane, ite_eq_left rfl]
    by_cases hi : GField.res h z.2 = label F i
    · rw [G.lineup.read_over inc desc hi]
      unfold label at *
      simp [hi, Glimmer.dose]
    · unfold label at *
      simp [hi]

  apply le_antisymm
  · intro z
    rw [e]
    split
    · rename_i hz
      by_cases hu : s.L.u z.2 = 0
      · rw [Profile.smul_apply, G.lineup.lane, ite_eq_left rfl, hu, mul_zero, mul_zero]
        exact Profile.nonneg_apply ..
      exact Finset.le_sup (f := fun g => u • s.L.lane g)
        (show z.2 ∈ Fiber s h i by simp [Fiber, hz, hu]) z
    · exact Profile.nonneg_apply ..
  · refine Finset.sup_le (fun g hg z => ?_)
    by_cases he : z.2 = g
    · subst g
      rw [e, ite_eq_left (Finset.mem_filter.mp hg).2.1]
    · rw [Profile.smul_apply, G.lineup.lane, ite_eq_right he, mul_zero]
      exact Profile.nonneg_apply ..

lemma slot_bridge (i : b.J) (u : ℝ≥0) :
    s.S.slot s.w F (u • a i) =
      ⨆ g ∈ Fiber s h i, s.W.S (u • s.L.lane g) := by
  have ref : s.W.S (Mixed.refineSlot h (u • a i)) = _ :=
    (G.spindle.holds G.width).refine (Set.mem_univ _) (Set.mem_univ _) h _
  rw [← ref, G.refine_lane inc desc h pat, G.wheel.hs.slot_finset_sup,
    Finset.sup_eq_iSup]

include h in
lemma quote (tag : Tagged s.P F) (k) (f) :
    Glimmer.quote s.S a s.P s.r (s.θ k) s.w f = s.price k f := by
  let pair := Sb.pair s.W.X.gen s.W.Y.gen
  let term g i t := pair.rect
    (s.W.S ((s.r * (s.θ k + f t)).toNNReal • s.L.lane g)) ((s.P.raw i).ge t)
  unfold Glimmer.quote
  simp_rw [G.slot_bridge inc desc h pat, ← Sb.rect_eq_tensor, IndepPair.iSup_rect]
  suffices (⨆ i, ⨆ t, ⨆ g ∈ Fiber s h i, term g i t) =
      ⨆ g, ⨆ t, term g (s.L.j g) t by
    exact congrArg (fun x => (s.W.Z.height x).toReal) this
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun t => iSup_le fun g => iSup_le fun hg =>
      le_iSup_of_le g (le_iSup_of_le t ?_)
    obtain ⟨hr, hu⟩ := (Finset.mem_filter.mp hg).2
    have e : label F (s.L.j g) = label F i := by
      rw [← label_res h, G.lineup.name hu, hr]
    simp [term, tag e]

  · refine iSup_le fun g => iSup_le fun t => ?_
    by_cases hu : s.L.u g = 0
    · have e : s.L.lane g = 0 := by ext; simp [G.lineup.lane, hu]
      unfold term
      rw [e, smul_zero, G.wheel.hs.slot_zero, IndepPair.bot_rect]
      exact bot_le
    have hg : g ∈ Fiber s h (s.L.j g) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← label_res h, G.lineup.name hu], hu⟩
    exact le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le hg le_rfl)))

end Good
end Scene
end OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon

/-!
# Predicting ticket prices: archimedean side
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon

open _root_.MeasureTheory ArithmeticIntersections Price Phi Probe Pressure
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}
variable {K : GField} {D : Hub} {b : Glimmer D}
variable {B : Base} [B.R.Full]

def chordCost (b : Glimmer D) := b.m.arch 1 - b.m.arch 0

def archCost (b : Glimmer D) := b.m.arch 0 + b.m.arch 1

abbrev logRD (K : GField) := Real.log (NumberField.rootDiscr K)

def cost (b : Glimmer D) (K : GField) :=
  archCost b + logRD K * b.m.energy

lemma chord_nonneg (hb : b.m.toPulse.Basic) : 0 ≤ chordCost b := by
  rw [chordCost, hb.arch_sub]
  refine setIntegral_nonneg measurableSet_Ioi fun x (hx : 0 < x) =>
    mul_nonneg ?_ (hb.corr_re_nonneg _)
  rw [← Complex.ofReal_one, gapFn_real]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))

namespace Scene.Good
open ProbabilityTheory
variable {s : Scene B b K} (G : s.Good)
include G

lemma lane_track (g) : track (s.L.lane g) g =
    fun x => (s.L.u g : ℂ) * b.m.f x := by
  ext x
  simp [track, G.lineup.lane, Pulse.f]
  ring

lemma diag_eq (g) :
    Phi.diag s.L.lane g = cost b K * s.L.u g ^ 2 := by
  rw [Phi.diag, G.lane_track, diag_scale]
  congr 1
  simp only [archDiag, cost, logRD, archCost, Pulse.arch, Pulse.energy, Pulse.corr,
    Complex.add_re]
  ring

lemma kernel_eq (g h) :
    kernel s.L.lane g h = chordCost b * (s.L.u g * s.L.u h) := by
  rw [kernel, G.lane_track, G.lane_track, chord_scale]
  congr 1
  simp [archChord, chordCost, Pulse.arch, Pulse.corr]
  ring

lemma mean (k g) :
    (s.ticket k s.f g).mean = (s.ticket k 0 g).mean := by
  have h := ((G.clip.watt 1).shifted (s.θ k)).eqn
  simp [ticket, Ticket.mean, G.basic.law, integral_const_mul, h]

lemma square (k g) :
    (s.ticket k s.f g).m2 - (s.ticket k 0 g).m2 = s.r ^ 2 * m2 s.f := by
  have h := ((G.clip.watt 1).square (s.θ k)).eqn
  simp [ticket, Ticket.m2, G.basic.law, mul_pow, integral_const_mul, h, varianceOf_one]
  ring

lemma pair_bound (g h) (k)
    (hq : 0 ≤ (s.P.raw (s.L.j g)).pair (s.P.raw (s.L.j h))) :
    -(s.r ^ 2 * s.δ) ≤ (s.ticket k s.f g).pair (s.ticket k s.f h) -
      (s.ticket k 0 g).pair (s.ticket k 0 h) := by
  let x := s.P.raw (s.L.j g)
  let y := s.P.raw (s.L.j h)
  let μ := x.pairLaw y
  have hx : MeasurePreserving Prod.fst μ (gaussianReal 0 1) :=
    ⟨measurable_fst, by simpa [μ, x, G.basic.law] using (x.realizes_fst y).law.symm⟩
  have hy : MeasurePreserving Prod.snd μ (gaussianReal 0 1) :=
    ⟨measurable_snd, by simpa [μ, y, G.basic.law] using (x.realizes_snd y).law.symm⟩

  have : IsProbabilityMeasure μ :=
    ⟨by simpa using hx.measure_preimage MeasurableSet.univ.nullMeasurableSet⟩
  let c := ∫ z, s.f z.1 * s.f z.2 ∂μ
  have hc : -s.δ ≤ c := by
    have e := (abs_le.mp (G.accurate.pair μ hx hy)).1
    change 0 ≤ ∫ z, z.1 * z.2 ∂μ at hq
    exact e.trans (sub_le_self _ hq)
  have wx := (G.clip.watt 1).comp hx
  have wy := (G.clip.watt 1).comp hy
  have hc' : (s.ticket k s.f g).pair (s.ticket k s.f h) =
      (s.r * s.θ k) ^ 2 + s.r ^ 2 * c := by
    have e := (wx.affine_mul wy (wx.product wy)
      (s.r * s.θ k) s.r (s.r * s.θ k) s.r).eqn
    simpa only [← mul_add, ← sq] using! e
  have h0 : (s.ticket k 0 g).pair (s.ticket k 0 h) = (s.r * s.θ k) ^ 2 := by
    change ∫ _z, s.r * (s.θ k + 0) * _ ∂μ = _
    simp [ticket, sq]
  rw [hc', h0, add_sub_cancel_left, ← mul_neg]
  exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

lemma chord {c : AbsGal ℚ} (hc : Sunset c) (σ) {g h}
    (adj : nbr (K.proj c) g σ = h)
    (hg : s.L.u g ≠ 0) (hh : s.L.u h ≠ 0) :
    s.L.u h = s.L.u g ∧ 0 ≤ (s.P.raw (s.L.j g)).pair (s.P.raw (s.L.j h)) := by
  obtain ⟨d, hd, e⟩ := hc.step K σ
  have eq : label K (d * (s.L.j g : AbsGal ℚ)) = h := by
    rw [label, map_mul, mul_inv_rev, e, inv_inv]
    change label K (s.L.j g) * _ = _
    rw [G.lineup.name hg]
    exact adj
  have hm : d * (s.L.j g : AbsGal ℚ) ∈ b.J := by
    by_contra hn
    exact hh ((congrArg s.L.u eq.symm).trans (G.lineup.off hn))
  have dm : d ∈ b.J := by
    simpa using b.J.mul_mem hm (b.J.inv_mem (s.L.j g).property)
  let d' : b.J := ⟨d, dm⟩
  have cd : Chord d' := hd
  change label K (d' * s.L.j g : b.J) = h at eq
  constructor
  · exact (congrArg s.L.u eq.symm).trans <| (G.lineup.read _).trans <|
      (congrArg _ (G.lineup.valid.chord_invar cd _)).trans (G.lineup.amp hg)
  · rw [G.tagged ((G.lineup.name hh).trans eq.symm)]
    exact G.basic.chord cd _

lemma cross {c : AbsGal ℚ} (hc : Sunset c) (σ) {g h}
    (adj : nbr (K.proj c) g σ = h) (k) :
    -(s.r ^ 2 * (chordCost b * s.δ) * s.L.u g ^ 2) ≤
      kernel s.L.lane g h * (s.ticket k s.f g).pair (s.ticket k s.f h) -
      kernel s.L.lane g h * (s.ticket k 0 g).pair (s.ticket k 0 h) := by
  have hn := chord_nonneg G.lineup.pulse
  rw [← mul_sub, G.kernel_eq]
  by_cases hg : s.L.u g = 0
  · simp [hg]
  by_cases hh : s.L.u h = 0
  · have := G.error
    rw [hh, mul_zero, mul_zero, zero_mul]
    exact neg_nonpos.mpr (by positivity)
  obtain ⟨e, hp⟩ := G.chord hc σ adj hg hh
  rw [e, ← sq]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (G.pair_bound g h k hp)
      (mul_nonneg hn (sq_nonneg _)))

lemma arch {c : AbsGal ℚ} (hc : Sunset c) (k) :
    predict s.L.lane s.w (K.proj c) (s.ticket k s.f) -
      predict s.L.lane s.w (K.proj c) (s.ticket k 0) ≤
    (s.r ^ 2 * (cost b K * m2 s.f + chordCost b * s.δ) * density b) / 2 := by
  simp only [predict, G.mean]
  rw [add_sub_add_left_eq_sub, ← sub_div, ← Finset.expect_sub_distrib,
    ← G.lineup.avg, Finset.mul_expect]
  refine div_le_div_of_nonneg_right (Finset.expect_le_expect fun g _ => ?_) (by norm_num)
  rw [sub_sub_sub_comm, ← mul_sub, G.square, G.diag_eq, ← Finset.expect_sub_distrib]
  have h := Finset.expect_le_expect (fun σ (_ : σ ∈ Finset.univ) =>
    G.cross hc σ (g := g) rfl k)
  rw [Fintype.expect_const] at h
  exact le_trans (sub_le_sub_left h _) (le_of_eq (by ring))

end Scene.Good
end OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon
