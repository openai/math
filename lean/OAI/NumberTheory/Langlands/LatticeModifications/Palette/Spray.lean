module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palette.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.Palette.Color
public import OAI.NumberTheory.Langlands.LatticeModifications.Palette.Pixels
import OAI.NumberTheory.Langlands.GaussianPair
import OAI.NumberTheory.Langlands.LatticeModifications.Palette.Arc
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles

@[expose] public section

noncomputable section

/-!
# Combining Gaussian pair laws
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palette

open _root_.MeasureTheory ProbabilityTheory

variable {μ ν : Measure (ℝ × ℝ)} {v w c v' w' c' : ℝ}

private def q (v w c a b : ℝ) :=
  a ^ 2 * v + b ^ 2 * w + 2 * a * b * c

private theorem criterion (h : ∀ a b, 0 ≤ q v w c a b ∧
    μ.map (fun x => a*x.1 + b*x.2) = gaussianReal 0 (q v w c a b).toNNReal) :
    GaussianPair μ v w c := by
  have hg : IsGaussian μ :=
    Gaussian.of_pair fun a b => by rw [(h a b).2]; infer_instance
  have hm (a b : ℝ) : ∫ x, a*x.1 + b*x.2 ∂μ = 0 := by
    have hh := integral_id_gaussianReal (μ := 0) (v := (q v w c a b).toNNReal)
    rwa [← (h a b).2, integral_map (by fun_prop) (by fun_prop)] at hh
  have hv (a b : ℝ) : variance (fun x => a*x.1 + b*x.2) μ = q v w c a b := by
    rw [← variance_id_map (by fun_prop), (h a b).2, variance_id_gaussianReal]
    exact Real.coe_toNNReal _ (h a b).1
  have hs a b := variance_of_integral_eq_zero (by fun_prop) (hm a b)
    |>.symm.trans (hv a b)
  let d := ∫ x, x.1*x.2 ∂μ
  have hp : GaussianPair μ v w d :=
    ⟨hg, by simpa using hm 1 0, by simpa using hm 0 1,
      by simpa [q] using hs 1 0, by simpa [q] using hs 0 1, rfl⟩
  have : d = c := by
    have hh := hv 1 1
    rw [hp.variance_linear] at hh
    unfold q at hh
    linarith only [hh]
  exact this ▸ hp

theorem pair_conv (h : GaussianPair μ v w c) (h' : GaussianPair ν v' w' c') :
    GaussianPair (μ ∗ ν) (v+v') (w+w') (c+c') := by
  have := h.prob
  have := h'.prob
  apply criterion
  intro a b
  rw [show q (v+v') (w+w') (c+c') a b = q v w c a b + q v' w' c' a b by unfold q; ring]
  have h₁ := h.quadratic_nonneg a b
  have h₂ := h'.quadratic_nonneg a b
  let f : ℝ × ℝ →L[ℝ] ℝ :=
    a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨add_nonneg h₁ h₂, ?_⟩
  have he : (μ ∗ ν).map (fun x => a*x.1 + b*x.2) =
      μ.map (fun x => a*x.1 + b*x.2) ∗ ν.map (fun x => a*x.1 + b*x.2) :=
    Measure.map_conv_continuousLinearMap f
  unfold q
  rw [he, h.map_linear, h'.map_linear, gaussianReal_conv_gaussianReal, add_zero,
    Real.toNNReal_add h₁ h₂]

theorem pair_matrix (h : GaussianPair μ v w c) (r s t u : ℝ) :
    GaussianPair (μ.map (fun x => (r*x.1 + s*x.2, t*x.1 + u*x.2)))
      (r^2*v + s^2*w + 2*r*s*c) (t^2*v + u^2*w + 2*t*u*c)
      (r*t*v + s*u*w + (r*u+s*t)*c) := by
  apply criterion
  intro a b
  have he : q (q v w c r s) (q v w c t u) (r*t*v + s*u*w + (r*u+s*t)*c) a b =
      q v w c (a*r+b*t) (a*s+b*u) := by unfold q; ring
  unfold q at *
  rw [he]
  refine ⟨h.quadratic_nonneg .., ?_⟩
  rw [Measure.map_map (by fun_prop) (by fun_prop), ← h.map_linear]
  congr 1
  ext
  simp only [Function.comp_apply]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Palette

/-!
# Sewing local success tests

Replacing true tangent score by a synthetic one, `Near` charges the
variance minus covariance (half squared distance), requiring equal
variances and joint Gaussianity.

`Spray`: on one sample, the color against synthetic score gives a
Gaussian pair law.

Sew many such sprays in different axes. Obtain a color decoding all
tests; per sample in this tile, its distribution against the aggregate
synthetic score follows the independent-block recipe `canvas`.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palette

open _root_.MeasureTheory ProbabilityTheory EN Mesh

variable {L M N : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]

def Near (v e : ℝ) (x y : Score2 L) : Prop :=
  ∃ c, v - c ≤ e ∧ GaussianPair (y.pairLaw x) v v c

theorem pair_tensor (P : IndepPair L M N) {x y : Score2 L} {X Y : Score2 M}
    {v w c v' w' c' : ℝ}
    (h : GaussianPair (x.pairLaw y) v w c)
    (h' : GaussianPair (X.pairLaw Y) v' w' c') :
    GaussianPair ((P.tensor2 x X).pairLaw (P.tensor2 y Y)) (v+v') (w+w') (c+c') := by
  rw [IndepPair.toScore_tensor2, IndepPair.toScore_tensor2, P.pairLaw_tensor]
  exact pair_conv h h'

theorem Near.tensor (P : IndepPair L M N) {x y : Score2 L} {X Y : Score2 M}
    {v w e d : ℝ} (h : Near v e x y) (h' : Near w d X Y) :
    Near (v+w) (e+d) (P.tensor2 x X) (P.tensor2 y Y) := by
  obtain ⟨c,hc,hp⟩ := h
  obtain ⟨t,ht,hq⟩ := h'
  exact ⟨c+t, by linarith only [hc,ht], pair_tensor P hp hq⟩

variable {K : LabelKit} {G : Geo K} {X : Type} {u : Riff G X}

theorem Plate.near (P : Plate u) (i) :
    Near (u.beam i).variance 0 (P.light i) (P.light i) := by
  have h := P.c.pair (P.light_mem i) (P.light_mem i)
  rw [pairing_self, P.variance] at h
  exact ⟨_, (sub_self _).le, h⟩

def Spray (P : Plate u) (color : Color ℝ P.L) (i : X) (c e : ℝ) : Prop :=
  ∃ y : Score2 P.L, Near (u.beam i).variance e (P.light i) y ∧
    GaussianPair (color.ink y) (u.beam i).variance 1 c

variable (W : Wand G X) {ι : Type} [Fintype ι]
variable (extra : Riff G X) (block : ι → Riff G X) (I : Set X) (c : X → ι → ℝ) (e : ι → ℝ)

private def spot (d : Color ℝ L) (j : ι) : Color (ι → ℝ) L :=
  ⟨d.grade, dash j ∘ d.read, (measurable_dash _).comp d.meas⟩

omit [CutOK L] [Fintype ι] in
private theorem ink_spot (d : Color ℝ L) (j : ι) (F : Score L) :
    (spot d j).ink F = (d.ink F).map (mark j) := by
  exact (Measure.map_map (measurable_mark j)
    (measurable_fst.prodMk (d.meas.comp measurable_snd))).symm

private theorem fold
    (hs : ∀ j, ∃ d, ∀ i ∈ I, Spray (W.p (block j)) d i (c i j) (e j)) (s : Finset ι) :
    ∃ v : Riff G X, v.song = extra.song + ∑ j ∈ s, (block j).song ∧
      ∃ d : Color (ι → ℝ) (W.p v).L, ∀ i ∈ I,
        ∃ y μ, Near (v.beam i).variance (∑ j ∈ s, e j) ((W.p v).light i) y ∧
          d.ink y = canvas μ (extra.beam i).variance s ∧
          ∀ j, GaussianPair (μ j) ((block j).beam i).variance 1 (c i j) := by
  classical
  choose b hb using hs
  choose z hz hp using fun j i hi => hb j i hi
  let μ i hi j := (b j).ink (z j i hi)
  have prob i hi j : IsProbabilityMeasure (μ i hi j) := (hp j i hi).prob
  suffices ∃ v : Riff G X, v.song = extra.song + ∑ j ∈ s, (block j).song ∧
      ∃ d : Color (ι → ℝ) (W.p v).L, ∀ i (hi : i ∈ I),
        ∃ y, Near (v.beam i).variance (∑ j ∈ s, e j) ((W.p v).light i) y ∧
          d.ink y = canvas (μ i hi) (extra.beam i).variance s by
    obtain ⟨v,hv,d,hd⟩ := this
    refine ⟨v,hv,d,fun i hi => ?_⟩
    obtain ⟨y,hy,h⟩ := hd i hi
    exact ⟨y, μ i hi, hy, h, fun j => hp j i hi⟩
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨extra, by simp, Color.monoColor 0, fun i hi => ?_⟩
    have := prob i hi
    rw [Finset.sum_empty, canvas_empty]
    refine ⟨_, (W.p extra).near i, ?_⟩
    rw [Color.ink_monoColor, Plate.law]
  | @insert j s hj ih =>
    obtain ⟨v,hv,d,hd⟩ := ih
    obtain ⟨P,hP⟩ := W.mix (block j) v ((block j).tens v) rfl
    refine ⟨(block j).tens v, ?_, (spot (b j) j).mix P d, fun i hi => ?_⟩
    · rw [Riff.song_tens, hv, Finset.sum_insert hj, add_left_comm]
    have := prob i hi
    obtain ⟨y,hy,he⟩ := hd i hi
    rw [← hP, Finset.sum_insert hj]
    refine ⟨_, (hz j i hi).tensor P hy, ?_⟩
    rw [IndepPair.toScore_tensor2, Color.ink_mix, ink_spot, he, canvas_insert _ _ hj]

theorem sew (det : Riff G X)
    (hu : u.song = det.song + (extra.song + ∑ j, (block j).song))
    (hs : ∀ j, ∃ d, ∀ i ∈ I, Spray (W.p (block j)) d i (c i j) (e j)) :
    ∃ (v : Riff G X) (P : IndepPair (W.p det).L (W.p v).L (W.p u).L)
      (d : Color (ι → ℝ) (W.p v).L),
      (∀ i, P.tensor2 ((W.p det).light i) ((W.p v).light i) = (W.p u).light i) ∧
      (∀ i, (det.beam i).variance + (v.beam i).variance = (u.beam i).variance) ∧
      ∀ i ∈ I,
        ∃ y μ, Near (u.beam i).variance (∑ j, e j) ((W.p u).light i) y ∧
          (d.push P.rightHom).ink y =
            canvas μ ((det.beam i).variance + (extra.beam i).variance) Finset.univ ∧
          ∀ j, GaussianPair (μ j) ((block j).beam i).variance 1 (c i j) := by
  obtain ⟨v,hv,d,hd⟩ := fold W extra block I c e hs Finset.univ
  rw [← hv] at hu
  obtain ⟨P,hP⟩ := W.mix det v u hu.symm
  have var i : (det.beam i).variance + (v.beam i).variance = (u.beam i).variance := by
    simp only [← Riff.variance_song, hu, map_add]
  refine ⟨v,P,d,hP,var,fun i hi => ?_⟩
  obtain ⟨y,μ,hy,hμ,hp⟩ := hd i hi
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j => (hp j).prob
  have hn := ((W.p det).near i).tensor P hy
  rw [var, zero_add, hP] at hn
  refine ⟨_, μ, hn, ?_, hp⟩
  rw [IndepPair.toScore_tensor2, Color.ink_prepend, Plate.law, hμ,
    canvas_prepend μ (RayBeam.variance_nonneg _) (RayBeam.variance_nonneg _)]

end OAI.NumberTheory.Langlands.LatticeModifications.Palette

/-!
# Sprays on the individual blocks

Smooth row: use a normalized chord in score space instead of the
true light. Decode the normalized difference of endpoint scores.
This is exact joint Gaussian under synthetic light, covariance
nearly the row coordinate. Cone membership guarantees the mixed law
(real light and synthetic light) is also Gaussian, cheap for transfer.

Oscillator: no synthesis necessary. Mark with one score, log at a
chosen endpoint. Two-sided covariance test by Busemann slopes.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palette

open _root_.Filter _root_.MeasureTheory EN Mesh
open scoped _root_.Topology

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Decode signed difference, in standard deviation units. -/
def stripe (x y : Score2 L) : Color ℝ L :=
  Color.dual x y (fun p => -(dist x y)⁻¹*p.1 + (dist x y)⁻¹*p.2) (by fun_prop)

theorem ink_stripe (x y : Score2 L)
    (h : GaussianPair (x.pairLaw y) (dist x 0 ^ 2) (dist y 0 ^ 2) (pairing x y))
    (hn : dist x 0 = dist y 0) (hd : 0 < dist x y)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    GaussianPair ((stripe x y).ink (dilate a (interp x y t) : Score2 L))
      (dist (dilate a (interp x y t)) 0 ^ 2) 1 (a*(t-1/2)*dist x y) := by
  have rf := x.realizes_fst y
  have rs := x.realizes_snd y
  have hr := ((rf.scale (sub_nonneg.mpr ht')).add (rs.scale ht)).scale ha
  rw [dist_dilate_zero _ ha, mul_pow, flatTriangle_zero x y t ht ht',
    Score2.dilate_eq, Score2.interp_eq _ _ ht ht', Score2.toScore_scale,
    Score2.toScore_add, Score2.toScore_scale, Score2.toScore_scale,
    stripe, Color.ink_dual hr rf rs, Score.law_pairGrid]
  unfold pairing at h
  rw [hn] at h ⊢
  convert pair_matrix h (a*(1-t)) (a*t) (-(dist x y)⁻¹) (dist x y)⁻¹ using 1
  · simp only [mul_add, mul_assoc]
  · ring
  · field_simp
    ring
  · field_simp
    ring

variable {K : LabelKit} {G : Geo K} {X : Type} {u : Riff G X}

theorem smooth (P : Plate u) (l r i : X) (h0 : u.b = 0)
    (hv : ∀ j, (u.beam j).variance = (u.beam i).variance)
    {z : X → ℝ} {D h e : ℝ} (hz : |z i| ≤ D/2) (hl : z l = -(D/2)) (hr : z r = D/2)
    (hh : 0 ≤ h) (hhe : h ≤ e) (he : 4 * h * D ≤ e^2) (hD : 8 * e < D)
    {I : Set X} (ml : l ∈ I) (mr : r ∈ I) (mi : i ∈ I)
    (hd : ∀ j ∈ I, ∀ k ∈ I, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |dist ((u.beam j).point t) ((u.beam k).point t) - t * abs (z j - z k)| ≤ t*h) :
    ∃ c, |c - z i| ≤ 3 * e ∧
      Spray P (stripe (P.light l) (P.light r)) i c (2*e^2) := by
  have hn j : dist (P.light j) 0 = dist (P.light i) 0 :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [P.variance, P.variance, hv j])
  have bd j (hj : j ∈ I) k (hk : k ∈ I) : |dist (P.light j) (P.light k) - abs (z j - z k)| ≤ h := by
    apply le_of_tendsto (((P.light_lim h0 j k).sub_const _).abs)
    filter_upwards [hd j hj k hk, self_mem_nhdsWithin] with t ht (ht' : 0 < t)
    rwa [div_sub' ht'.ne', abs_div, abs_of_pos ht', div_le_iff₀' ht']
  have hD' : 0 < D := by linarith only [hh,hhe,hD]
  have hLR := bd l ml r mr
  rw [hl, hr, show -(D/2)-D/2 = -D by ring, abs_neg, abs_of_pos hD'] at hLR
  have pos : 0 < dist (P.light l) (P.light r) := by
    linarith only [(abs_le.mp hLR).1, hhe, hD, hD']
  have hL := (abs_le.mp (bd l ml i mi)).2
  have hR := (abs_le.mp (bd r mr i mi)).2
  rw [hl, abs_of_nonpos (sub_nonpos.mpr (abs_le.mp hz).1)] at hL
  rw [hr, abs_of_nonneg (sub_nonneg.mpr (abs_le.mp hz).2)] at hR
  obtain ⟨t,⟨ht,ht'⟩,a,ha,hY,hcost,hc⟩ :=
    chord _ _ _ hz hh hhe he hD (hn l) (hn r) hLR
      (by linarith only [hL]) (by linarith only [hR])
  let Y := dilate a (interp (P.light l) (P.light r) t)
  have ym := P.c.dilate_mem (P.c.convex (P.light_mem l) (P.light_mem r) ht ht') ha
  refine ⟨_, hc, Y, ?_, ?_⟩
  · have hp := P.c.pair ym (P.light_mem i)
    rw [hY, P.variance] at hp
    refine ⟨_, ?_, hp⟩
    rw [pairing, hY, P.variance]
    linarith only [pow_le_pow_left₀ dist_nonneg hcost 2]
  · rw [← P.variance, ← hY]
    exact ink_stripe _ _ (P.c.pair (P.light_mem l) (P.light_mem r))
      ((hn l).trans (hn r).symm) pos ha ht ht'

private theorem opp {Y : Type} [MetricSpace Y] [CAT0 Y] (ξ : Tits Y)
    (o x y : Y) (h : interp x y (1/2) = o)
    {a b : ℝ} (hx : Rates.Bias ξ o x a) (hy : Rates.Bias ξ o y b) :
    a + b ≤ 0 := by
  apply le_of_tendsto (Tendsto.add hx hy)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have he : interp (interp o x t) (interp o y t) (1/2) = o := by
    rw [← h]
    have e j (hj : 0 ≤ j) (hj' : j ≤ 1) :=
      interp_interp x y (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hj hj' ht.1.le ht.2
    have u := e 0 le_rfl zero_le_one
    have v := e 1 zero_le_one le_rfl
    rw [interp_zero] at u
    rw [interp_one] at v
    rw [u, v, interp_interp] <;> try linarith only [ht.1, ht.2]
    congr 1
    ring
  have hb := ξ.busemann_interp_le o (interp o x t) (interp o y t)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [he, ξ.busemann_self] at hb
  rw [← add_div, Rates.beta, Rates.beta]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hb]) ht.1.le

theorem swing (P : Plate u) (C : Chord (State G u.lab))
    (h : C.Good) (hb : C.b = u.b) :
    ∃ (d : Color ℝ P.L) (c : X → ℝ), (∀ i, Spray P d i (c i) 0) ∧
      ∀ i a, (C.Pos a 1 (u.beam i).dir → a ≤ c i - C.offset) ∧
             (C.Neg a 1 (u.beam i).dir → a ≤ C.offset - c i) := by
  have hd := h.pos
  let y := dilate C.d⁻¹ (P.c.log C.plus)
  have ym := P.c.dilate_mem (P.c.log_mem C.plus) (inv_nonneg.mpr hd.le)
  have yn : dist y 0 = 1 := by
    rw [dist_dilate_zero _ (inv_nonneg.mpr hd.le), P.c.dist_log, ← hb]
    exact inv_mul_cancel₀ hd.ne'
  refine ⟨⟨y, id, measurable_id⟩, fun i => pairing (P.light i) y, ?_, ?_⟩
  · intro i
    refine ⟨P.light i, P.near i, ?_⟩
    have hp := P.c.pair (P.light_mem i) ym
    rw [yn, one_pow, P.variance] at hp
    change GaussianPair (((P.light i).pairLaw y).map id) _ _ _
    rwa [Measure.map_id]
  intro i a
  have bias z : Rates.Bias (u.beam i).dir C.b z (pairing (P.c.log z) (P.light i)) := by
    rw [hb]; exact P.c.slope ..
  dsimp only [y]
  rw [pairing_comm, pairing_dilate _ _ (inv_nonneg.mpr hd.le), ← div_eq_inv_mul]
  constructor
  · intro hp
    rw [le_sub_iff_add_le, le_div_iff₀' hd]
    exact hp.trans ((one_mul _).le.trans (bias _).le)
  · intro hn
    rw [le_sub_comm, div_le_iff₀' hd]
    have ho := opp _ _ _ _ h.mid (bias _) (bias _)
    unfold Chord.Neg at hn
    linarith only [ho, hn, (bias C.minus).le]

end OAI.NumberTheory.Langlands.LatticeModifications.Palette
