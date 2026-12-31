module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Predict
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.TangentLens
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess

/-! m-readings as matches to the passive high event. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

abbrev lens (B C : Box d.L) (t : Row) :=
  (d.T d.w).lensPair d.P t.2 ((d.deep B).depth t) C (d.g.D.shift t.1.2)

variable {B C : Box d.L}

theorem reads_near (h : d.g.Near B C) :
    ∀ᶠ t in d.samples B, (d.site B t).Reads d.w 1 C (d.g.D.shift t.1.2) :=
  (d.samples_reads (d.fit h)).mono fun _ a =>
    ⟨h.lens d.probe a.toLens,a.mem,d.fit h.symm,d.Dfit _⟩

variable {F G : Set d.M}

theorem glowPanel_lens (h : d.g.Near B C) (hf : MeasurableSet F) :
    ∀ᶠ t in d.samples B,
      d.glowPanel B C F t = (d.lens B C t).cell (Prod.snd ⁻¹' F) := by
  filter_upwards [d.reads_near (B := B) h] with t g
  rw [show Prod.snd ⁻¹' F = (univ : Set d.M) ×ˢ F by ext; simp,
    (d.valid _).lensPair_rect g MeasurableSet.univ hf,
    PMeter.cell_univ, (d.valid _).carrier (d.fit h.symm)]
  rfl

theorem glow_union (h : d.g.Near B C) (hf : MeasurableSet F) (hg : MeasurableSet G) :
    d.glow B C (F ∪ G) = d.glow B C F ⊔ d.glow B C G := by
  rw [glow,glow,glow, ← Page.hit_sup]
  apply Page.hit_eq_hit
  filter_upwards [d.glowPanel_lens (B := B) h (hf.union hg), d.glowPanel_lens (B := B) h hf,
    d.glowPanel_lens (B := B) h hg] with t a b c
  rw [Pi.sup_apply,a,b,c,preimage_union]
  exact PMeter.cell_union _ (measurable_snd hf) (measurable_snd hg)

theorem glow_inter (h : d.g.Near B C) (hf : MeasurableSet F) (hg : MeasurableSet G) :
    d.glow B C (F ∩ G) = d.glow B C F ⊓ d.glow B C G := by
  rw [glow,glow,glow, ← Page.hit_inf]
  apply Page.hit_eq_hit
  filter_upwards [d.glowPanel_lens (B := B) h (hf.inter hg), d.glowPanel_lens (B := B) h hf,
    d.glowPanel_lens (B := B) h hg] with t a b c
  rw [Pi.inf_apply,a,b,c,preimage_inter]
  exact PMeter.cell_inter _ (measurable_snd hf) (measurable_snd hg)

theorem rk_glow (h : d.g.Near B C) (hf : MeasurableSet F) :
    rk (d.glow B C F) = B.mass * C.mass * d.σ.real F := by
  apply (Page.mass_hit (d.glowPanel B C F)).unique
  apply (((d.deep B).depth_mass.mul_const _).mul_const _).congr
  filter_upwards [d.glowPanel_lens (B := B) h hf,d.reads_near (B := B) h] with t a g
  rw [a,(d.valid _).lensPair_rk_cell g (measurable_snd hf), d.weight,d.mult,one_mul,one_mul,
    ← (d.valid _).lensPair_map_snd g, map_measureReal_apply measurable_snd hf]

theorem gap_glow (h : d.g.Near B C) (hf : MeasurableSet F) (hg : MeasurableSet G) :
    gap (d.glow B C F) (d.glow B C G) = B.mass * C.mass * d.σ.real (F \ G) := by
  rw [gap, ← d.glow_inter h hf hg,d.rk_glow h hf,d.rk_glow h (hf.inter hg),
    ← mul_sub, ← measureReal_sdiff inter_subset_left (hf.inter hg)]
  rw [show F \ (F ∩ G) = F \ G by ext; simp]

theorem glow_univ (h : d.g.Near B C) :
    d.glow B C univ = (d.deep B).fixed _ (d.seat C) := by
  apply Page.hit_eq_hit
  filter_upwards [d.glowPanel_lens (B := B) h MeasurableSet.univ,d.reads_near (B := B) h] with t a g
  rw [a,preimage_univ,PMeter.cell_univ,(d.valid _).lensPair_carrier g]
  rfl

variable [WindowUp] [Weave]

abbrev ReadsGlow (m) (B C) (z : PMeter (d.duet d.w).Cut d.M) :=
  ∀ F, MeasurableSet F →
    Match (d.loss m B d.w d.stock) (z.cell F) (d.glow B C F)

/-- The m-reading of slots B,C (used when Near). -/
def reading (m : d.M) (B C : Box d.L) : PMeter (d.duet d.w).Cut d.M :=
  open Classical in
  if e : ∃ z, d.ReadsGlow m B C z then e.choose else ⊥

variable (m : d.M) [d.Visible]

theorem focus_pair (h : d.g.Near B C) :
    Focus (d.loss m B d.w d.stock) :=
  d.focus _ _ _ _ (d.fit h) (d.neutral _) (d.rank_pos _)


variable [d.Stable]

private theorem approx_match (hf : MeasurableSet F) {ε} (he : 0 < ε) :
    ∃ n, ∃ w : d.w ≤ n, ∃ c, (d.duet n).Clear c ∧
    ∀ B C, d.g.Near B C →
      error (d.loss m B d.w d.stock) (d.pred w c B C) (d.glow B C F) ≤ ε := by
  let R := d.width d.w
  have r : 0 < R := d.width_pos _
  let η := ε / 10 / R
  have p : 0 < η := by unfold η; positivity
  have inner {U} (h : MeasurableSet U) :
      ∃ S ⊆ U, IsCompact S ∧ R * d.σ.real (U \ S) ≤ η := by
    obtain ⟨S,a,b,c⟩ := h.exists_isCompact_sdiff_lt (measure_ne_top d.σ _)
      (ENNReal.ofReal_pos.mpr (div_pos p r)).ne'
    refine ⟨S,a,b,?_⟩
    rw [← le_div_iff₀' r]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top c.le).trans_eq
      (ENNReal.toReal_ofReal (div_pos p r).le)
  obtain ⟨S,s,cs,is⟩ := inner hf
  obtain ⟨T,t,ct,it⟩ := inner hf.compl
  obtain ⟨n,c,c',hc,hc',small⟩ := (Visible.collect m cs ct (disjoint_compl_right.mono s t) p).exists
  let w := hc.wide
  refine ⟨n,w,c,hc.clear, fun B C h => ?_⟩
  have fit := d.fit h
  have rank : rk (d.box d.w B C) ≤ rk (d.glow B C F) + rk (d.glow B C Fᶜ) := by
    rw [d.rk_glow h hf, d.rk_glow h hf.compl, measureReal_compl hf, probReal_univ,
      d.rk_box fit.le, seat, d.rk_slot (d.fit h.symm).le]
    exact le_of_eq (by ring)
  apply ((d.focus_pair m h).pair_bound (d.pred_le w c fit.le C)
    (d.pred_le w c' fit.le C) rank).trans
  have over := d.pred_overlap w fit.le C hc.clear hc'.clear p.le small
  have loss {S U c} (hc : d.Collects n m S η c) (hs : IsCompact S)
      (hu : MeasurableSet U) (i : R * d.σ.real (U \ S) ≤ η) :
      d.loss m B d.w d.stock (d.pred w c B C) (d.glow B C U) ≤
        B.mass * η + η * B.mass := by
    apply (d.loss_lip _ _ _ _ _ _ (d.glow B C S)).trans
    refine add_le_add ?_ (d.loss_pred hc fit C)
    rw [d.gap_glow h hu hs.measurableSet, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (d.fit h.symm).le measureReal_nonneg).trans i)
      B.mass_pos.le
  have eq : η * R = ε / 10 := div_mul_cancel₀ _ r.ne'
  have size := mul_le_mul_of_nonneg_left fit.le p.le
  linear_combination over + 2 * loss hc cs hf is + 2 * loss hc' ct hf.compl it +
    10 * size + 10 * eq

private theorem exists_reading (h : d.g.Near B C) :
    ∃ z, d.ReadsGlow m B C z := by
  have foc := d.focus_pair m h
  have ex (F) (hf : MeasurableSet F) :
      ∃ x, Match (d.loss m B d.w d.stock) x (d.glow B C F) := by
    refine foc.exists_match fun ε he => ?_
    obtain ⟨_,_,_,_,a⟩ := d.approx_match m hf he
    exact ⟨_,a _ _ h⟩
  choose! x hx using ex
  have rkx (F) (hf : MeasurableSet F) :
      rk (x F) = B.mass * C.mass * d.σ.real F :=
    (foc.match_rank (hx F hf)).trans (d.rk_glow h hf)
  refine ⟨PMeter.ofCell x (ENNReal.ofReal (B.mass * C.mass) • d.σ) ?_ ?_ ?_ ?_, ?_⟩
  · symm
    apply eq_of_le_of_rk_ge bot_le
    rw [Sb.rk_bot,rkx ∅ MeasurableSet.empty,measureReal_empty,mul_zero]
  · intro F G hf hg
    exact (foc.match_eq (hx _ (hf.inter hg)) (foc.match_inf (hx _ hf) (hx _ hg))).mpr
      (d.glow_inter h hf hg)
  · intro F G hf hg
    exact (foc.match_eq (hx _ (hf.union hg)) (foc.match_sup (hx _ hf) (hx _ hg))).mpr
      (d.glow_union h hf hg)
  · intro F hf
    rw [Sb.rk_bot,sub_zero,rkx F hf,ENNReal.ofReal_mul (mul_pos B.mass_pos C.mass_pos).le,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  · intro F hf
    rw [PMeter.cell_ofCell hf]; exact hx F hf

theorem reading_match (h : d.g.Near B C) (hf : MeasurableSet F) :
    Match (d.loss m B d.w d.stock) ((d.reading m B C).cell F) (d.glow B C F) := by
  rw [reading,dite_eq_left (d.exists_reading m h)]
  exact (d.exists_reading m h).choose_spec F hf

theorem reading_carrier (h : d.g.Near B C) :
    (d.reading m B C).carrier = d.box d.w B C :=
  ((d.focus_pair m h).match_eq (d.reading_match m h MeasurableSet.univ)
    (d.match_fixed _ _ _ _ (d.fit h) (d.seat C))).mpr (d.glow_univ h)

theorem rk_reading (h : d.g.Near B C) (hf : MeasurableSet F) :
    rk ((d.reading m B C).cell F) = B.mass * C.mass * d.σ.real F :=
  ((d.focus_pair m h).match_rank (d.reading_match m h hf)).trans (d.rk_glow h hf)

/-- A uniform predictor on all pairs, with a single clear cut. -/
theorem reading_approx (hf : MeasurableSet F) {ε} (he : 0 < ε) :
    ∃ n, ∃ w : d.w ≤ n, ∃ c, (d.duet n).Clear c ∧
    ∀ B C, d.g.Near B C →
      dist ((d.reading m B C).cell F) (d.pred w c B C) ≤ ε := by
  obtain ⟨n,w,c,hc,a⟩ := d.approx_match m hf he
  refine ⟨n,w,c,hc,fun B C h => ?_⟩
  rw [dist_eq_rdist]
  exact ((d.focus_pair m h).rdist_match (d.reading_match m h hf) _).trans (a _ _ h)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
