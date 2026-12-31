module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Still
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Engine

/-!
Erasing a low denominator via price at the facets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
universe u
open scoped Topology

open MeasureTheory Crystal
open scoped ENNReal

private lemma no_loss {C : Ac} [Abel C] [EMeasured C] {X : C}
    {h g d w : Sb X} (gd : g ≤ d)
    (finite : (elen C).eGap h g ≠ ⊤)
    (le : (elen C).eGap h g ≤ (elen C).eGap h d)
    (wh : w ≤ h) (wd : w ≤ d) : w ≤ g := by
  let l := elen C
  have m : l.eGap h d + l.eGap w g ≤ l.eGap h g := by
    rw [← l.eGap_sup_left h (le_refl g), ← l.eGap_sup_left w (le_refl g),
      ← l.eGap_chain (sup_le_sup wh (le_refl g)) le_sup_right]
    apply add_le_add_left
    exact (l.eGap_anti_right h (sup_le wd gd)).trans
      (l.eGap_mono_left le_sup_left _)
  rw [← (elen_faithful C).eGap_eq_zero]
  have e : l.eGap h d ≤ l.eGap h g := l.eGap_anti_right _ gd
  have : l.eGap h d + l.eGap w g ≤ l.eGap h d + 0 := by simpa using m.trans le
  exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left
    ((e.trans_lt (lt_top_iff_ne_top.mpr finite)).ne)).mp this)

variable {ι : Type} [Fintype ι] {z : ι → ℝ} {b : ℝ}

private lemma matched_roof {x} (hx : x ∈ domain z b) {r} (hr : 0 < r) (lt : r < b) :
    ∃ l ∈ domain z (b-r), ∃ L, (∀ᶠ y in 𝓝 x, roof L y = 0) ∧
      (∫ y in domain z b, skim L 1 y) =
        ∫ y in domain z r, skim (discountFaces L l) 1 y := by
  obtain ⟨l,hl,near⟩ := domain_smaller hx hr lt
  obtain ⟨L,e,g⟩ := roof_near near
  refine ⟨l,hl,L,e,?_⟩
  have em : MeasurableEmbedding (· + l) := (Homeomorph.addRight l).measurableEmbedding
  rw [← (measurePreserving_add_right volume l).setIntegral_preimage_emb em]
  simp only [skim_discount]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
  · exact (domain_mble z b).preimage em.measurable
  · intro y hy
    exact ⟨add_nonneg hy.1 hl.1, by rw [dotProduct_add]; linarith [hy.2,hl.2]⟩
  · rintro y ⟨hy,ny⟩
    have j := g (y+l) (fun h => ny (by simpa using h hy))
    exact max_eq_right (sub_nonpos.mpr j)

private lemma erase_spectrum {C : Ac} [Abel C] [EMeasured C] {X : C} {a : Shutter X}
    (S T : Spectrum a ι) {r : ℝ} {d : ℝ≥0∞} (hr : 0 < r) (lt : r < b)
    (s : S.μ = d • volume.restrict (domain z b))
    (t : T.μ = d • volume.restrict (domain z r))
    (A : Sb X)
    (test : ∀ l ∈ domain z (b-r), ∀ L,
      (elen C).eGap (T.plane 0 1) (roofCut T.plane (discountFaces L l)) ≤
        (elen C).eGap (S.plane 0 1) (roofCut S.plane L ⊔ A)) :
    S.plane 0 1 ⊓ (S.plane 0 0 ⊔ A) ≤ S.plane 0 0 := by
  have e : S.mask (domain z b)ᶜ = S.plane 0 0 := by
    rw [S.eq_iff (S.read_mask (domain_mble ..).compl) (S.read_const _)]
    have h : ∀ᵐ x ∂S.μ, x ∈ domain z b := by
      rw [s, ae_iff]
      change (d • volume.restrict (domain z b)) ((domain z b)ᶜ) = 0
      simp [Measure.restrict_apply (domain_mble z b).compl]
    filter_upwards [h] with x hx using indicator_of_notMem (not_not.mpr hx) _
  apply le_trans _ e.le
  refine S.le_mask_compl_of_roofs (domain_mble ..) _ inf_le_left ?_
  intro x hx
  obtain ⟨l,hl,L,n,m⟩ := matched_roof hx hr lt
  refine ⟨L,n, no_loss (d := roofCut S.plane L ⊔ A) le_sup_left ?_ ?_ inf_le_left ?_⟩
  · rw [S.gap_roof]
    exact ENNReal.ofReal_ne_top
  · apply le_trans _ (test l hl L)
    rw [S.gap_roof, T.gap_roof, s,t, integral_smul_measure, integral_smul_measure, m]
  · refine le_trans inf_le_right (sup_le_sup ?_ le_rfl)
    rw [S.le_iff (S.read_const 0) (S.roof_reads _)]
    exact Eventually.of_forall (roof_nonneg L)


open Filter Set Crystal MeasureTheory
open scoped ENNReal

variable {T : Type} {W : UFrame T}
  {I : Type u} {U : UFrame I} {a : Sound U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Tau (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}] {X : ∀ i, C i} (Z : Zoom W)

variable {F : Type} {K : Set (ι → ℝ)} {D : Chart ι F (a.Pic X)} {s t : F} {c : ℝ}
  [W.CI] [StereoAPI.{0,u}]

namespace Zoom

variable (thin : Tendsto Z.ε W.f (𝓝 0)) (k : GoodCone K)
  (q : Outline K (D s)) (o : Outline K (D t)) (P : Pays K D)
  (hc : 0 ≤ c) (g : Clear K (D s) c) (hz : z ∈ K)

include thin k q o P hc g hz

/-- At the infinitesimal scale, adding the low denominator causes no loss. -/
theorem erase (v : ℝ) (lt : v < b) (hb : 0 < b) :
    Z.see a X (fun i => D s z (b + Z.ε i)) ⊓
      (Z.see a X (fun _ => D s z b) ⊔ Z.see a X (fun _ => D t z v)) ≤
        Z.see a X (fun _ => D s z b) := by
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hb (sub_pos.mpr lt))
  obtain ⟨rb,rv⟩ := lt_min_iff.mp hr'
  have p := Aim.fixed k thin hz hb
  have p' := Aim.fixed k thin hz hr
  obtain ⟨S⟩ := witness_clear k p q g
  obtain ⟨T⟩ := witness_clear k p' q g
  have sh := uniform_witness S P p k q hc g
  have th := uniform_witness T P p' k q hc g
  rw [Measure.restrict_congr_set (simplex_domain_ae (k.pos hz) hb)] at sh
  rw [Measure.restrict_congr_set (simplex_domain_ae (k.pos hz) hr)] at th
  have ev : v ≤ b-r := by linarith
  have e := erase_spectrum _ _ hr rb sh th (Z.see a X (fun _ => D t z v))
    (fun l hl L => move_roof S T P p t o hl.1 (Eventually.of_forall fun _ => hl.2)
      (fun _ => v) (Eventually.of_forall fun _ => ev) L 1)
  rw [S.eqn] at e
  simpa only [test, smul_zero, mul_zero, mul_one, add_zero] using e

end Zoom
section
omit [Serre.Available.{u}] [W.CI] [StereoAPI.{0,u}] in
private lemma prevent (thin : Tendsto Z.ε W.f (𝓝 0)) {f : ℝ → ℝ} (hf : Continuous f)
    (v : ℝ) (flat : ∀ x > v, Tendsto (fun i => (f (x+Z.ε i)-f x) / Z.ε i) W.f (𝓝 0))
    {b} (le : v ≤ b) : f b ≤ f v := by
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  apply ge_of_tendsto ((hf.tendsto v).mono_left (nhdsWithin_le_nhds (s := Ioi v)))
  filter_upwards [Ioo_mem_nhdsGT lt] with a ha
  apply le_of_forall_pos_le_add
  intro d hd
  let r := d/(b-a)
  have hr : 0 < r := div_pos hd (sub_pos.mpr ha.2)
  let g (x) := f x - r*x
  have : Continuous g := hf.sub (continuous_const.mul continuous_id')
  obtain ⟨x,hx,m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha.2.le) this.continuousOn
  rcases hx.2.eq_or_lt with h|h
  · have ga : g x ≤ g a := m (left_mem_Icc.mpr ha.2.le)
    rw [h] at ga
    unfold g at ga
    linarith [show r*(b-a) = d from div_mul_cancel₀ _ (sub_pos.mpr ha.2).ne']
  have ex := (flat x (ha.1.trans_le hx.1)).eventually_lt_const hr
  obtain ⟨i,hi,ei⟩ := (ex.and (thin.eventually_lt_const (sub_pos.mpr h))).exists
  have xi : x + Z.ε i ∈ Icc a b :=
    ⟨hx.1.trans (le_add_of_nonneg_right (Z.pos i).le), by linarith⟩
  have ga : f x - r*x ≤ f (x+Z.ε i) - r*(x+Z.ε i) := m xi
  rw [div_lt_iff₀ (Z.pos i)] at hi
  linarith
end

open scoped RankMetric
namespace Zoom

lemma inter (thin : Tendsto Z.ε W.f (𝓝 0)) (k : GoodCone K)
    (q : Outline K (D s)) (o : Outline K (D t)) (P : Pays K D)
    (hc : 0 ≤ c) (g : Clear K (D s) c) (hz : z ∈ K)
    (v : ℝ) (le : v ≤ b) (anti : D s z v ≤ D t z v) :
    D t z v ⊓ D s z b = D s z v := by
  rcases le_or_gt v 0 with vh|vh
  · rw [q.free hz vh, o.free hz vh, bot_inf_eq]
  let A := D t z v
  let Xx (x) := D s z x ⊓ A
  have Xmono : Monotone Xx := fun _ _ h => inf_le_inf (q.mono hz h) le_rfl
  have ct := (continuous_fee (region k) q hz).inf (continuous_const (y := A))
  have m : rk (Xx b) ≤ rk (Xx v) := by
    refine prevent Z thin (f := fun x => rk (Xx x)) (continuous_rk.comp ct) v ?_ le
    intro x hx
    have h : Z.see a X (fun i => Xx (x + Z.ε i)) ≤ Z.see a X (fun _ => Xx x) := by
      unfold Xx
      rw [see_inf, see_inf]
      exact le_inf (le_trans (inf_le_inf le_rfl le_sup_right)
        (Z.erase thin k q o P hc g hz v hx (vh.trans hx))) inf_le_right
    apply ((Z.see_le_iff).mp h).congr
    intro i
    rw [gap_eq, sup_eq_left.mpr (Xmono (le_add_of_nonneg_right (Z.pos i).le))]
  rw [inf_comm]
  have e : Xx b = Xx v := by
    rcases (Xmono le).eq_or_lt with h|h
    · exact h.symm
    · exact ((rk_strictMono h).not_ge m).elim
  exact e.trans (inf_eq_left.mpr anti)

end Zoom

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter
open scoped RankMetric Topology

universe u
open Crystal

section
variable {I : Type u} {U : UFrame I} {a : Sound U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Tau (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}] {X : ∀ i, C i}
  {ι F : Type} [Fintype ι] [Preorder F] [Zero F]

variable [StereoAPI.{0,u}] {K : Set (ι → ℝ)} {δ : F → ℝ} {D : Chart ι F (a.Pic X)}
  (k : GoodCone K) (t : Tidy (wing K) δ D) (P : Pays K D) (d : ∀ s, 0 ≤ δ s)
include k t P d

private lemma clearChart {c} (hc : 0 ≤ c) (g : Clear K (D 0) c) : ClearChart K δ D c := by
  refine ⟨t,hc,g.winged k (t.outline 0),P,?_⟩
  have r := t.restrict (show K ⊆ wing K from fun _ => k.toWing)
  intro z s u b B hz lt le
  let : (𝓝[K] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz.1
  apply tendsto_nhds_unique_of_eventuallyEq
    ((tends_wing k (t.outline s) hz b).inf_nhds (tends_wing k (t.outline u) hz B))
    (tends_wing k (t.outline u) hz b)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact thinZoom.inter zoom_thin k (r.outline u) (r.outline s) P
    (mul_nonneg (d u) hc) (r.clear g u) hy b le (r.anti hy lt b)

private lemma startEngine : Engine K δ D := by
  have r := t.restrict (show K ⊆ wing K from fun _ => k.toWing)
  obtain ⟨m⟩ := thinZoom.mosaic zoom_thin k (r.outline 0) P
  refine ⟨clearChart k t P d, ?_, m.recession k (r.outline 0), ?_⟩
  · intro c hc s h
    apply clearChart k t P d hc
    rcases hc.eq_or_lt with eq | lt
    · subst c
      intro z hz u
      exact (cap_le s (r.outline 0).toDeclines hz u).antisymm
        (by rw [zero_mul]; exact gap_nonneg ..)
    obtain ⟨z,hz,hg⟩ := h lt
    exact m.touch k (r.outline 0) hc s hz hg
  · intro c h T W _ Z z b y H R p
    exact Zoom.slit_of_aim P p k r h.nonneg (fun _ hx => h.clear _ (k.toWing hx)) d

end

theorem tangentAPI [Crystal.StereoAPI.{0,u}] : TangentAPI.{u} :=
  ⟨startEngine⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
