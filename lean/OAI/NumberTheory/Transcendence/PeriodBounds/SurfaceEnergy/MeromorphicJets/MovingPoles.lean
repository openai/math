module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ResidueDuality

/-!
# Varying jets and poles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Line

variable [IsSurface S] {L M : Line S} {f g h s t e : S → ℂ} {x : S} {z : ℂ}
variable {a b : S → ℂ} {c : Tile S}

open LaurentSeries HahnSeries

lemma germ_zoom (hh : Coord h x) (hf : HolAt f x) :
    germ h x f =ᶠ[𝓝 0] f ∘ zoom h x := by
  have hex : ∃ F, AnalyticAt ℂ F 0 ∧ (∀ᶠ y in 𝓝 x, f y = F (delta h x y)) :=
    ⟨_,hh.read.mp hf,hh.right.mono fun _ hy => (congrArg f hy).symm⟩
  have he : ∀ᶠ y in 𝓝 x, f y = germ h x f (delta h x y) := (Classical.epsilon_spec hex).2
  exact ((hh.across.eventually he).and hh.left).mono fun _ ⟨h₁,h₂⟩ => (congrArg _ h₂.symm).trans h₁.symm

lemma Regular.hasSum (hs : L.Regular s x) (hh : Coord h x) (he : L.Frame e x) :
    ∀ᶠ y in 𝓝 x, HasSum (fun k : ℕ => cf h x e k s * (h y - h x)^k) (s y / e y) := by
  have ha := eventually_hasSum_taylorSeries ((read_reg hh he).mp hs)
  filter_upwards [hh.toward.eventually ha, hh.right] with y hy hr
  simpa [hs.cf_nat hh he, hr] using! hy

lemma Regular.cf_read (hs : L.Regular s x) (hh : Coord h x) (he : L.Frame e x)
    {F : ℂ → ℂ} (hF : ∀ᶠ y in 𝓝 x, s y / e y = F (z + delta h x y)) (k : ℕ) :
    cf h x e k s = PowerSeries.coeff k (taylorSeries z F) := by
  rw [hs.cf_nat hh he, taylorSeries_congr (g := fun t => F (z + t)) ?_,
    taylorSeries_comp_const_add, add_zero]
  filter_upwards [hh.across.eventually hF, hh.left] with t ht ht'
  rwa [ht'] at ht

lemma Regular.hol_cf (hs : L.Regular s x) (hh : Coord h x) (he : L.Frame e x) (k : ℕ) :
    HolAt (fun y => cf h y e k s) x := by
  let F := (s / e) ∘ zoom h x
  have ha : AnalyticAt ℂ F 0 := (read_reg hh he).mp hs
  have hd (n) : AnalyticAt ℂ (iteratedDeriv n F) (delta h x x) := by
    rw [delta_self]
    induction n with
    | zero => simpa using ha
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  refine hol_congr ((holAt_iff_analyticAt.mpr ((hd k).div_const (c := k.factorial))).comp x
    hh.center.1) ?_
  filter_upwards [hs.eventually, hh.eventually, he.eventually, hh.right.eventually_nhds]
    with y h₁ h₂ h₃ hy
  rw [h₁.cf_read h₂ h₃ (F := F) (z := delta h x y) ?_, coeff_taylorSeries]
  · rfl
  filter_upwards [hy] with u hu
  rw [show delta h x y + delta h y u = delta h x u by unfold delta; abel]
  simp [F, hu]

lemma series_iff (hh : Coord h x) {U : ℂ⸨X⸩} :
    AtZero U ((s / e) ∘ zoom h x) ↔
      ∀ᶠ y in 𝓝[≠] x, HasSumAt U (delta h x y) (s y / e y) := by
  rw [← hh.map_zoom_punct, eventually_map]
  exact eventually_congr ((hh.left.filter_mono nhdsWithin_le_nhds).mono
    fun _ hz => by rw [hz]; rfl)

lemma Mero.cf_scale (hs : L.Mero s x) (hh : Coord h x) (he : L.Frame e x)
    (hg : Coord g x) {r : ℂ} (hr : r ≠ 0) (hgh : ∀ y, g y = h y / r) (k : ℤ) :
    cf g x e k s = r^k * cf h x e k s := by
  have hls : ls g x e s = rescale (Units.mk0 _ hr) (ls h x e s) := by
    apply ls_unique
    rw [series_iff hg]
    filter_upwards [(series_iff hh).mp (hs.series hh he)] with y hy
    rw [hasSumAt_rescale, Units.val_mk0, delta, hgh, hgh, ← sub_div, mul_div_cancel₀ _ hr]
    exact hy
  rw [cf_eq, cf_eq, hls, coeff_rescale, Units.val_zpow_eq_zpow_val, Units.val_mk0]

omit [IsSurface S] in
lemma Solves.unique (hs : L.Solves x f s) (ht : L.Solves x f t) (h : L.NoGlobalSections) : s = t := by
  apply sub_eq_zero.mp
  refine h _ (fun y => ?_)
  obtain rfl|hn := eq_or_ne y x
  · simpa using hs.1.sub ht.1
  exact (hs.2 y hn).sub (ht.2 y hn)

omit [IsSurface S] in
lemma Solves.part (hs : L.Solves x f s) (h : L.NoGlobalSections) : L.part x f = s :=
  (Classical.epsilon_spec (show ∃ u, L.Solves x f u from ⟨_,hs⟩) :
    L.Solves x f (L.part x f)).unique hs h

omit [IsSurface S] in
lemma Solves.smul (hs : L.Solves x f s) (c : ℂ) : L.Solves x (c • f) (c • s) :=
  ⟨by simpa [smul_sub] using hs.1.smul c, fun y hn => (hs.2 y hn).smul c⟩

lemma Dual.res_reverse (d : L.Dual M) (hh : Coord h x) (he : L.Frame e x)
    (hs : L.Mero s x) (l : ℕ) :
    res h x (s * polarMono h (dh h / e) x l) = cf h x e l s := by
  have hd := d _ _ _ he hh
  rw [res,cf_eq,ls_pair d hh he hs (step_polar hh hd l).mero,ls_polar hh hd,
    mul_comm,coeff_single_mul,one_mul, show (-1:ℤ) - (-l-1) = l by omega,cf_eq]

variable [CompactSpace S] {l k : ℕ} {y : S}

/-- Reciprocity, also allowing coincident centers. -/
lemma Dual.recip (d : L.Dual M) (hh : Coord h x) (ha : L.Frame a x)
    (hg : Coord g y) (hb : L.Frame b y)
    (he : x = y → h = g ∧ a = b)
    (hs : L.Solves x (polarMono h a x l) s)
    (ht : M.Solves y (polarMono g (dh g / b) y k) t) :
    cf h x (dh h / a) l t + cf g y b k s = 0 := by
  have hp := step_polar hh ha l
  have hd := d _ _ _ hb hg
  have hq := step_polar hg hd k
  have hst := d.product (hs.mero hp.mero) (ht.mero hq.mero)
  have hw z hx hy : (K S).Safe (s*t) z :=
    (d.symm.pair (ht.2 z hy) (hs.2 z hx)).safe
  rw [← d.res_polar hh ha (ht.mero hq.mero x), ← d.res_reverse hg hb (hs.mero hp.mero y)]
  obtain rfl|hne := eq_or_ne x y
  · obtain ⟨rfl,rfl⟩ := he rfl
    have h := d.res_safe hh hs.1.safe ht.1.safe
    rw [sub_mul,mul_sub,mul_sub,map_sub,map_sub,map_sub,residue_one hst hh
      (fun z hz => hw z hz hz),d.res_polar hh ha hq.mero,cf_polar hh hd,
      ite_eq_right (by omega)] at h
    linear_combination -h
  have h := d.res_safe hh hs.1.safe (ht.2 x hne).safe
  have h' := d.res_safe hg (hs.2 y hne.symm).safe ht.1.safe
  rw [sub_mul,map_sub] at h
  rw [mul_sub,map_sub] at h'
  linear_combination residue_two hne hst hh hg hw - h - h'

/-- Pole section at a point, given coordinate and frame. -/
def spout (L : Line S) (h : S → ℂ) (x : S) (e : S → ℂ) (l : ℕ) : S → ℂ :=
  L.part x (polarMono h e x l)

lemma Acyclic.spout (hL : L.Acyclic) (hh : Coord h x) (he : L.Frame e x) (l : ℕ) :
    L.Solves x (polarMono h e x l) (L.spout h x e l) :=
  hL.clear.part (step_polar hh he l).mero.punct

omit [CompactSpace S] in
lemma Solves.cf_neg (hs : L.Solves x (polarMono h e x l) s)
    (hh : Coord h x) (he : L.Frame e x) {i : ℤ} (hi : i < 0) :
    cf h x e i s = if i = -l-1 then 1 else 0 := by
  have := hs.1.safe.zero hh he hi
  rwa [map_sub,cf_polar hh he,sub_eq_zero] at this

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
