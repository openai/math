module

public import OAI.NumberTheory.Langlands.RankedBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rect
public import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.Profile.ShadowBasic
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Geometric refinement of rectangles

Key device in a shorter proof of the second jet inclusion. We work on patches
of X, small in location and in the value of X but take the *whole*
height at each location. On such a patch with second rectangle
hypothesis, we construct profiles A(s), B(t) such that

* P ≤ A(s), B(t) ≤ E
* first rectangle for ((t−s)X, A(s), B(t)) for 0 ≤ s ≤ t ≤ 1
* μ(A(s)) ≤ μ(B(t)) + ε when 0 ≤ t−s ≤ δ.

They are obtained largely by translating E and cutting off a variable height.
Works for arbitrary profiles; use a continuous approximation in L¹.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Rect

open Analysis.Langlands
open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped Topology NNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]

local notation "Z" => TimeGroup G

def IsPatch (X P E : Profile G) (ε : ℝ) : Prop :=
  ∃ (A B : ℝ → Profile G) (δ : ℝ), 0 < δ ∧
    (∀ s ∈ Icc 0 (1 : ℝ), P ≤ A s) ∧
    (∀ t ∈ Icc 0 (1 : ℝ), B t ≤ E) ∧
    (∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 →
      FirstRect ((t - s).toNNReal • X) (A s) (B t) ∧
      (t ≤ s + δ → (A s).mass ≤ (B t).mass + ε))

private theorem approx_cont (E : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Profile G, Continuous f ∧ dist f E ≤ ε := by
  obtain ⟨f, k, d, c, i⟩ := E.integrable.exists_hasCompactSupport_integral_sub_le hε
  let e : Profile G := ⟨f ⊔ 0, (IsSignal.of_continuous c k).sup .zero,
    fun _ => le_sup_right⟩
  refine ⟨e, c.sup continuous_const, ?_⟩
  rw [dist_comm, Profile.dist_eq]
  refine (integral_mono ((E.integrable.sub e.integrable).norm)
    (E.integrable.sub i).norm ?_).trans d
  intro a
  change ‖E a - (f a ⊔ 0)‖ ≤ ‖E a - f a‖
  by_cases ha : 0 ≤ f a
  · rw [sup_eq_left.mpr ha]
  · rw [sup_eq_right.mpr (le_of_not_ge ha), sub_zero, E.norm_apply]
    exact le_trans (show E a ≤ E a - f a by linarith) (le_abs_self _)

private def H (p : Z × ℝ) (a : Z) : ℝ := p.2 / scale (a * p.1⁻¹)

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G] in
@[local fun_prop] private theorem continuous_H {W : Type*} [TopologicalSpace W]
    {p : W → Z × ℝ} {a : W → Z}
    (hp : Continuous p) (ha : Continuous a) : Continuous fun w => H (p w) (a w) :=
  hp.snd.div (continuous_scale.comp (ha.mul hp.fst.inv)) fun _ => (scale_pos _).ne'

/-- Clip a layer of variable height. -/
private def clip (E : Profile G) (p : Z × ℝ) (t δ : ℝ) : Profile G where
  toFun a := max (E a - max (t * H p a + δ) 0) 0
  isSignal := E.isSignal.of_norm_le_norm
    ((E.measurable.sub (by fun_prop)).max measurable_const)
    (fun a => by
      rw [Real.norm_of_nonneg (le_max_right ..), E.norm_apply]
      exact max_le (sub_le_self _ (le_max_right ..)) (E.nonneg a))
  nonneg _ := le_max_right ..

omit [CompactSpace G] [T2Space G] in
private theorem clip_apply {p : Z × ℝ} {t δ : ℝ}
    (hp : 0 ≤ p.2) (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (E : Profile G) (a : Z) :
    clip E p t δ a = max (E a - (t * H p a + δ)) 0 := by
  have nn : 0 ≤ t * H p a + δ :=
    add_nonneg (mul_nonneg ht (div_nonneg hp (scale_pos _).le)) hd
  exact congrArg (fun r => max (E a - r) 0) (max_eq_left nn)
omit [CompactSpace G] [T2Space G] in
private theorem clip_le (E : Profile G) (p : Z × ℝ) (t δ : ℝ) :
    clip E p t δ ≤ E :=
  fun a => max_le (sub_le_self _ (le_max_right ..)) (E.nonneg a)

private theorem small (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ) (hc : f 0 < c) :
    ∃ d, 0 < d ∧ f d ≤ c := by
  have pos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  exact (pos.and (hf.continuousWithinAt.eventually (ge_mem_nhds hc))).exists

private theorem clip_mass (E f : Profile G) {p : Z × ℝ} (hp : 0 ≤ p.2)
    {d : ℝ} (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t, 0 ≤ s → s ≤ t → t ≤ s + δ →
      (clip (f ⊔ E) p s 0).mass ≤ (clip (f ⊓ E) p t d).mass +
        dist f E + (kappa G).real (tsupport (f ⊔ E : Profile G)) * (2 * d) := by
  let K := tsupport (f ⊔ E : Profile G)
  have ck : IsCompact K := (f ⊔ E).hasCompactSupport
  obtain ⟨c, hc⟩ := ck.bddAbove_image (continuous_H continuous_const continuous_id
    (p := fun _ => p)).continuousOn
  obtain ⟨δ, hd', dδ⟩ := small (fun x => x*c) (by fun_prop) d (by rwa [zero_mul])
  refine ⟨δ, hd', ?_⟩
  intro s t hs hst htt
  rw [Profile.dist_eq_mass_sup_sub_inf]
  let g := Profile.strip ck.measurableSet ck.closure ⟨2*d, by positivity⟩
  have mg : g.mass = _ := Profile.mass_strip ck.measurableSet ck.closure ⟨2*d, by positivity⟩
  change g.mass = (kappa G).real (tsupport (f ⊔ E : Profile G)) * (2 * d) at mg
  rw [← mg]
  have h : clip (f ⊔ E) p s 0 + (f ⊓ E) ≤ clip (f ⊓ E) p t d + (f ⊔ E) + g := by
    intro a
    rw [Profile.add_apply, Profile.add_apply, Profile.add_apply]
    have lt : (f ⊓ E : Profile G) a ≤ (f ⊔ E : Profile G) a :=
      (inf_le_left.trans le_sup_left : f ⊓ E ≤ f ⊔ E) a
    rcases ((clip (f ⊔ E) p s 0).nonneg_apply a).eq_or_lt with hz|hz
    · rw [← hz, zero_add]
      exact (lt.trans (le_add_of_nonneg_left (Profile.nonneg_apply ..))).trans
        (le_add_of_nonneg_right (g.nonneg a))
    have ak : a ∈ K :=
      subset_tsupport _ (hz.trans_le (clip_le (f ⊔ E) p s 0 a)).ne'
    have ga : g a = 2 * d := by
      rw [show g a = (K.indicator (fun _ => 2*d)) a from rfl, indicator_of_mem ak]
    rw [ga, clip_apply hp (hs.trans hst) hd.le]
    rw [clip_apply hp hs le_rfl] at hz ⊢
    have dev : (t-s)*H p a ≤ d :=
      le_trans (mul_le_mul (by linarith only [htt]) (hc ⟨a, ak, rfl⟩)
        (div_nonneg hp (scale_pos _).le) hd'.le) dδ
    rw [max_eq_left ((lt_max_iff.mp hz).resolve_right (lt_irrefl _)).le]
    refine le_trans ?_ (add_le_add_left (add_le_add_left (le_max_left _ _) _) _)
    linarith only [dev]
  have := Profile.mass_le_mass h
  rw [Profile.mass_add, Profile.mass_add, Profile.mass_add] at this
  linarith only [this]
omit [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- Control interference between locations. -/
private theorem tube (f : Profile G) (hf : Continuous f)
    (d : ℝ) (hd : 0 < d) (z : Z × ℝ) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ p ∈ U, ∀ q ∈ U,
      ∀ a ∈ tsupport f, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      f a - (t * H p a + d) + (t-s) * H q a ≤
        f (a * q.1⁻¹ * p.1) - s * H p (a * q.1⁻¹ * p.1) := by
  let V := {w : ((Z × ℝ) × (Z × ℝ)) × (Z × ℝ × ℝ) |
    f w.2.1 - (w.2.2.2 * H w.1.1 w.2.1 + d) +
      (w.2.2.2-w.2.2.1) * H w.1.2 w.2.1 <
      f (w.2.1 * w.1.2.1⁻¹ * w.1.1.1) -
        w.2.2.1 * H w.1.1 (w.2.1 * w.1.2.1⁻¹ * w.1.1.1)}
  have hV : IsOpen V := isOpen_lt (by fun_prop) (by fun_prop)
  have sub : {(z, z)} ×ˢ (tsupport f ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ⊆ V := by
    rintro ⟨pq, a, s, t⟩ ⟨rfl : pq = (z, z), -⟩
    simp only [V, mem_ofPred_eq, inv_mul_cancel_right]
    linarith only [hd]
  obtain ⟨W, T, hW, -, hw, ht, m⟩ := generalized_tube_lemma isCompact_singleton
    ((show IsCompact (tsupport f) from f.hasCompactSupport).prod
      (isCompact_Icc.prod isCompact_Icc)) hV sub
  obtain ⟨U, S, oU, oS, h, h', us⟩ := isOpen_prod_iff.mp hW z z (hw rfl)
  refine ⟨U ∩ S, oU.inter oS, ⟨h, h'⟩, ?_⟩
  intro p hp q hq a ha s hs t ht'
  exact le_of_lt (m (a := ((p, q), a, s, t))
    ⟨us ⟨hp.1, hq.2⟩, ht ⟨ha, hs, ht'⟩⟩)

private theorem patch (P E : Profile G) (z : Z × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ X : Profile G,
      SecondRect X P E → (∀ x, 0 < X x → (x, X x) ∈ U) →
      (∃ x, 0 < X x) → IsPatch X P E ε := by
  obtain ⟨f, hf, ef⟩ := approx_cont E (half_pos hε)
  obtain ⟨d, hd, de⟩ := small (fun d =>
    (kappa G).real (tsupport (f ⊔ E : Profile G)) * (2 * d)) (by fun_prop)
    (ε/2) (by rw [mul_zero, mul_zero]; exact half_pos hε)
  obtain ⟨U, o, zU, h⟩ := tube f hf d hd z
  refine ⟨U, o, zU, ?_⟩
  rintro X hr xu ⟨y, hy⟩
  let p := (y, X y)
  have hp : 0 ≤ p.2 := hy.le
  obtain ⟨δ, hδ, m⟩ := clip_mass E f hp hd
  refine ⟨fun s => (clip (f ⊔ E) p s 0).right y⁻¹, fun t => clip (f ⊓ E) p t d,
    δ, hδ, ?_, fun _ _ => (clip_le _ _ _ _).trans inf_le_right, ?_⟩
  · intro s hs u
    rcases (P.nonneg_apply u).eq_or_lt with h0|h0
    · exact h0.ge.trans (Profile.nonneg_apply ..)
    rw [Profile.right_apply, inv_inv, clip_apply hp hs.1 le_rfl, add_zero]
    have he : H p (u * y) = X y / scale u := by
      dsimp only [H, p]
      rw [mul_inv_cancel_right]
    apply le_max_of_le_left
    rw [he, le_sub_iff_add_le]
    exact (add_le_add_right
      (mul_le_of_le_one_left (div_nonneg hy.le (scale_pos _).le) hs.2) _).trans
        ((hr u y hy h0).trans le_sup_right)
  intro s t hs st ht
  refine ⟨?_, fun td => ?_⟩
  · intro u x hx hu
    rw [Profile.smul_apply, Real.coe_toNNReal _ (sub_nonneg.mpr st)] at hx ⊢
    have xpos : 0 < X x := pos_of_mul_pos_right hx (sub_nonneg.mpr st)
    have hh := h p (xu _ hy) (x, X x) (xu _ xpos) (u*x)
      (subset_tsupport _ (hu.trans_le (((clip_le _ _ _ _).trans inf_le_left) (u*x))).ne')
      s ⟨hs, st.trans ht⟩ t ⟨hs.trans st, ht⟩
    have he : H (x, X x) (u*x) = X x / scale u := by
      dsimp only [H]
      rw [mul_inv_cancel_right]
    rw [he] at hh
    simp only [p, mul_inv_cancel_right] at hh
    rw [clip_apply hp (hs.trans st) hd.le] at hu ⊢
    rw [Profile.right_apply, inv_inv, clip_apply hp hs le_rfl, add_zero,
      max_eq_left ((lt_max_iff.mp hu).resolve_right (lt_irrefl _)).le, mul_div_assoc]
    exact le_max_of_le_left <|
      (add_le_add_left (sub_le_sub_right inf_le_left _) _).trans
        (hh.trans (sub_le_sub_right le_sup_left _))
  · rw [Profile.mass_right]
    linarith only [m s t hs st td, ef, de]
theorem patch_induction {X P E : Profile G} (hr : SecondRect X P E)
    {ε : ℝ} (hε : 0 < ε) (D : Profile G → Prop) (hzero : D 0)
    (hsup : ∀ Y Y' : Profile G, Y ⊔ Y' = Y + Y' → Y + Y' ≤ X →
      D Y → D Y' → D (Y + Y'))
    (hloc : ∀ Y : Profile G, Y ≤ X → IsPatch Y P E ε → D Y) :
    D X := by
  classical
  let Q (U : Set (Z × ℝ)) := ∃ V, U ⊆ V ∧ IsOpen V ∧
    ∀ Y : Profile G, Y ≤ X → (∀ x, 0 < Y x → (x, Y x) ∈ V) → D Y
  have z (Y : Profile G) (h : ¬∃ x, 0 < Y x) : D Y := by
    push Not at h
    exact (Y.ext (g := 0) (fun x => (h x).antisymm (Y.nonneg x))).symm ▸ hzero
  suffices Q X.shadow by
    obtain ⟨V, le, _, k⟩ := this
    exact k X le_rfl (fun _ hx => le (Profile.shadow_mem hx))
  refine X.isRoof_shadow.compact.induction_on (p := Q) ⟨∅, Subset.rfl, isOpen_empty,
    fun Y _ h => z Y (by rintro ⟨x, hx⟩; exact h x hx)⟩ ?_ ?_ ?_
  · rintro s t h ⟨V, k, o, m⟩
    exact ⟨V, h.trans k, o, m⟩
  · rintro s t ⟨U, k, o, m⟩ ⟨V, l, b, n⟩
    refine ⟨U ∪ V, union_subset_union k l, o.union b, ?_⟩
    intro Y yx h
    let S := {x | (x, Y x) ∈ U}
    have sm : MeasurableSet S :=
      (measurable_id.prodMk Y.measurable) o.measurableSet
    have ad : Y.restrict sm + Y.restrict sm.compl = Y := Profile.ext fun x => by
      simp only [Profile.add_apply, Profile.coe_restrict, indicator, mem_compl_iff]
      split_ifs <;> simp only [zero_add, add_zero]
    have sp : Y.restrict sm ⊔ Y.restrict sm.compl = Y := Profile.ext fun x => by
      simp only [Profile.sup_apply, Profile.coe_restrict, indicator, mem_compl_iff]
      split_ifs
      · exact sup_eq_left.mpr (Y.nonneg x)
      · exact sup_eq_right.mpr (Y.nonneg x)
    rw [← ad]
    apply hsup _ _ (sp.trans ad.symm) (ad.trans_le yx)
    · refine m _ (le_sup_left.trans (sp.trans_le yx)) ?_
      intro x
      simp only [Profile.coe_restrict, indicator]
      split
      · intro; assumption
      · intro f; exact (lt_irrefl _ f).elim
    · refine n _ (le_sup_right.trans (sp.trans_le yx)) ?_
      intro x
      simp only [Profile.coe_restrict, indicator]
      split
      · rename_i h'
        exact fun f => (h x f).resolve_left h'
      · intro f; exact (lt_irrefl _ f).elim
  · intro a _
    obtain ⟨U, o, r, m⟩ := patch P E a hε
    refine ⟨U, mem_nhdsWithin_of_mem_nhds (o.mem_nhds r), U, Subset.rfl, o, ?_⟩
    intro Y yx h
    by_cases hx : ∃ x, 0 < Y x
    · refine hloc Y yx (m Y (fun u x hx' hu => ?_) h hx)
      exact (add_le_add_right (div_le_div_of_nonneg_right (yx x) (scale_pos _).le) _).trans
        (hr u x (hx'.trans_le (yx x)) hu)
    · exact z Y hx

end OAI.NumberTheory.Langlands.FundamentalCurve.Rect

/-!
# From first to second jet rectangle

Proof simplification of `fc:O8:rectangle`. Only uses generic jet
rank axioms and first rectangle for subgrades. On a local patch,
we build an auxiliary span of jets; it is effectively unchanged
when adding the desired cylinder, by tight lower and upper bounds
on small incremental grades. Errors add when assembling patches,
and can be made arbitrarily small.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Rect
open Set
open scoped NNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {L : Type*} [CompleteLattice L] [Ranked L]

/--
Here D(X) is kernel cut with increment X after fixed prior (as cylinder).
J(P), C(P) are respectively the jet and cylinder of K(P),
inside the fixed prior grade `D 0`. X is the total increment.
-/
structure Laws (D J C : Profile G → L) (X : Profile G) (w r : ℝ) : Prop where
  r_nonneg : 0 ≤ r
  anti_D : ∀ {a b}, a ≤ b → b ≤ X → D b ≤ D a
  sup_D : ∀ {a b}, a ⊔ b ≤ X → D (a ⊔ b) = D a ⊓ D b
  anti_J : Antitone J
  anti_C : Antitone C
  rk_J : ∀ {a}, a ≤ X → ∀ P, gap (J P) (D a) = r * a.mass * max (w - P.mass) 0
  rk_C : ∀ {a}, a ≤ X → ∀ P, gap (C P) (D a) = r * a.mass * max (w - P.mass) 0
  first : ∀ {a b P E}, a + b ≤ X → FirstRect b P E →
    J P ⊓ D a ≤ C E ⊔ D (a + b)

variable {D J C : Profile G → L} {X : Profile G} {w r : ℝ} (h : Laws D J C X w r)

private theorem chain (δ : ℝ) (hd : 0 < δ) (f : ℝ → ℝ)
    (k : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → t ≤ s + δ → f t ≤ f s) : f 1 ≤ f 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  rw [div_lt_iff₀ hd] at hn
  suffices ∀ m : ℕ, f (min (m * δ) 1) ≤ f 0 from min_eq_right hn.le ▸ this n
  intro m
  induction m with
  | zero => rw [Nat.cast_zero, zero_mul, min_eq_left zero_le_one]
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    refine le_trans (k _ _ (le_min (by positivity) zero_le_one)
      (min_le_min (le_add_of_nonneg_right hd.le) le_rfl) (min_le_right ..) ?_) ih
    rw [← min_add_add_right]
    exact min_le_min le_rfl (le_add_of_nonneg_right hd.le)

private theorem gap_inc (x : L) {d₁ d₂ : L} (le : d₂ ≤ d₁) :
    gap x d₂ - gap x d₁ = gap (x ⊓ d₁) d₂ := by
  unfold gap
  rw [inf_assoc, inf_eq_right.mpr le]
  ring

private theorem gap_inc_le {x y : L} {d₁ d₂ : L} (le : d₂ ≤ d₁)
    (xy : x ≤ y ⊔ d₂) :
    gap x d₂ - gap x d₁ ≤ gap y d₂ - gap y d₁ := by
  calc
    _ ≤ gap (y ⊔ d₂) d₂ - gap (y ⊔ d₂) d₁ := by
      rw [gap_inc _ le, gap_inc _ le]
      exact gap_mono_left (inf_le_inf xy le_rfl) _
    _ = _ := by
      simp only [gap_eq, sup_assoc, sup_idem, sup_eq_right.mpr le]

private theorem gap_diff (x y d : L) :
    gap (x ⊔ y) d - gap y d = gap x (y ⊔ d) := by
  simp only [gap_eq, sup_assoc]
  ring

include h

private theorem patch_bound {Y P E : Profile G} (yx : Y ≤ X)
    {ε : ℝ} (hε : 0 < ε) (hy : IsPatch Y P E ε) :
    gap (C E) (J P ⊔ D Y) ≤ r * Y.mass * ε := by
  obtain ⟨A, B, δ, hd, PA, BE, patch⟩ := hy
  let y (t : ℝ) := t.toNNReal • Y
  have yn : y 0 = 0 := by simp [y]
  have yo : y 1 = Y := by simp [y]
  have ym : Monotone y := by
    intro s t hs a
    dsimp only [y]
    rw [Profile.smul_apply, Profile.smul_apply]
    exact mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal hs) (Y.nonneg a)
  have yb {s : ℝ} (hs : s ≤ 1) : y s ≤ X :=
    (ym hs).trans (yo.trans_le yx)
  have wy {s : ℝ} (hs : 0 ≤ s) : (y s).mass = s * Y.mass := by
    rw [show y s = s.toNNReal • Y from rfl, Profile.mass_smul, Real.coe_toNNReal _ hs]
  -- Auxiliary span
  let M := ⨆ s ∈ Icc (0:ℝ) 1, J (A s) ⊓ D (y s)
  have sub : M ≤ J P := iSup₂_le fun s hs =>
    inf_le_left.trans (h.anti_J (PA _ hs))
  let N := C E ⊔ M
  have proj {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      N ≤ C (B t) ⊔ D (y t) := by
    apply sup_le ((h.anti_C (BE t ht)).trans le_sup_left)
    refine iSup₂_le fun s hs => ?_
    rcases le_total s t with st|ts
    · have add : y s + (t - s).toNNReal • Y = y t := by
        unfold y
        rw [← add_smul, ← Real.toNNReal_add hs.1 (sub_nonneg.mpr st),
          add_sub_cancel _ _]
      rw [← add]
      exact h.first (add.trans_le (yb ht.2)) (patch s t hs.1 st ht.2).1
    · exact inf_le_right.trans ((h.anti_D (ym ts) (yb hs.2)).trans le_sup_right)
  let f := fun s =>
    gap N (D (y s)) - gap M (D (y s)) - s * (r * Y.mass * ε)
  suffices f 1 ≤ f 0 by
    unfold f N at this
    rw [yn, yo, gap_diff, gap_diff, one_mul, zero_mul, sub_zero] at this
    refine le_trans (gap_anti_right (sup_le_sup sub le_rfl) _) (sub_nonpos.mp (this.trans ?_))
    refine (gap_anti_right le_sup_right _).trans ?_
    rw [h.rk_C (show 0 ≤ X from X.nonneg), Profile.mass_zero, mul_zero, zero_mul]
  refine chain δ hd f ?_
  intro s t hs st ht td
  have d := h.anti_D (ym st) (yb ht)
  -- Lower incremental bound on M
  have lo :
      gap (J (A s)) (D (y t)) - gap (J (A s)) (D (y s)) ≤
        gap M (D (y t)) - gap M (D (y s)) := by
    rw [gap_inc _ d, gap_inc _ d]
    have : J (A s) ⊓ D (y s) ≤ M :=
      le_iSup₂_of_le s ⟨hs, st.trans ht⟩ le_rfl
    exact gap_mono_left (le_inf this inf_le_right) _
  -- Upper incremental bound on N
  have hi := gap_inc_le d (proj ⟨hs.trans st, ht⟩)
  rw [h.rk_J (yb ht), h.rk_J (yb (st.trans ht)), wy hs, wy (hs.trans st)] at lo
  rw [h.rk_C (yb ht), h.rk_C (yb (st.trans ht)), wy hs, wy (hs.trans st)] at hi
  have dif : max (w - (B t).mass) 0 - max (w - (A s).mass) 0 ≤ ε := by
    have k := (patch s t hs st ht).2 td
    exact sub_le_iff_le_add.mpr (max_le (by linarith only [k, le_max_left (w - (A s).mass) 0])
      (add_nonneg hε.le (le_max_right ..)))
  have nn : 0 ≤ r * Y.mass * (t - s) :=
    mul_nonneg (mul_nonneg h.r_nonneg Y.mass_nonneg) (sub_nonneg.mpr st)
  unfold f
  linarith only [lo, hi, mul_le_mul_of_nonneg_left dif nn]

/-- Second rectangle from first rectangle on subgrades. -/
theorem Laws.second [T2Space G] [SecondCountableTopology G]
    {P E : Profile G} (hr : SecondRect X P E) :
    C E ≤ J P ⊔ D X := by
  suffices ∀ ε : ℝ, 0 < ε → gap (C E) (J P ⊔ D X) ≤ r * X.mass * ε by
    have h0 : ContinuousWithinAt (r * X.mass * ·) (Ioi 0) 0 :=
      (continuous_const.mul continuous_id).continuousWithinAt
    exact gap_nonpos.mp <| le_trans (ge_of_tendsto h0 (Filter.eventually_of_mem
      self_mem_nhdsWithin this)) (mul_zero _).le
  intro ε hε
  refine patch_induction hr hε (fun Y => gap (C E) (J P ⊔ D Y) ≤ r * Y.mass * ε)
    ?_ ?_ (fun _ yx => patch_bound h yx hε)
  · refine (gap_anti_right le_sup_right _).trans ?_
    rw [h.rk_C (show 0 ≤ X from X.nonneg), Profile.mass_zero, mul_zero, zero_mul, zero_mul]
  intro a b ad hx ha hb
  rw [← gap_diff, h.rk_J hx, Profile.mass_add]
  rw [← ad] at hx ⊢
  rw [h.sup_D hx]
  rw [← gap_diff, h.rk_J (le_sup_left.trans hx)] at ha
  rw [← gap_diff, h.rk_J (le_sup_right.trans hx)] at hb
  let u := C E ⊔ J P
  have g := gap_sup_add_gap_inf u u (D a) (D b)
  rw [sup_idem, inf_idem] at g
  linarith only [ha, hb, g, gap_nonneg u (D a ⊔ D b)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Rect
