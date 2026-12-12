module

public import OAI.NumberTheory.Vojta.Geometry.Height.Archimedean
public import OAI.NumberTheory.Vojta.Geometry.Counting.ContactIndicator
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Vojta.Geometry.Scheme.Separated

/-!
# The model formula computes Weil heights

* Finite-place valuations in a line model, independent of frame;
  the corresponding prices commute with field extension and
  satisfy the local height estimate.
* Thus model and Hermitian data give a height metric. Rewrite to
  the classical formula, show descent to closed points, and the
  characterization up to bounded error.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Filter Topology
open OAI.NumberTheory.Transcendence.Arith

public section

namespace OAI.NumberTheory.Vojta.Geometry.LineModel

variable {K : Type} [Field K] [NumberField K]
  {X : Scheme.{0}} {π : X ⟶ Sp K} {L : X.Line}
  (m : LineModel π L)
  {F : Type} [Field F] [NumberField F]

private lemma exists_extension (x : X.pt F) (w : FinPlace F) :
    ∃! y : m.Y.pt (finRing w), y.map (finRing w).subtype = m.j.pt x :=
  extends_affine _ m.base _ fun a => by
    rw [mem_finRing, ← Scheme.pt.pt_comp, m.pb.w, Scheme.pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt,
      RingHom.comp_apply, ← FinPlace.abv_comap]
    exact FinPlace.abv_le_one _ a

/-- The valuative extension to the model. -/
def extPt (x : X.pt F) (w : FinPlace F) : m.Y.pt (finRing w) :=
  (m.exists_extension x w).exists.choose

lemma extPt_map (x : X.pt F) (w : FinPlace F) :
    (m.extPt x w).map (finRing w).subtype = m.j.pt x :=
  (m.exists_extension x w).exists.choose_spec

lemma extPt_unique (x : X.pt F) (w : FinPlace F)
    {y : m.Y.pt (finRing w)} (hy : y.map (finRing w).subtype = m.j.pt x) :
    m.extPt x w = y :=
  (m.exists_extension x w).unique (m.extPt_map x w) hy

lemma specializes (x : X.pt F) (w : FinPlace F) :
    (m.j.pt x).support ⤳ (m.extPt x w).support := by
  rw [← m.extPt_map x w]
  exact Scheme.pt.specializes_support_map ..

lemma eval_extPt (x : X.pt F) (w : FinPlace F)
    {r : m.Y.Raw} (hr : m.Y.RegAt (m.extPt x w).support r) :
    (m.j.pt x).eval r = ↑((m.extPt x w).eval r) := by
  rw [← m.extPt_map x w, Scheme.pt.eval_map_of_reg _ _ _ hr]
  rfl

private def frame (x : X.pt F) (w : FinPlace F) : m.Y.Rawˣ :=
  (m.line.exists_frame' (m.extPt x w).support).choose

private lemma frame_reg (x : X.pt F) (w : FinPlace F) :
    m.line.RegAt (m.extPt x w).support (m.frame x w : m.Y.Raw) :=
  (m.line.exists_frame' (m.extPt x w).support).choose_spec

/-- The finite-place price of the basis vector. See `price_eq`. -/
def price (x : X.pt F) (w : FinPlace F) : ℝ :=
  Real.log (w.abv (x.eval m.iso * (m.j.pt x).eval (m.frame x w)))

lemma price_eq (x : X.pt F) (w : FinPlace F)
    {s : m.Y.Raw} (hs : m.line.RegAt (m.extPt x w).support s)
    (hs' : IsUnit (s (m.extPt x w).support)) :
    m.price x w = Real.log (w.abv (x.eval m.iso * (m.j.pt x).eval s)) := by
  let r : m.Y.Raw := ↑((m.frame x w)⁻¹) * s
  have hr : m.Y.RegAt (m.extPt x w).support r :=
    (m.frame_reg x w).frame_iff'.mp hs
  have hu : IsUnit (r (m.extPt x w).support) :=
    (Pi.isUnit_iff.mp ((m.frame x w)⁻¹).isUnit _).mul hs'
  have e : w.abv ((m.j.pt x).eval r) = 1 := by
    rw [m.eval_extPt x w hr]
    exact le_antisymm ((mem_finRing ..).mp (Subtype.property _))
      ((val_unit w _).mp (hu.map (m.extPt x w).evalOs))
  rw [show s = ↑(m.frame x w) * r from (Units.mul_inv_cancel_left ..).symm,
    map_mul (m.j.pt x).eval, ← mul_assoc, map_mul, e, mul_one]
  rfl

lemma frame_ne (x : X.pt F) (w : FinPlace F)
    {s : m.Y.Raw} (hs : m.line.RegAt (m.extPt x w).support s)
    (hs' : IsUnit (s (m.extPt x w).support)) :
    x.eval m.iso * (m.j.pt x).eval s ≠ 0 := by
  have hu := ((hs.eventually_isUnit hs').filter_mono (m.specializes x w)).self_of_nhds
  exact mul_ne_zero (m.iso.isUnit.map x.eval).ne_zero (hu.map (m.j.pt x).evalOs).ne_zero

private lemma frame_price (x : X.pt F) (w : FinPlace F) {a : F} (ha : a ≠ 0) (n : ℤ)
    {s : m.Y.Raw} (hs : m.line.RegAt (m.extPt x w).support s)
    (hs' : IsUnit (s (m.extPt x w).support)) :
    w.valuation F (a / (x.eval m.iso * (m.j.pt x).eval s)) = WithZero.exp (-n) ↔
    n * Real.log w.step = m.price x w - Real.log (w.abv a) := by
  have hn := m.frame_ne x w hs hs'
  rw [← FinPlace.abv_eq_step_zpow_iff,
    ← Real.log_injOn_pos.eq_iff (w.abv.pos (div_ne_zero ha hn)) (zpow_pos w.step_pos _),
    map_div₀, Real.log_div (w.abv.pos ha).ne' (w.abv.pos hn).ne',
    ← m.price_eq x w hs hs', Real.log_zpow, Int.cast_neg, neg_mul,
    ← neg_inj, neg_sub, neg_neg, eq_comm]

private lemma hasOrder_price (x : X.pt F) (w : FinPlace F) {a : F} (ha : a ≠ 0)
    {n : ℤ} (h : m.HasOrder x w a n) :
    n * Real.log w.step = m.price x w - Real.log (w.abv a) := by
  obtain ⟨y, hy, s, hs, hs', e⟩ := h
  rw [← m.extPt_unique x w hy] at hs hs'
  exact (m.frame_price x w ha n hs hs').mp e

lemma ord_spec (x : X.pt F) (w : FinPlace F) {a : F} (ha : a ≠ 0) :
    m.HasOrder x w a (m.ord x w a) := by
  apply Classical.epsilon_spec
  have hs := m.frame_reg x w
  have hs' := Pi.isUnit_iff.mp (m.frame x w).isUnit (m.extPt x w).support
  have hn := m.frame_ne x w hs hs'
  let b := a / (x.eval m.iso * (m.j.pt x).eval (m.frame x w))
  refine ⟨-WithZero.log (w.valuation F b), m.extPt x w, m.extPt_map x w, _, hs, hs', ?_⟩
  rw [neg_neg, ← FinPlace.abv_eq_step_zpow_iff]
  exact w.abv_eq_step (div_ne_zero ha hn)

lemma ord_price (x : X.pt F) (w : FinPlace F) {a : F} (ha : a ≠ 0) :
    m.ord x w a * Real.log w.step = m.price x w - Real.log (w.abv a) :=
  m.hasOrder_price x w ha (m.ord_spec x w ha)

lemma hasOrder_iff (x : X.pt F) (w : FinPlace F) {a : F} (ha : a ≠ 0) (n : ℤ) :
    m.HasOrder x w a n ↔ m.ord x w a = n := by
  refine ⟨fun h => ?_, fun e => e ▸ m.ord_spec x w ha⟩
  apply Int.cast_injective (α := ℝ)
  exact mul_right_cancel₀ (Real.log_pos w.one_lt_step).ne'
    ((m.ord_price x w ha).trans (m.hasOrder_price x w ha h).symm)

/-- Compute the order with any local frame at the reduction. -/
lemma ord_any_frame (x : X.pt F) (w : FinPlace F) {a : F} (ha : a ≠ 0)
    {s : m.Y.Raw} (hs : m.line.RegAt (m.extPt x w).support s)
    (hs' : IsUnit (s (m.extPt x w).support)) :
    w.valuation F (a / (x.eval m.iso * (m.j.pt x).eval s)) =
      WithZero.exp (-m.ord x w a) :=
  (m.frame_price x w ha _ hs hs').mpr (m.ord_price x w ha)

lemma price_map {G : Type} [Field G] [NumberField G]
    (x : X.pt F) (f : F →+* G) (w : FinPlace G) :
    m.price (x.map f) w = m.price x (w.comap f) := by
  let v := w.comap f
  let g := (f.comp (finRing v).subtype).codRestrict (finRing w) (by
    intro b
    rw [mem_finRing, RingHom.comp_apply, ← FinPlace.abv_comap]
    exact (mem_finRing ..).mp b.property)
  have e : m.extPt (x.map f) w = (m.extPt x v).map g := by
    refine m.extPt_unique _ _ ?_
    rw [Scheme.pt.map_map,
      show (finRing w).subtype.comp g = f.comp (finRing v).subtype from rfl,
      ← Scheme.pt.map_map, m.extPt_map, Scheme.pt.pt_map]
  have sp : (m.extPt (x.map f) w).support ⤳ (m.extPt x v).support := by
    rw [e]
    exact Scheme.pt.specializes_support_map ..
  have h := ((m.frame_reg x v).eventually.filter_mono sp).self_of_nhds
  rw [m.price_eq _ _ h (Pi.isUnit_iff.mp (m.frame x v).isUnit _),
    Scheme.pt.pt_map, Scheme.pt.eval_map, Scheme.pt.eval_map, ← map_mul, ← FinPlace.abv_comap]
  rfl

lemma near (S : CenterSpec)
    {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (x : ∀ i, X.pt (F i)) (w : ∀ i, FinPlace (F i))
    {c : X} (hc : IsCenter u x (fun i => .fin (w i)) c)
    {s : X.Raw} (hs : L.RegAt c s) (hn : IsUnit (s c)) :
    AdNear u (fun i => .fin (w i)) (fun i => m.price (x i) (w i))
      (fun i => Real.log ((Place.fin (w i)).abv ((x i).eval s))) := by
  have := QuasiCompact.compactSpace_of_compactSpace m.base
  have := sep_of_sep m.base
  let z (i) := (m.extPt (x i) (w i)).support
  let d := (u.map z).lim
  have hd : Tendsto z u (𝓝 d) := (u.map z).le_nhds_lim
  have sp : m.j c ⤳ d := by
    refine S.specializes (hc.map m.j) ?_ ?_
    · refine tendsto_nhds.mpr fun U hU hUd => ?_
      filter_upwards [hd (hU.mem_nhds hUd)] with i hi
      exact (m.specializes _ _).mem_open hU hi
    · intro r hr
      refine ⟨0, ?_⟩
      filter_upwards [hd.eventually hr.eventually] with i hi
      rw [m.eval_extPt _ _ hi, Place.abv_fin, Finsupp.zero_apply, Real.exp_zero, ← mem_finRing]
      exact Subtype.property _
  obtain ⟨t, ht⟩ := m.line.exists_frame' d
  have ht' := (ht.eventually.filter_mono sp).self_of_nhds
  have hr := (m.regular c).mul (ht'.pull m.j c)
  rw [div_mul_cancel] at hr
  have hu := Pi.isUnit_iff.mp (m.iso.isUnit.mul (t.isUnit.map m.j.rawMap)) c
  refine AdNear.trans (AdNear.of_eventuallyEq ?_) (hc.change_frame hr hu hs hn)
  filter_upwards [hd.eventually ht.eventually] with i hi
  rw [m.price_eq _ _ hi (Pi.isUnit_iff.mp t.isUnit _), Scheme.pt.eval_pt, ← map_mul]
  rfl


/-! ### Combined metric and formula -/

@[expose] def fullPrice (h : HermitianMetric L) (x : X.pt F) : Place F → ℝ
  | .fin w => m.price x w
  | .inf w => h.price x w

private lemma split_place (p : Place F) :
    ∃ (q : FinPlace F) (r : InfinitePlace F), p = .fin q ∨ p = .inf r := by
  cases p with
  | fin q => exact ⟨q, Classical.ofNonempty, Or.inl rfl⟩
  | inf r =>
    obtain ⟨p, hp⟩ := Place.base_surjective (K := F) (some ⟨2, Nat.prime_two⟩)
    cases p with
    | fin q => exact ⟨q, r, Or.inr rfl⟩
    | inf => simp at hp

private lemma center_congr {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] {x : ∀ i, X.pt (F i)}
    {v v' : ∀ i, Place (F i)} {c : X}
    (h : IsCenter u x v c) (e : ∀ᶠ i in u, v i = v' i) :
    IsCenter u x v' c where
  support := h.support
  upper hs := by
    obtain ⟨C, hc⟩ := h.upper hs
    refine ⟨C, ?_⟩
    filter_upwards [hc, e] with i hi he
    rwa [← he]
  unit_iff hs := by
    rw [h.unit_iff hs]
    refine exists_congr fun C => eventually_congr ?_
    filter_upwards [e] with i hi
    rw [hi]

variable [IsProper π] (S : CenterSpec) (h : HermitianMetric L)

/-- Metric from the pair of models. -/
@[expose] def metric (S : CenterSpec) (h : HermitianMetric L) : HeightMetric L where
  price := m.fullPrice h
  frame {ι u F} _ _ {x v c} hc {s} hs hn := by
    choose q r hor using fun i => split_place (v i)
    rcases Ultrafilter.eventually_or.mp
      (show ∀ᶠ i in u, v i = .fin (q i) ∨ v i = .inf (r i) from Eventually.of_forall hor)
      with e | e
    · obtain ⟨C, hC⟩ := m.near S x q (center_congr hc e) hs hn
      refine ⟨C, ?_⟩
      filter_upwards [hC, e] with i hi he
      rw [he]
      exact hi
    · obtain ⟨C, hC⟩ := h.frame S π x r (center_congr hc e) hs hn
      refine ⟨C, ?_⟩
      filter_upwards [hC, e] with i hi he
      rw [he]
      exact hi

lemma height_map {G : Type} [Field G] [NumberField G] (x : X.pt F) (f : F →+* G) :
    (m.metric S h).height (x.map f) = (m.metric S h).height x := by
  unfold HeightMetric.height
  rw [← Place.weighted_comap f ((m.metric S h).finite_price x)]
  refine finsum_congr fun v => congrArg (v.weight * ·) ?_
  cases v with
  | fin w => exact m.price_map x f w
  | inf w => exact h.price_map x f w

include S in
lemma finite_ord (x : X.pt F) {a : F} (ha : a ≠ 0) :
    Function.HasFiniteSupport fun w => m.ord x w a := by
  obtain ⟨g⟩ := HermitianMetric.exists_metric π L
  have hp : ∀ᶠ v in cofinite, (m.metric S g).price x v = 0 := (m.metric S g).finite_price x
  change ∀ᶠ w in cofinite, m.ord x w a = 0
  filter_upwards [Place.eventually_iff_fin.mp hp,
    Place.eventually_iff_fin.mp (Place.eventually_log a)] with w hw ha'
  apply Int.cast_injective (α := ℝ)
  apply mul_right_cancel₀ (Real.log_pos w.one_lt_step).ne'
  rw [m.ord_price x w ha, show m.price x w = 0 from hw,
    show Real.log (w.abv a) = 0 from ha', sub_zero, Int.cast_zero, zero_mul]

lemma formula_height (x : X.pt F) {a : F} (ha : a ≠ 0) :
    cvHeight m h x a = (m.metric S h).height x := by
  let p := (m.metric S h).price x
  let summ (v : Place F) := v.weight * p v - v.weight * Real.log (v.abv a)
  have hp : Function.HasFiniteSupport (fun v => v.weight * p v) :=
    (m.metric S h).finite_weighted x
  have hl : Function.HasFiniteSupport (fun v : Place F => v.weight * Real.log (v.abv a)) :=
    (Place.hasFiniteSupport_log a).mul_right _
  have sum : ∑ᶠ v, summ v = (m.metric S h).height x := by
    rw [finsum_sub_distrib hp hl, Place.product_formula, sub_zero]
    rfl
  have fin (w : FinPlace F) :
      summ (.fin w) = Real.log w.asIdeal.absNorm * m.ord x w a * (Module.finrank ℚ F : ℝ)⁻¹ := by
    rw [← w.step_pow_deg, Real.log_pow]
    unfold summ
    rw [Place.weight, Place.deg_fin, ← mul_sub, show p (.fin w) = m.price x w from rfl,
      Place.abv_fin, ← m.ord_price x w ha]
    ring
  have inf (w : InfinitePlace F) :
      summ (.inf w) = -(w.mult * Real.log (h.scale (x.map w.embedding) * ‖w.embedding a‖) *
        (Module.finrank ℚ F : ℝ)⁻¹) := by
    have ne : ‖w.embedding a‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero _).mpr ha)
    unfold summ
    rw [Real.log_mul (h.pos _).ne' ne, w.norm_embedding_eq,
      show w a = (Place.inf w).abv a from rfl, Place.weight, Place.deg_inf,
      show p (.inf w) = h.price x w from rfl, HermitianMetric.price]
    ring
  rw [← sum, Place.finsum_split (show Function.HasFiniteSupport summ from hp.sub hl)]
  simp only [fin, inf, ← finsum_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
  unfold cvHeight
  rw [div_eq_mul_inv, sub_mul, sub_eq_add_neg, add_comm]

include S in
lemma exactHeight :
    ∃ f : X → ℝ, IsWeil L f ∧ ∀ {F : Type} [Field F] [NumberField F]
      (x : X.pt F) (a : F), a ≠ 0 → cvHeight m h x a = f x.support := by
  classical
  let f (y : X) :=
    if hF : NumberField (X.residueField y) then
      (m.metric S h).height (X.ptRes y)
    else 0
  have hf {F : Type} [Field F] [NumberField F] (x : X.pt F) :
      f x.support = (m.metric S h).height x := by
    have : NumberField (X.residueField x.support) :=
      NumberField.of_ringEquiv _ _ x.evalRes.rangeRestrictFieldEquiv.symm
    unfold f
    rw [dite_eq_left this, ← m.height_map S h _ x.evalRes, x.ptRes_map_evalRes]
  refine ⟨f, ⟨m.metric S h, 0, fun x => by simp [hf]⟩, ?_⟩
  intro F _ _ x a ha
  rw [hf, m.formula_height S h x ha]

include S in
lemma isWeil_iff (f : X → ℝ) :
    IsWeil L f ↔ ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      |f x.support - cvHeight m h x 1| ≤ C := by
  obtain ⟨g, hg, e⟩ := m.exactHeight S h
  constructor
  · intro hf
    obtain ⟨C, hC⟩ := hf.unique S hg π
    exact ⟨C, fun x => by rw [e x 1 one_ne_zero]; exact hC x⟩
  · rintro ⟨C, hC⟩
    exact hg.congr_bound C (fun x => by rw [← e x 1 one_ne_zero]; exact hC x)

end OAI.NumberTheory.Vojta.Geometry.LineModel
