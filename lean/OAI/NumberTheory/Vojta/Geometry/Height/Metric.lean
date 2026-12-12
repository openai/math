module

public import OAI.NumberTheory.Vojta.Geometry.Height.WeilProperties
public import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# Formal properties of Weil heights

Including finite support of local formulas, group operations and pullback;
local estimates for any regular section along ultrafilters with center.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence Arith

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {L M : X.Line}

section Local

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

/-- Up to an adelic bound. -/
def AdNear (u : Ultrafilter ι) (v : ∀ i, Place (F i)) (p q : ι → ℝ) : Prop :=
  ∃ C : PlaceBound, ∀ᶠ i in u, |p i - q i| ≤ C (v i).base

variable {u : Ultrafilter ι} {v : ∀ i, Place (F i)} {p q r : ι → ℝ}
variable {x : ∀ i, X.pt (F i)} {c : X}

namespace AdNear

lemma of_eventuallyEq (h : p =ᶠ[u] q) : AdNear u v p q :=
  ⟨0, h.mono fun i hi => by simp [hi]⟩

lemma refl (p : ι → ℝ) : AdNear u v p p :=
  of_eventuallyEq .rfl

lemma symm (h : AdNear u v p q) : AdNear u v q p :=
  let ⟨C, hC⟩ := h
  ⟨C, hC.mono fun _ hi => (abs_sub_comm ..).trans_le hi⟩

lemma trans (h : AdNear u v p q) (k : AdNear u v q r) : AdNear u v p r := by
  obtain ⟨C, hc⟩ := h
  obtain ⟨D, hd⟩ := k
  refine ⟨C+D, ?_⟩
  filter_upwards [hc, hd] with i hi hi'
  exact (abs_sub_le ..).trans (add_le_add hi hi')

lemma add {s : ι → ℝ} (h : AdNear u v p q) (k : AdNear u v r s) :
    AdNear u v (fun i => p i + r i) (fun i => q i + s i) := by
  obtain ⟨C, hc⟩ := h
  obtain ⟨D, hd⟩ := k
  refine ⟨C+D, ?_⟩
  filter_upwards [hc, hd] with i hi hi'
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add hi hi')

lemma neg (h : AdNear u v p q) :
    AdNear u v (fun i => -p i) (fun i => -q i) := by
  obtain ⟨C, hc⟩ := h.symm
  exact ⟨C, hc.mono fun _ hi => by rwa [neg_sub_neg]⟩

end AdNear

namespace IsCenter

lemma eventually_ne (h : IsCenter u x v c) {s : X.Raw}
    (hs : L.RegAt c s) (hn : IsUnit (s c)) :
    ∀ᶠ i in u, (x i).eval s ≠ 0 :=
  (h.support.eventually (hs.eventually_isUnit hn)).mono
    fun i hi => (hi.map (x i).evalOs).ne_zero

/-- Upper bound for a section relative to a local frame. -/
lemma section_upper (h : IsCenter u x v c) {s t : X.Raw} (hs : L.RegAt c s)
    (ht : L.RegAt c t) (hn : IsUnit (t c)) :
    ∃ C : PlaceBound, ∀ᶠ i in u, (x i).eval s ≠ 0 →
      Real.log ((v i).abv ((x i).eval s)) - Real.log ((v i).abv ((x i).eval t))
        ≤ C (v i).base := by
  obtain ⟨r, hr, he⟩ := ht.exists_inv hn
  change X.Raw at r
  have hrs : (1 : X.Line).RegAt c (s * r) := by simpa only [mul_inv_cancel] using hs.mul hr
  obtain ⟨C, hc⟩ := h.upper hrs.scheme
  refine ⟨C, ?_⟩
  filter_upwards [hc, h.support.eventually he, h.eventually_ne ht hn] with i hi he ht hs
  have e : (x i).eval t * (x i).eval r = 1 := by
    rw [← map_mul, ← map_one (x i).eval]
    exact (x i).eval_congr he
  have er := eq_inv_of_mul_eq_one_right e
  rw [map_mul, er, ← div_eq_mul_inv, map_div₀] at hi
  have hs := (v i).abv.pos hs
  have ht := (v i).abv.pos ht
  rw [← Real.log_div hs.ne' ht.ne', Real.log_le_iff_le_exp (div_pos hs ht)]
  exact hi

lemma change_frame (h : IsCenter u x v c) {s t : X.Raw}
    (hs : L.RegAt c s) (hs' : IsUnit (s c)) (ht : L.RegAt c t) (ht' : IsUnit (t c)) :
    AdNear u v (fun i => Real.log ((v i).abv ((x i).eval s)))
      (fun i => Real.log ((v i).abv ((x i).eval t))) := by
  obtain ⟨C, hc⟩ := h.section_upper hs ht ht'
  obtain ⟨D, hd⟩ := h.section_upper ht hs hs'
  refine ⟨C ⊔ D, ?_⟩
  filter_upwards [hc, hd, h.eventually_ne hs hs', h.eventually_ne ht ht'] with i hi hj is it
  exact abs_le.mpr ⟨neg_le.mp (by rw [neg_sub]; exact le_max_of_le_right (hj it)),
    le_max_of_le_left (hi is)⟩

end IsCenter

namespace HeightMetric

lemma near (m : HeightMetric L) (h : IsCenter u x v c)
    {s : X.Raw} (hs : L.RegAt c s) (hs' : IsUnit (s c)) :
    AdNear u v (fun i => m.price (x i) (v i))
      (fun i => Real.log ((v i).abv ((x i).eval s))) :=
  m.frame h hs hs'

lemma upper (m : HeightMetric L) (h : IsCenter u x v c)
    {s : X.Raw} (hs : L.RegAt c s) :
    ∃ C : PlaceBound, ∀ᶠ i in u, (x i).eval s ≠ 0 →
      Real.log ((v i).abv ((x i).eval s)) - m.price (x i) (v i) ≤ C (v i).base := by
  obtain ⟨t, ht⟩ := L.exists_frame' c
  have ht' := Pi.isUnit_iff.mp t.isUnit c
  obtain ⟨C, hc⟩ := h.section_upper hs ht ht'
  obtain ⟨D, hd⟩ := (m.near h ht ht').symm
  refine ⟨C+D, ?_⟩
  filter_upwards [hc, hd] with i hi hj hx
  simpa only [Finsupp.add_apply, sub_add_sub_cancel] using
    add_le_add (hi hx) (abs_le.mp hj).2

end HeightMetric

end Local

namespace HeightMetric

/-- To construct a metric it suffices to check closeness to a single local
frame at each center. -/
def ofFrame (p : ∀ {F : Type} [Field F] [NumberField F], X.pt F → Place F → ℝ)
    (h : ∀ {ι : Type} {u : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)]
      [∀ i, NumberField (F i)] {x : ∀ i, X.pt (F i)} {v : ∀ i, Place (F i)}
      {c : X}, IsCenter u x v c →
        ∃ s : X.Raw, L.RegAt c s ∧ IsUnit (s c) ∧
          AdNear u v (fun i => p (x i) (v i))
            (fun i => Real.log ((v i).abv ((x i).eval s)))) :
    HeightMetric L where
  price := p
  frame hc _ ht ht' := by
    obtain ⟨s, hs, hs', he⟩ := h hc
    exact he.trans (hc.change_frame hs hs' ht ht')

def principal (s : X.Rawˣ) : HeightMetric (X.principalLine s) :=
  ofFrame (fun x v => Real.log (v.abv (x.eval s)))
    (fun _ => ⟨_, X.reg_principalLine s _, Pi.isUnit_iff.mp s.isUnit _, AdNear.refl _⟩)

def pull (m : HeightMetric L) (f : Y ⟶ X) : HeightMetric (f.lineMap L) :=
  ofFrame (fun y v => m.price (f.pt y) v) (by
    intro ι u F _ _ y v c h
    obtain ⟨s, hs⟩ := L.exists_frame' (f c)
    refine ⟨_, hs.pull f c, Pi.isUnit_iff.mp (s.isUnit.map f.rawMap) c, ?_⟩
    simpa only [Scheme.pt.eval_pt] using
      m.near (h.map f) hs (Pi.isUnit_iff.mp s.isUnit _))

def mul (l : HeightMetric L) (m : HeightMetric M) : HeightMetric (L * M) :=
  ofFrame (fun x v => l.price x v + m.price x v) (by
    intro ι u F _ _ x v c h
    obtain ⟨s, hs⟩ := L.exists_frame' c
    obtain ⟨t, ht⟩ := M.exists_frame' c
    have hs' := Pi.isUnit_iff.mp s.isUnit c
    have ht' := Pi.isUnit_iff.mp t.isUnit c
    refine ⟨_, hs.mul ht, hs'.mul ht', ((l.near h hs hs').add (m.near h ht ht')).trans ?_⟩
    refine AdNear.of_eventuallyEq (Eventually.of_forall fun i => ?_)
    have ne (r : X.Rawˣ) : (v i).abv ((x i).eval r) ≠ 0 :=
      ((r.isUnit.map (x i).eval).map (v i).abv).ne_zero
    dsimp only
    rw [map_mul, map_mul, Real.log_mul (ne s) (ne t)])

def inv (m : HeightMetric L) : HeightMetric L⁻¹ :=
  ofFrame (fun x v => -m.price x v) (by
    intro ι u F _ _ x v c h
    obtain ⟨s, hs⟩ := L.exists_frame' c
    refine ⟨_, hs.inv, Pi.isUnit_iff.mp (s⁻¹).isUnit c,
      (m.near h hs (Pi.isUnit_iff.mp s.isUnit c)).neg.trans ?_⟩
    refine AdNear.of_eventuallyEq (Eventually.of_forall fun i => ?_)
    have e : (x i).eval ↑(s⁻¹) = ((x i).eval s)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
    dsimp only
    rw [e, map_inv₀, Real.log_inv])

variable {F : Type} [Field F] [NumberField F]

private lemma center_const (x : X.pt F) (u : Ultrafilter (Place F))
    (hu : (u : Filter (Place F)) ≤ cofinite) :
    IsCenter u (fun _ => x) (fun v => v) x.support where
  support := tendsto_const_nhds
  upper {s} _ := ⟨0, ((Place.eventually_le_one (x.eval s)).filter_mono hu).mono
    fun _ hi => by simpa using hi⟩
  unit_iff {s} _ := by
    rw [← isUnit_map_iff x.evalOs, ← Scheme.pt.eval_def, isUnit_iff_ne_zero]
    constructor
    · intro h
      exact ⟨0, ((Place.eventually_one h).filter_mono hu).mono fun _ hi => by simp [hi]⟩
    · rintro ⟨C, hc⟩
      obtain ⟨v, hv⟩ := hc.exists
      exact v.abv.pos_iff.mp ((Real.exp_pos _).trans_le hv)

lemma finite_price (m : HeightMetric L) (x : X.pt F) :
    Function.HasFiniteSupport (m.price x) := by
  change ∀ᶠ v in cofinite, m.price x v = 0
  refine mem_iff_ultrafilter.mpr fun u hu => ?_
  change ∀ᶠ v in u, m.price x v = 0
  obtain ⟨s, hs⟩ := L.exists_frame' x.support
  obtain ⟨C, hC⟩ := m.frame (center_const x u hu) hs (Pi.isUnit_iff.mp s.isUnit _)
  have ev : ∀ᶠ v : Place F in u, C v.base = 0 :=
    hu (Place.hasFiniteSupport_base C.hasFiniteSupport)
  filter_upwards [hC, ev, (Place.eventually_log (x.eval s)).filter_mono hu] with v hv h1 h2
  simpa [h1, h2] using hv

lemma finite_weighted (m : HeightMetric L) (x : X.pt F) :
    Function.HasFiniteSupport fun v : Place F => v.weight * m.price x v :=
  (m.finite_price x).mul_right Place.weight

lemma height_principal (s : X.Rawˣ) (x : X.pt F) :
    (principal s).height x = 0 :=
  Place.product_formula (x.eval s)

lemma height_pull (m : HeightMetric L) (f : Y ⟶ X) (y : Y.pt F) :
    (m.pull f).height y = m.height (f.pt y) := rfl

lemma height_mul (l : HeightMetric L) (m : HeightMetric M) (x : X.pt F) :
    (l.mul m).height x = l.height x + m.height x := by
  simpa only [← mul_add] using!
    finsum_add_distrib (l.finite_weighted x) (m.finite_weighted x)

lemma height_inv (m : HeightMetric L) (x : X.pt F) :
    m.inv.height x = -m.height x := by
  simp only [height, inv, ofFrame, mul_neg, finsum_neg_distrib]

end HeightMetric

namespace IsWeil

variable {h k : X → ℝ}

lemma principal (s : X.Rawˣ) : IsWeil (X.principalLine s) (fun _ => 0) :=
  ⟨HeightMetric.principal s, 0, fun _ => by simp [HeightMetric.height_principal]⟩

lemma one : IsWeil (1 : X.Line) (fun _ => 0) := by
  simpa only [map_one] using principal (1 : X.Rawˣ)

lemma pull (hh : IsWeil L h) (f : Y ⟶ X) :
    IsWeil (f.lineMap L) (fun y => h (f y)) :=
  let ⟨m, C, hm⟩ := hh
  ⟨m.pull f, C, fun y => hm (f.pt y)⟩

lemma mul (hh : IsWeil L h) (hk : IsWeil M k) :
    IsWeil (L * M) (fun x => h x + k x) := by
  obtain ⟨l, C, hl⟩ := hh
  obtain ⟨m, D, hm⟩ := hk
  refine ⟨l.mul m, C+D, fun x => ?_⟩
  rw [HeightMetric.height_mul, add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (hl x) (hm x))

lemma iso (hh : IsWeil L h) (e : L.Isomorphic M) : IsWeil M h := by
  obtain ⟨s, rfl⟩ := e
  simpa only [zero_add] using (principal s).mul hh

lemma inv (hh : IsWeil L h) : IsWeil L⁻¹ (fun x => -h x) := by
  obtain ⟨m, C, hm⟩ := hh
  refine ⟨m.inv, C, fun x => ?_⟩
  rw [HeightMetric.height_inv, neg_sub_neg, abs_sub_comm]
  exact hm x

lemma div (hh : IsWeil L h) (hk : IsWeil M k) :
    IsWeil (L / M) (fun x => h x - k x) := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using hh.mul hk.inv

lemma pow (hh : IsWeil L h) (n : ℕ) : IsWeil (L ^ n) (fun x => n * h x) := by
  induction n with
  | zero => simpa using (one (X := X))
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul hh

lemma congr_bound (hh : IsWeil L h) (C : ℝ)
    (he : ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      |k x.support - h x.support| ≤ C) : IsWeil L k :=
  let ⟨m, D, hd⟩ := hh
  ⟨m, C+D, fun x => (abs_sub_le ..).trans (add_le_add (he x) (hd x))⟩

end IsWeil

variable (S : CenterSpec) {K : Type} [Field K] [NumberField K]

/-- Uniformize a bound by testing ultrafilters at centers. -/
lemma CenterSpec.uniform (S : CenterSpec) (π : X ⟶ Sp K) [IsProper π]
    (P : ∀ {F : Type} [Field F] [NumberField F], X.pt F → Place F → ℝ → Prop)
    (mono : ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) (v : Place F),
      Monotone (P x v))
    (test : ∀ {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
      [∀ i, Field (F i)] [∀ i, NumberField (F i)]
      {x : ∀ i, X.pt (F i)} {v : ∀ i, Place (F i)} {c : X}, IsCenter u x v c →
        ∃ C : PlaceBound, ∀ᶠ i in u, P (x i) (v i) (C (v i).base)) :
    ∃ C : PlaceBound, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) (v : Place F),
      P x v (C v.base) := by
  by_contra! h
  choose F fld nf x v h using h
  let u := Ultrafilter.of (atTop (α := PlaceBound))
  obtain ⟨c, hc⟩ := S.exists_center π u x v
  obtain ⟨C, hC⟩ := test hc
  have ev : ∀ᶠ D in u, C ≤ D := Ultrafilter.of_le _ (eventually_ge_atTop C)
  obtain ⟨D, he, le⟩ := (hC.and ev).exists
  exact h D (mono _ _ (le _) he)

include S in
lemma HeightMetric.uniform_upper (m : HeightMetric L) (π : X ⟶ Sp K) [IsProper π]
    {s : X.Raw} (hs : L.Reg s) :
    ∃ C : PlaceBound, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) (v : Place F),
      x.eval s ≠ 0 → Real.log (v.abv (x.eval s)) - m.price x v ≤ C v.base :=
  S.uniform π (fun x v C => x.eval s ≠ 0 →
    Real.log (v.abv (x.eval s)) - m.price x v ≤ C)
    (fun _ _ _ _ le h hn => (h hn).trans le)
    (fun h => m.upper h (hs _))

lemma PlaceBound.weighted_sub_le (C : PlaceBound) {f g : Place K → ℝ}
    (hf : Function.HasFiniteSupport f) (hg : Function.HasFiniteSupport g)
    (h : ∀ v, f v - g v ≤ C v.base) :
    (∑ᶠ v : Place K, v.weight * f v) - (∑ᶠ v : Place K, v.weight * g v) ≤
      ∑ᶠ b, C b := by
  have hf' : Function.HasFiniteSupport (fun v : Place K => v.weight * f v) :=
    hf.mul_right Place.weight
  have hg' : Function.HasFiniteSupport (fun v : Place K => v.weight * g v) :=
    hg.mul_right Place.weight
  rw [← finsum_sub_distrib hf' hg', ← Place.weighted_base K C.hasFiniteSupport]
  refine finsum_le_finsum (hf'.sub hg')
    ((Place.hasFiniteSupport_base C.hasFiniteSupport).mul_right Place.weight) (fun v => ?_)
  simpa only [Pi.sub_apply, Pi.mul_apply, ← mul_sub] using
    mul_le_mul_of_nonneg_left (h v) v.weight_pos.le

namespace IsWeil

include S

lemma lower {h : X → ℝ} (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    {s : X.Raw} (hs : L.Reg s) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      IsUnit (s x.support) → C ≤ h x.support := by
  obtain ⟨m, C, hm⟩ := hh
  obtain ⟨D, hD⟩ := m.uniform_upper S π hs
  refine ⟨-C - ∑ᶠ b, D b, fun x hx => ?_⟩
  have hn : x.eval s ≠ 0 := (hx.map x.evalOs).ne_zero
  have e := D.weighted_sub_le (Place.hasFiniteSupport_log (x.eval s)) (m.finite_price x)
    (fun v => hD x v hn)
  rw [Place.product_formula, ← HeightMetric.height] at e
  linarith only [e, (abs_le.mp (hm x)).1]

lemma lower_big {h : X → ℝ} (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π] (hL : Big L) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ C : ℝ,
      ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F), x.support ∉ Z → C ≤ h x.support := by
  obtain ⟨n, hn, s, hs, ⟨x, hx⟩, _⟩ := hL
  obtain ⟨C, hC⟩ := (hh.pow n).lower S π hs
  refine ⟨_, (X.unitOpen s).isOpen.isClosed_compl, ?_, C / n, fun y hy => ?_⟩
  · intro he
    exact he.ge (Set.mem_univ x) (hs.mem_unitOpen.mpr hx)
  · exact (div_le_iff₀' (by positivity)).mpr (hC y (hs.mem_unitOpen.mp (not_not.mp hy)))

lemma unique {h k : X → ℝ} (hh : IsWeil L h) (hk : IsWeil L k) (π : X ⟶ Sp K) [IsProper π] :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      |h x.support - k x.support| ≤ C := by
  have d := hh.div hk
  have e := hk.div hh
  rw [div_self'] at d e
  obtain ⟨C, hC⟩ := d.lower S π (LineBundle.reg_one _)
  obtain ⟨D, hD⟩ := e.lower S π (LineBundle.reg_one _)
  refine ⟨max (-C) (-D), fun x => abs_le.mpr ⟨?_, ?_⟩⟩
  · exact (neg_le.mp (le_max_left ..)).trans (hC x isUnit_one)
  · refine le_max_of_le_right (le_neg.mp ?_)
    simpa only [neg_sub] using hD x isUnit_one

end IsWeil

end OAI.NumberTheory.Vojta.Geometry
