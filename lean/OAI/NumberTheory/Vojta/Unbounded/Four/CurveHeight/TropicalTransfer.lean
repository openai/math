module

public import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.TropicalExpressions
public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Divisor
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Logs
import OAI.NumberTheory.Transcendence.Arith.Adelic.Basic

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

open OAI.NumberTheory.Transcendence.Arith Filter

private lemma uniform {α : Type} (L : α → Emb K → ℝ) (hL : ∀ a, Emb.light (L a))
    (loc : ∀ u : Ultrafilter (α × Emb K), Tendsto Prod.fst u.toFilter cofinite →
      ∃ c : Emb K → ℝ, Emb.light c ∧ ∀ᶠ p in u.toFilter, L p.1 p.2 ≤ c p.2) :
    ∃ c : Emb K → ℝ, Emb.light c ∧ ∀ a v, L a v ≤ c v := by
  by_contra! h
  let T := {c : Emb K → ℝ // Emb.light c}
  have : Nonempty T := ⟨⟨_, Emb.light_zero⟩⟩
  have : IsDirectedOrder T :=
    ⟨fun a b => ⟨⟨_, a.property.max b.property⟩,
      fun _ => le_max_left _ _, fun _ => le_max_right _ _⟩⟩
  choose a v hv using fun c : T => h c.val c.property
  let u := (Ultrafilter.of atTop).map (fun c => (a c, v c))
  have hex : ∃ c : Emb K → ℝ, Emb.light c ∧ ∀ᶠ p in u.toFilter, L p.1 p.2 ≤ c p.2 := by
    rcases (u.map Prod.fst).le_cofinite_or_eq_pure with hg | ⟨x, hx⟩
    · exact loc u hg
    · refine ⟨L x, hL x, ?_⟩
      have hx' : ∀ᶠ y in (u.map Prod.fst).toFilter, y = x := by rw [hx]; simp
      filter_upwards [show ∀ᶠ p in u.toFilter, p.1 = x from hx'] with p hp
      rw [hp]
  obtain ⟨c, hc, hub⟩ := hex
  change ∀ᶠ d in (Ultrafilter.of atTop).toFilter, L (a d) (v d) ≤ c (v d) at hub
  obtain ⟨d, hd, hcd⟩ := (hub.and (Ultrafilter.of_le _
    (eventually_ge_atTop (⟨c, hc⟩ : T)))).exists
  exact (hv d).not_ge (hd.trans (hcd _))

variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [FinitenessOfSupport]

variable (u : Ultrafilter (Place F × Emb K))
    (hu : Tendsto Prod.fst u.toFilter cofinite)

private def Bounded (x : F) : Prop :=
  ∃ c : Emb K → ℝ, Emb.light c ∧ ∀ᶠ p in u.toFilter,
    p.2.abv (p.1.res x) ≤ Real.exp (c p.2)

omit [IsCurve F] [FinitenessOfSupport] in
private lemma bounded_const (x : K) : Bounded u (algebraMap K F x) := by
  refine ⟨_, Emb.light_log x, .of_forall fun p => ?_⟩
  rw [Place.res_algebraMap]
  exact Real.le_exp_log _

include hu in
private lemma mul_bounded {x y : F} (hx : Bounded u x) (hy : Bounded u y) :
    Bounded u (x * y) := by
  obtain ⟨a, ha, ha'⟩ := hx
  obtain ⟨b, hb, hb'⟩ := hy
  refine ⟨_, ha.add hb, ?_⟩
  filter_upwards [ha', hb', hu.eventually (eventually_reg x),
    hu.eventually (eventually_reg y)] with p ha hb hx hy
  rw [p.1.res_mul hx hy]
  exact p.2.abv_mul_le ha hb

/-- Elements whose evaluations at the moving place are bounded, in the adelic sense. -/
private def ringAt (hu : Tendsto Prod.fst u.toFilter cofinite) : ValuationSubring F where
  carrier := {x | Bounded u x}
  zero_mem' := (map_zero (algebraMap K F)) ▸ bounded_const u 0
  one_mem' := (map_one (algebraMap K F)) ▸ bounded_const u 1
  mul_mem' := mul_bounded u hu
  neg_mem' := by
    intro x hx
    have := mul_bounded u hu (bounded_const u (-1)) hx
    simpa using this
  add_mem' := by
    rintro x y ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
    refine ⟨_, (Emb.light_arch (Real.log 2)).add (ha.max hb), ?_⟩
    filter_upwards [ha', hb', hu.eventually (eventually_reg x),
      hu.eventually (eventually_reg y)] with p ha hb hx hy
    rw [p.1.res_add hx hy]
    have hx := ha.trans (Real.exp_le_exp.mpr (le_max_left _ (b p.2)))
    have hy := hb.trans (Real.exp_le_exp.mpr (le_max_right (a p.2) _))
    exact p.2.abv_add_le hx hy
  mem_or_inv_mem' x := by
    rcases Ultrafilter.eventually_or.mp (.of_forall (f := u.toFilter)
      (fun p => le_total (p.2.abv (p.1.res x)) 1)) with h | h
    · exact .inl ⟨_, Emb.light_zero, by simpa⟩
    right
    refine ⟨_, Emb.light_zero, ?_⟩
    filter_upwards [h] with p hp
    rw [Place.res_inv, map_inv₀, Real.exp_zero]
    exact inv_le_one_of_one_le₀ hp

private def Reads (P : Place F) : Prop := ∀ x : F, P.Reg x ↔ Bounded u x

include hu

private lemma ld_div {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∀ᶠ p in u.toFilter, ld (x / y) p.1 p.2 = ld x p.1 p.2 - ld y p.1 p.2 := by
  filter_upwards [hu.eventually (eventually_res_ne_zero hx),
    hu.eventually (eventually_res_ne_zero hy)] with p hx hy
  have he := p.1.res_div (p.1.reg_of_res_ne hx) ((p.1.res_ne_zero_iff.mp hy).2.le)
  rw [ld, ld, ld, he, map_div₀, Real.log_div (p.2.abv.pos hx).ne' (p.2.abv.pos hy).ne']

private lemma reads_le {P : Place F} (hP : Reads u P)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ᶠ p in u.toFilter, ld x p.1 p.2 ≤ ld y p.1 p.2) :
    -P.ord x ≤ -P.ord y := by
  rw [neg_le_neg_iff, ← sub_nonneg, ← Place.ord_div P hx hy]
  refine (hP _).mpr ⟨_, Emb.light_zero, ?_⟩
  filter_upwards [h, ld_div u hu hx hy] with p hp hdiv
  apply (Real.le_exp_log _).trans
  exact Real.exp_le_exp.mpr (show ld (x / y) _ _ ≤ 0 from hdiv.trans_le (sub_nonpos.mpr hp))

/-- An expression reduces to a log-element along the ultrafilter. -/
private lemma branch {d : Divisor F} {L} (h : Tropical d L) :
    ∃ x : F, x ≠ 0 ∧ (∀ᶠ p in u.toFilter, L p.1 p.2 = ld x p.1 p.2) ∧
      ∀ P, Reads u P → d P = -P.ord x := by
  induction h with
  | zero =>
    refine ⟨algebraMap K F 1, by simp, .of_forall fun p => ?_, fun P _ => ?_⟩
    · rw [ld, Place.res_algebraMap, map_one, Real.log_one]
      rfl
    · rw [P.ord_algebraMap, neg_zero]
      rfl
  | of_ne_zero hx =>
    exact ⟨_, hx, .of_forall fun _ => rfl, fun _ _ => by rw [Finsupp.neg_apply, divs_apply]⟩
  | sub _ _ ih jh =>
    obtain ⟨x, hx, ex, dx⟩ := ih
    obtain ⟨y, hy, ey, dy⟩ := jh
    refine ⟨x / y, div_ne_zero hx hy, ?_, fun P hp => ?_⟩
    · filter_upwards [ex, ey, ld_div u hu hx hy] with p ex ey e
      simp only [Pi.sub_apply, ex, ey, e]
    · rw [Finsupp.sub_apply, dx P hp, dy P hp, Place.ord_div P hx hy, neg_sub_neg, neg_sub]
  | sup _ _ ih jh =>
    obtain ⟨x, hx, ex, dx⟩ := ih
    obtain ⟨y, hy, ey, dy⟩ := jh
    rcases Ultrafilter.eventually_or.mp (.of_forall (f := u.toFilter)
      (fun p => le_total (ld x p.1 p.2) (ld y p.1 p.2))) with le | le
    · refine ⟨y, hy, ?_, fun P hp => ?_⟩
      · filter_upwards [ex, ey, le] with p ex ey le
        simp only [Pi.sup_apply, ex, ey, sup_eq_right.mpr le]
      · rw [Finsupp.sup_apply, dx P hp, dy P hp,
          sup_eq_right.mpr (reads_le u hu hp hx hy le)]
    · refine ⟨x, hx, ?_, fun P hp => ?_⟩
      · filter_upwards [ex, ey, le] with p ex ey le
        simp only [Pi.sup_apply, ex, ey, sup_eq_left.mpr le]
      · rw [Finsupp.sup_apply, dx P hp, dy P hp,
          sup_eq_left.mpr (reads_le u hu hp hy hx le)]

private lemma limit_upper {d : Divisor F} {L} (h : Tropical d L) (hd : d ≤ 0) :
    ∃ c : Emb K → ℝ, Emb.light c ∧ ∀ᶠ p in u.toFilter, L p.1 p.2 ≤ c p.2 := by
  obtain ⟨x, hx, ex, dx⟩ := branch u hu h
  have hb : Bounded u x := by
    by_cases ht : ringAt u hu = ⊤
    · change x ∈ ringAt u hu
      rw [ht]; trivial
    obtain ⟨P, hP⟩ := place_of_not_top _ ht (bounded_const u)
    have hd := hd P
    rw [dx P hP] at hd
    exact (hP x).mp (neg_nonpos.mp hd)
  obtain ⟨c, hc, ec⟩ := hb
  refine ⟨c, hc, ?_⟩
  filter_upwards [ex, ec, hu.eventually (eventually_res_ne_zero hx)] with p ex ec hx
  exact ex.trans_le ((Real.log_le_iff_le_exp (p.2.abv.pos hx)).mpr ec)

omit hu

namespace Tropical

variable {d e : Divisor F} {L M : Place F → Emb K → ℝ}

public lemma compare (h : Tropical d L) (g : Tropical e M) (hle : d ≤ e) :
    ∃ c : Emb K → ℝ, Emb.light c ∧ ∀ P v, L P v ≤ M P v + c v := by
  obtain ⟨c, hc, hub⟩ := uniform _ (h.sub g).light
    (fun u hu => limit_upper u hu (h.sub g) (sub_nonpos.mpr hle))
  exact ⟨c, hc, fun P v => sub_le_iff_le_add'.mp (hub P v)⟩

public lemma compare_mean (h : Tropical d L) (g : Tropical e M) (hle : d ≤ e) :
    ∃ C, ∀ P, Emb.mean K (L P) ≤ Emb.mean K (M P) + C := by
  obtain ⟨c, hc, hub⟩ := h.compare g hle
  refine ⟨Emb.mean K c, fun P => ?_⟩
  rw [← map_add]
  exact Emb.mean_mono (h.light P) ((g.light P).add hc) (hub P)

public lemma compare_abs (h : Tropical d L) (g : Tropical d M) :
    ∃ C, ∀ P, |Emb.mean K (L P) - Emb.mean K (M P)| ≤ C := by
  obtain ⟨c, hc⟩ := h.compare_mean g le_rfl
  obtain ⟨b, hb⟩ := g.compare_mean h le_rfl
  exact ⟨max c b, fun P => abs_sub_le_iff.mpr
    ⟨le_max_of_le_left (sub_le_iff_le_add'.mpr (hc P)),
     le_max_of_le_right (sub_le_iff_le_add'.mpr (hb P))⟩⟩

end Tropical

end OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
