module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Far
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveGalois
import OAI.NumberTheory.RankCircuits.XL.North.Global

/-!
# Coefficientwise Galois action

Preserves the light ring, and full levels. Conjugation of the special-linear
actions. Fields of definition and finiteness. The essential inputs for
these facts are supplied by the MCurve library.

This part uses the ℘ formulas (`Weighted`), as do various subsequent
parts. Their proofs are delegated (XL Quasi).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open Auto
variable {N : ℕ} [NeZero N] {x : X} {K : Subfield ℂ}

abbrev hSeries (σ : Gal(ℂ/ℚ)) : Series →+* Series := mapH σ.toRingEquiv.toRingHom

lemma widen_auto (σ : Gal(ℂ/ℚ)) (s : ℂ⸨X⸩) :
    widen N (auto σ.toRingEquiv s) = hSeries σ (widen N s) :=
  widen_map ..

lemma auto_shape {σ : Gal(ℂ/ℚ)} {f g} (h : Conjugates N σ.toRingEquiv 0 f g) :
    hSeries σ (qxp (shape f)) = qxp (shape g) := by
  rw [shape_qxp h.left, shape_qxp h.right, ← widen_auto, h.infinity]

variable [Weighted]

lemma exists_diag_on (hx : x ∈ full N) (σ : Gal(ℂ/ℚ)) :
    ∃ y ∈ full N, qxp y = hSeries σ (qxp x) := by
  apply full_induction hx
  case weak =>
    intro f hf
    obtain ⟨g, h⟩ := hf.exists_conjugate σ.toRingEquiv
    exact ⟨_, shape_full h.right, (auto_shape h).symm⟩
  case add =>
    intro _ _ ha hb
    obtain ⟨a, ha, he⟩ := ha
    obtain ⟨b, hb, hf⟩ := hb
    exact ⟨_, add_mem ha hb, by rw [map_add, he, hf, ← map_add, map_add qxp]⟩
  case mul =>
    intro _ _ ha hb
    obtain ⟨a, ha, he⟩ := ha
    obtain ⟨b, hb, hf⟩ := hb
    exact ⟨_, mul_mem ha hb, by rw [map_mul, he, hf, ← map_mul, map_mul qxp]⟩
  case inv =>
    intro _ ha
    obtain ⟨a, ha, he⟩ := ha
    exact ⟨_, inv_mem ha, by rw [map_inv₀, he, ← map_inv₀, map_inv₀ qxp]⟩

lemma exists_diag (σ : Gal(ℂ/ℚ)) :
    ∃ f : X →+* X, ∀ x, qxp (f x) = hSeries σ (qxp x) := by
  have H (x) : ∃ y, qxp y = hSeries σ (qxp x) := by
    obtain ⟨m, hm, hx⟩ := full_cover x
    have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨y, _, hy⟩ := exists_diag_on hx σ
    exact ⟨y, hy⟩
  choose f hf using H
  exact ⟨{
    toFun := f
    map_zero' := qxp_inj (by rw [hf, map_zero, map_zero])
    map_one' := qxp_inj (by rw [hf, map_one, map_one])
    map_add' a b := qxp_inj (by rw [hf, map_add, map_add, map_add, hf, hf])
    map_mul' a b := qxp_inj (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
  }, hf⟩

/-- The diagonal (coefficientwise) action. -/
def diagAct (σ : Gal(ℂ/ℚ)) : X →+* X := (exists_diag σ).choose

lemma diagAct_qxp (σ : Gal(ℂ/ℚ)) (x : X) :
    qxp (diagAct σ x) = hSeries σ (qxp x) :=
  (exists_diag σ).choose_spec x

lemma diagAct_coeff (σ : Gal(ℂ/ℚ)) (x : X) (i : ℚ) :
    (qxp (diagAct σ x)).coeff i = σ ((qxp x).coeff i) := by rw [diagAct_qxp]; rfl

lemma diagAct_const (σ : Gal(ℂ/ℚ)) (c) :
    diagAct σ (constX c) = constX (σ c) := by
  apply qxp_inj
  ext i
  rw [diagAct_coeff, qxp_constX, qxp_constX, HahnSeries.C_apply, HahnSeries.C_apply,
    HahnSeries.coeff_single, HahnSeries.coeff_single]
  split
  · rfl
  · exact map_zero _

lemma diagAct_mul (σ τ : Gal(ℂ/ℚ)) (x : X) :
    diagAct (σ*τ) x = diagAct σ (diagAct τ x) := by
  apply qxp_inj
  ext i
  rw [diagAct_coeff, diagAct_coeff, diagAct_coeff]
  rfl

lemma diagAct_one (x : X) : diagAct 1 x = x := by
  apply qxp_inj
  ext i
  rw [diagAct_coeff]; rfl

lemma diagAct_full (hx : x ∈ full N) (σ : Gal(ℂ/ℚ)) : diagAct σ x ∈ full N := by
  obtain ⟨y, hy, he⟩ := exists_diag_on hx σ
  rwa [qxp_inj ((diagAct_qxp ..).trans he.symm)]

lemma Reads.diagonal {s} (h : Reads N x s) (σ : Gal(ℂ/ℚ)) :
    Reads N (diagAct σ x) (auto σ.toRingEquiv s) := by
  unfold Reads
  rw [diagAct_qxp, widen_auto, h]

lemma diagAct_shape {σ : Gal(ℂ/ℚ)} {f g} (h : Conjugates N σ.toRingEquiv 0 f g) :
    diagAct σ (shape f) = shape g :=
  qxp_inj ((diagAct_qxp ..).trans (auto_shape h))

lemma Light.diagonal (hx : Light x) (σ : Gal(ℂ/ℚ)) : Light (diagAct σ x) := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨n, _, hn⟩ := hf.level
  obtain ⟨g, h⟩ := hn.exists_conjugate σ.toRingEquiv
  rw [diagAct_shape h]
  exact (FieldChart.works h.right).light

lemma diagAct_fixed {σ : Gal(ℂ/ℚ)} (hx : x ∈ based K)
    (h : ∀ c ∈ K, σ c = c) : diagAct σ x = x := by
  apply qxp_inj
  ext i
  rw [diagAct_coeff]
  exact h _ (mem_based.mp hx i)

omit [Weighted] in
lemma mem_of_fixed {z : ℂ}
    (h : ∀ σ : Gal(ℂ/ℚ), (∀ c ∈ K, σ c = c) → σ z = z) : z ∈ K := by
  have h' (σ : Gal(ℂ/K)) : σ z = z :=
    h (σ.restrictScalars ℚ) fun _ hc => σ.commutes ⟨_, hc⟩
  obtain ⟨k,rfl⟩ := North.of_gal_fixed K h'
  exact k.property

lemma based_of_fixed (h : ∀ σ : Gal(ℂ/ℚ), (∀ c ∈ K, σ c = c) → diagAct σ x = x) :
    x ∈ based K := by
  rw [mem_based]
  intro i
  apply mem_of_fixed
  intro σ hσ
  rw [← diagAct_coeff, h σ hσ]

lemma diagAct_based {σ : Gal(ℂ/ℚ)} {L : Subfield ℂ} (hx : x ∈ based K)
    (h : ∀ c ∈ K, σ c ∈ L) : diagAct σ x ∈ based L := by
  rw [mem_based]
  intro i
  rw [diagAct_coeff]
  exact h _ (mem_based.mp hx i)

lemma far_diag (σ : Gal(ℂ/ℚ)) (x) : far (diagAct σ x) = far x := by
  obtain ⟨m, hm, hx⟩ := full_cover x
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨s, hs⟩ := reads hx
  rw [far_def, far_def, hs.diagonal σ, hs, widen_orderTop, widen_orderTop, auto_orderTop]

omit [Weighted] in
lemma sgAct_shape (γ : SG) {f} (hf : Works f) :
    sgAct γ (shape f) = shape (SlashAction.map (0:ℤ) γ⁻¹ f) := by
  rw [sgAct, ratAct_shape _ hf]
  refine congrArg shape (funext fun τ => ?_)
  rw [slash_weight_zero, ← map_inv, sgQ_smul]

/-- Conjugation of SL₂ by the cyclotomic diagonal. -/
lemma diagAct_sg (hx : x ∈ full N) {σ : Gal(ℂ/ℚ)} {γ δ}
    (h : Matches N σ.toRingEquiv γ⁻¹ δ⁻¹) :
    diagAct σ (sgAct γ x) = sgAct δ (diagAct σ x) := by
  apply full_induction hx
  · intro f hf
    obtain ⟨g, he⟩ := hf.exists_conjugate σ.toRingEquiv
    rw [diagAct_shape he, sgAct_shape _ (works he.right), sgAct_shape _ (works hf)]
    apply qxp_inj
    rw [diagAct_qxp, shape_qxp (hf.slash _), shape_qxp (he.right.slash _),
      ← widen_auto, he.slash h]
  · intro _ _ ha hb
    rw [map_add, map_add, ha, hb, ← map_add, ← map_add]
  · intro _ _ ha hb
    rw [map_mul, map_mul, ha, hb, ← map_mul, ← map_mul]
  · intro _ ha
    rw [map_inv₀, map_inv₀, ha, ← map_inv₀, ← map_inv₀]

lemma diagAct_line {u a} (h : Line u⁻¹ a 0) (σ : Gal(ℂ/ℚ)) (x) :
    diagAct σ (ratAct u x) = ratAct u (diagAct σ x) := by
  apply qxp_inj
  ext i
  rw [← mul_div_cancel₀ i h.pos.ne', diagAct_coeff, h.coeff_b0, h.coeff_b0, diagAct_coeff]

omit [Weighted] in
lemma cyc_fixed (hK : HasRoots K N) {σ : Gal(ℂ/ℚ)} (h : ∀ c ∈ K, σ c = c) :
    cyc N σ.toRingEquiv = 1 := by
  symm
  apply cyc_unique
  intro z hz
  rw [Units.val_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hz, pow_one]
  exact h _ (hK _ hz)

lemma sgAct_fiber (hK : HasRoots K N) (hx : x ∈ fiber N K)
    (γ : SG) : sgAct γ x ∈ fiber N K := by
  refine ⟨sgAct_full hx.1 γ, based_of_fixed ?_⟩
  intro σ hσ
  have hm : Matches N σ.toRingEquiv γ⁻¹ γ⁻¹ := by
    rw [Matches, cyc_fixed hK hσ, twist_eq]
    have he : diag (1 : (ZMod N)ˣ) = 1 := by
      rw [diag, ← Matrix.diagonal_one]
      congr 1
      funext i; fin_cases i <;> rfl
    rw [he, one_mul, mul_one]
  rw [diagAct_sg hx.1 hm, diagAct_fixed hx.2 hσ]

lemma conjugates_fiber (hK : HasRoots K N) (hx : x ∈ fiber N K) (i) :
    (conjugates x).coeff i ∈ fiber 1 K :=
  ⟨conjugates_full _ _, conjugates_mem (based K).toSubring
    (fun γ => (sgAct_fiber hK hx γ).2) _⟩

open Polynomial hiding X

/-! ### Descending polynomial descriptions -/

def Here (K : Subfield ℂ) (p : Polynomial ℂ) : Prop := ∀ i, p.coeff i ∈ K

variable {t : X} {p : Polynomial ℂ}

omit [Weighted] in
lemma Here.lift (hp : Here K p) :
    ∃ P : Polynomial K, P.map K.subtype = p :=
  (mem_lifts _).mp ((lifts_iff_coeff_lifts p).mpr (fun i => ⟨⟨_, hp i⟩, rfl⟩))

omit [Weighted] in
lemma Here.eval_mem (hp : Here K p) (R : Subring X)
    (hK : ∀ c ∈ K, constX c ∈ R) (ht : t ∈ R) : aeval t p ∈ R := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hK _ (hp i)) (pow_mem ht _)

omit [Weighted] in
lemma Here.based (hp : Here K p) (ht : t ∈ based K) :
    aeval t p ∈ based K :=
  hp.eval_mem _ (fun _ h => constX_mem_based.mpr h) ht

omit [Weighted] [NeZero N] in
lemma eval_full (ht : t ∈ full N) (p : Polynomial ℂ) :
    aeval t p ∈ full N :=
  Here.eval_mem (K := ⊤) (fun _ => trivial) (full N).toSubring
    (fun _ _ => constX_mem_full ..) ht

omit [Weighted] [NeZero N] in
lemma Here.fiber (hp : Here K p) (ht : t ∈ fiber N K) :
    aeval t p ∈ fiber N K :=
  ⟨eval_full ht.1 p, hp.based ht.2⟩

omit [Weighted] in
lemma Light.eval (ht : Light t) (p : Polynomial ℂ) : Light (aeval t p) :=
  Here.eval_mem (K := ⊤) (fun _ => trivial) lightAlg.toSubring
    (fun _ _ => Light.const _) ht

lemma diagAct_eval (σ : Gal(ℂ/ℚ)) (t) (p : Polynomial ℂ) :
    diagAct σ (aeval t p) =
      aeval (diagAct σ t) (p.map σ.toRingEquiv.toRingHom) := by
  have e : (diagAct σ).comp (algebraMap ℂ X) =
      (algebraMap ℂ X).comp σ.toRingEquiv.toRingHom :=
    RingHom.ext (diagAct_const σ)
  rw [aeval_def, hom_eval₂, aeval_def, eval₂_map, e]

lemma here_of_eval (ht : t ∈ based K) (ht' : Transcendental ℂ t)
    (h : aeval t p ∈ based K) : Here K p := by
  intro i
  apply mem_of_fixed
  intro σ hσ
  have e := diagAct_fixed h hσ
  rw [diagAct_eval, diagAct_fixed ht hσ] at e
  have e' := transcendental_iff_injective.mp ht' e
  exact (coeff_map σ.toRingEquiv.toRingHom i).symm.trans (congrArg (fun q => q.coeff i) e')

/-- If some polynomial multiplier puts x in a Galois-stable subalgebra,
and x,t are defined over K, a multiplier can be chosen over K. -/
lemma descend_denom (ht : t ∈ based K) (hx : x ∈ based K)
    (R : Subalgebra ℂ X)
    (hr : ∀ σ : Gal(ℂ/ℚ), (∀ c ∈ K, σ c = c) → ∀ y ∈ R, diagAct σ y ∈ R)
    (h : ∃ p : Polynomial ℂ, p ≠ 0 ∧ x * aeval t p ∈ R) :
    ∃ p, Here K p ∧ p ≠ 0 ∧ x * aeval t p ∈ R := by
  obtain ⟨q, ⟨hq, hqr⟩, hmin⟩ :=
    (wellFounded_lt.onFun (f := degree)).has_min {p | p ≠ 0 ∧ x * aeval t p ∈ R} h
  let p := q * C q.leadingCoeff⁻¹
  have hp : p.Monic := monic_mul_leadingCoeff_inv hq
  have hd : p.degree = q.degree :=
    degree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hq))
  have hpr : x * aeval t p ∈ R := by
    unfold p; rw [map_mul, ← mul_assoc, aeval_C]
    exact mul_mem hqr (R.algebraMap_mem _)
  refine ⟨p, fun i => mem_of_fixed ?_, hp.ne_zero, hpr⟩
  intro σ hσ
  let p' := p.map σ.toRingEquiv.toRingHom
  have he : p = p' := by
    by_contra hne
    have hr' := hr σ hσ _ hpr
    rw [map_mul, diagAct_eval, diagAct_fixed ht hσ, diagAct_fixed hx hσ] at hr'
    have hs : x * aeval t (p-p') ∈ R := by
      rw [map_sub, mul_sub]
      exact sub_mem hpr hr'
    exact hmin _ ⟨sub_ne_zero.mpr hne, hs⟩ ((Polynomial.degree_sub_lt_left
      (hp.degree_map _).symm hp.ne_zero (hp.trans (hp.map _).symm)).trans_eq hd)
  exact (coeff_map σ.toRingEquiv.toRingHom i).symm.trans
    (congrArg (fun q => q.coeff i) he.symm)

omit [Weighted] in
lemma eval_ne (ht : Transcendental ℂ t) (hp : p ≠ 0) : aeval t p ≠ 0 :=
  fun e => ht ⟨p, hp, e⟩

lemma descend_rat (ht : t ∈ based K) (ht' : Transcendental ℂ t)
    (hx : x ∈ based K)
    (h : ∃ p : Polynomial ℂ, p ≠ 0 ∧ x * aeval t p ∈ (aeval (R := ℂ) t).range) :
    ∃ p q, Here K p ∧ Here K q ∧ q ≠ 0 ∧ x = aeval t p / aeval t q := by
  obtain ⟨q, hq, hn, p, he⟩ := descend_denom ht hx (aeval (R := ℂ) t).range (by
    rintro σ hσ _ ⟨p, rfl⟩
    change diagAct σ (aeval t p) ∈ _
    rw [diagAct_eval, diagAct_fixed ht hσ]
    exact ⟨_, rfl⟩) h
  change aeval t p = _ at he
  refine ⟨p, q, here_of_eval ht ht' ?_, hq, hn, ?_⟩
  · rw [he]
    exact mul_mem hx (hq.based ht)
  exact (eq_div_iff (eval_ne ht' hn)).mpr he.symm

lemma denom_here (hx : x ∈ based K) :
    ∃ p, Here K p ∧ p ≠ 0 ∧ Light (x * aeval jX p) := by
  refine descend_denom (jX_mem K).2 hx lightAlg (fun σ _ _ hy => Light.diagonal hy σ) ?_
  obtain ⟨p, hp, h⟩ := denom_poly x
  exact ⟨p, fun e => hp (by rw [e, map_zero]), h⟩

omit [NeZero N] in
lemma fiber_light (hx : x ∈ fiber N K) :
    ∃ a ∈ fiber N K, ∃ b ∈ fiber N K, Light a ∧ Light b ∧ b ≠ 0 ∧ a/b = x := by
  obtain ⟨p, hp, hn, hl⟩ := denom_here hx.2
  have hm := fiber_mono (one_dvd N) le_rfl (hp.fiber (jX_mem K))
  have hd := eval_ne jX_transc hn
  exact ⟨_, mul_mem hx hm, _, hm, hl, jX_light.eval _, hd, mul_div_cancel_right₀ _ hd⟩

lemma based_light (hx : x ∈ based K) :
    ∃ a ∈ based K, ∃ b ∈ based K, Light a ∧ Light b ∧ b ≠ 0 ∧ a/b = x := by
  have : fiber 0 K = based K := by rw [fiber, full_zero, top_inf_eq]
  simpa only [this] using fiber_light (show x ∈ fiber 0 K by rwa [this])

lemma fiber_one_rat (hx : x ∈ fiber 1 K) :
    ∃ p q, Here K p ∧ Here K q ∧ q ≠ 0 ∧ x = aeval jX p / aeval jX q := by
  apply descend_rat (jX_mem K).2 jX_transc hx.2
  obtain ⟨p, hp, h⟩ := denom_poly x
  exact ⟨p, fun e => hp (by rw [e, map_zero]),
    h.polynomial_level_one (mul_mem hx.1 (eval_full jX_full _))⟩

/-! ### Finiteness -/

lemma Light.coeff_fg (hx : Light x) :
    (Submodule.span ℤ (Set.range (qxp x).coeff)).FG := by
  obtain ⟨m, hm, hx'⟩ := full_cover x
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨L, hl, hc⟩ := (hx.weak hx').small
  refine hl.of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  rw [hx.read hx']
  by_cases hi : i ∈ Set.range (expn m)
  · obtain ⟨j, rfl⟩ := hi
    rw [widen_coeff]
    exact hc j
  rw [widen_out _ hi]
  exact L.zero_mem

lemma Light.coeff_fin (hx : Light x) :
    ∃ s : Finset ℂ, ↑s ⊆ Set.range (qxp x).coeff ∧
      ∀ i, (qxp x).coeff i ∈ Submodule.span ℤ (s : Set ℂ) := by
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hx.coeff_fg
  refine ⟨s, hs, fun i => ?_⟩
  rw [← he]
  exact Submodule.subset_span ⟨i,rfl⟩

lemma Light.based_fin (hx : Light x) (hk : x ∈ based K) :
    ∃ s : Set ℂ, s.Finite ∧ s ⊆ K ∧ x ∈ based (Subfield.closure s) := by
  obtain ⟨s, hs, he⟩ := hx.coeff_fin
  have h : Submodule.span ℤ (s : Set ℂ) ≤
      AddSubgroup.toIntSubmodule (Subfield.closure (s : Set ℂ)).toAddSubgroup :=
    Submodule.span_le.mpr Subfield.subset_closure
  exact ⟨s, s.finite_toSet, hs.trans (Set.range_subset_iff.mpr (mem_based.mp hk)),
    mem_based.mpr fun i => h (he i)⟩

lemma based_fin (hk : x ∈ based K) :
    ∃ s : Set ℂ, s.Finite ∧ s ⊆ K ∧ x ∈ based (Subfield.closure s) := by
  obtain ⟨a, ha, b, hb, ha', hb', _, rfl⟩ := based_light hk
  obtain ⟨s, sf, sk, hs⟩ := ha'.based_fin ha
  obtain ⟨u, uf, uk, hu⟩ := hb'.based_fin hb
  exact ⟨s ∪ u, sf.union uf, Set.union_subset sk uk,
    div_mem (based_mono (Subfield.closure_mono Set.subset_union_left) hs)
      (based_mono (Subfield.closure_mono Set.subset_union_right) hu)⟩

lemma based_fg (x : X) : ∃ s : Set ℂ, s.Finite ∧ x ∈ based (Subfield.closure s) := by
  obtain ⟨s, hs, _, he⟩ := based_fin (show x ∈ based ⊤ by rw [based_top]; trivial)
  exact ⟨s, hs, he⟩

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
