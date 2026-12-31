module

public import OAI.NumberTheory.Langlands.Relative.Lower

import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.IndexNormal

/-!
# The fundamental class transfer theorem

Assume that on restriction to every subgroup:

1. `H¹` vanishes;
2. our relative class generates `H²`, with order the order of the group.

Then transfer identifies abelianization with invariants (assuming `ψ` surjective,
and modulo its kernel).

Proof: the cyclic case follows from the explicit calculation of cyclic cohomology.
For p-groups, induct using a cyclic quotient and the comparison of relative classes
on lowering the level. Then combine using Sylow.
-/

public section

noncomputable section

/-!
## Cyclic case

The value of the trace at a lift of a generator computes the relative
class modulo norms. For fundamental classes (generators with expected
order) this leads to the trace identifying abelianization with invariants.
-/

namespace OAI.NumberTheory.Langlands.Relative

open CFT

variable {E G A : Type} [Group E] [Group G] [CommGroup A]
  {p : E →* G} {ρ : Act G A} (R : Relative p ρ)

/-- One can compute the trace by evaluating a representative cocycle. -/
theorem exists_cycEval_trace [Fintype G] (x) :
    ∃ z, H2.mk ρ z = R.cls ∧ cycEval ρ (p x) z = R.trace x := by
  classical
  let t (g) := if g = p x then x else R.sec g
  have ht (g) : p (t g) = g := by
    by_cases h : g = p x <;> simp [t, h]
  refine ⟨R.cocycle t ht, R.mk_cocycle t ht, ?_⟩
  change (∏ g, (R.cocycle t ht).val g (p x)) = _
  rw [R.trace_prod _ t ht]
  simp only [cocycle_val, show t (p x) = x from ite_eq_left rfl]

theorem trace_generator [Finite G] (x) (hx : Generates (p x)) :
    R.trace x = R.ψ (x ^ Nat.card G) := by
  classical
  let := Fintype.ofFinite G
  let t (g) := if g = 1 then 1 else R.sec g
  have ht (g) : p (t g) = g := by
    by_cases h : g = 1 <;> simp [t, h]
  have ht1 : t 1 = 1 := ite_eq_left rfl
  let u g := R.ψ (t g * x / t (g * p x))
  have key (n) :
      ∏ i ∈ Finset.range n, u (p x ^ i) = R.ψ (x ^ n / t (p x ^ n)) := by
    induction n with
    | zero => simp [ht1]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, pow_succ, pow_succ]
      symm
      rw [← R.ratio_trans (y := t (p x ^ n) * x) (by simp [ht]) (by simp [ht]),
        mul_div_mul_right_eq_div]
  rw [R.trace_prod x t ht]
  change (∏ g, u g) = _
  rw [← prod_range_generator hx, key, pow_card_eq_one, ht1, div_one, Nat.card_eq_fintype_card]

/-- The cyclic symbol for the trace of a generator lift. -/
theorem symbol_trace [Finite G] (x) (hx : Generates (p x))
    (χ : G →* Multiplicative QZ) (hχ : (χ (p x)).toAdd = QZ.frac (Nat.card G)) :
    symbol ρ χ (R.trace x) (R.trace_fixed x) = R.cls := by
  let := Fintype.ofFinite G
  obtain ⟨z, hz, he⟩ := R.exists_cycEval_trace x
  simpa only [he, hz] using symbol_cycEval ρ hx χ hχ z

/-- Cohomological hypothesis at a single level. -/
structure Regular (ρ : Act G A) (u : H2 ρ) : Prop where
  vanH1 : VanH1 ρ
  order : orderOf u = Nat.card G
  generates : Generates u

/-- The trace recovers the expected abelianization modulo the kernel of ψ. -/
structure Universal (R : Relative p ρ) : Prop where
  lift (a : A) (ha : ∀ g, ρ g a = a) : ∃ x, R.trace x = a
  kernel {B : Type} [CommGroup B] (χ : E →* B)
    (hc : ∀ x, p x = 1 → R.ψ x = 1 → χ x = 1)
    (x : E) (hx : R.trace x = 1) : χ x = 1

variable [Finite G]

variable (ρ) in
theorem cyclic_exponent {s : G} (hs : Generates s) (u : H2 ρ) :
    u ^ Nat.card G = 1 := by
  let := Fintype.ofFinite G
  obtain ⟨z, rfl⟩ := H2.mk_surjective ρ u
  rw [← map_pow, cyc_mk_eq_one ρ hs, map_pow]
  refine ⟨cycEval ρ s z, ?_⟩
  change (∏ g, ρ g (cycEval ρ s z)) = _
  simp only [cycEval_fixed, Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

private theorem cyclic_lift (ho : R.Onto) (hg : Generates R.cls)
    (x : E) (hx : Generates (p x)) (a) (ha : ∀ g, ρ g a = a) :
    ∃ y, R.trace y = a := by
  let := Fintype.ofFinite G
  obtain ⟨χ, hχ⟩ := exists_char hx
  obtain ⟨z, -, he⟩ := exists_cycEval ρ χ hχ a ha
  obtain ⟨n, hn⟩ := hg (H2.mk ρ z)
  obtain ⟨w, hw, hw'⟩ := R.exists_cycEval_trace x
  rw [← hw, ← map_pow] at hn
  have e : H2.mk ρ (z / w ^ n) = 1 := by rw [map_div, hn, div_self']
  rw [cyc_mk_eq_one ρ hx, map_div, map_pow, he, hw'] at e
  obtain ⟨b, hb⟩ := e
  obtain ⟨y, hy, rfl⟩ := ho b
  have hy' : R.trace y = a / R.trace x ^ n := (R.trace_ker y hy).trans hb
  exact ⟨y * x ^ n, by rw [map_mul, map_pow, hy', div_mul_cancel]⟩

private theorem cyclic_trace_one (hg : orderOf R.cls = Nat.card G)
    (x : E) (hx : Generates (p x)) (y : E) (hy : R.trace y = 1) :
    p y = 1 := by
  let := Fintype.ofFinite G
  obtain ⟨n, hn⟩ := hx (p y)
  obtain ⟨w, hw, he⟩ := R.exists_cycEval_trace x
  have e : R.cls ^ n = 1 := by
    rw [← hw, ← map_pow, cyc_mk_eq_one ρ hx, map_pow, he]
    refine ⟨R.ψ (x ^ n / y), ?_⟩
    change (∏ g, ρ g (R.ψ (x ^ n / y))) = _
    rw [← R.trace_ker _ (by simp [hn]), map_div, hy, div_one, map_pow]
  have hd := orderOf_dvd_of_pow_eq_one e
  rw [hg] at hd
  obtain ⟨k, rfl⟩ := hd
  rw [← hn, pow_mul, pow_card_eq_one', one_pow]

/-- Fundamental class transfer theorem, cyclic case. -/
theorem cyclic_universal {s : G} (hs : Generates s)
    (ho : R.Onto) (h : Regular ρ R.cls) :
    R.Universal := by
  let := Fintype.ofFinite G
  obtain ⟨x, rfl⟩ := R.surj s
  refine ⟨R.cyclic_lift ho h.generates x hs, ?_⟩
  intro B _ χ hc y hy
  have hpy := R.cyclic_trace_one h.order x hs y hy
  have norm : coeffNorm ρ (R.ψ y) = 1 :=
    (R.trace_ker y hpy).symm.trans hy
  obtain ⟨a, ha⟩ := (vanH1_iff ρ hs).mp h.vanH1 (R.ψ y) norm
  obtain ⟨z, hz, rfl⟩ := ho a
  have he : p (x * z / x) = 1 := by simp [hz]
  have : χ (y * z / (x * z / x)) = 1 := by
    have he' : p (y * z) = 1 := by rw [map_mul, hpy, hz, one_mul]
    apply hc _ (by rw [map_div, he', he, div_self'])
    rw [R.div he' he, R.mul hpy hz, R.conj _ hz, ha, div_mul_cancel, div_self']
  rwa [map_div, map_mul, map_div, map_mul, mul_comm (χ x), mul_div_cancel_right,
    mul_div_cancel_right] at this

end OAI.NumberTheory.Langlands.Relative

/-! ## General case -/

namespace OAI.NumberTheory.Langlands.Relative

open GroupTheory.Langlands RepresentationTheory.Langlands

open CFT

variable {E G A : Type} [Group E] [Group G] [CommGroup A]
  {p : E →* G} {ρ : Act G A} (R : Relative p ρ)
variable {G' A' : Type} [Group G'] [CommGroup A']
  {ρ' : Act G' A'}

/-- Fundamental class axioms for a finite group and module. -/
@[expose] def Fundamental (ρ : Act G A) (u : H2 ρ) : Prop :=
  ∀ {H : Type} [Group H] [Finite H] (f : H →* G), Function.Injective f →
    Regular (ρ.comp f) (H2.map ρ _ f (.id _) (by intro _ _; rfl) u)

variable [Finite G]

theorem Fundamental.regular {u : H2 ρ} (h : Fundamental ρ u) :
    Regular ρ u := by
  rw [← H2.map_id ρ u]
  exact h (.id G) Function.injective_id

omit [Finite G] in
theorem Fundamental.res (h : Fundamental ρ R.cls) (H : Subgroup G) :
    Fundamental (ρ.comp H.subtype) (R.res H).cls := by
  intro K _ _ f hf
  rw [res_cls, H2.map_comp]
  exact h (H.subtype.comp f) (Subtype.val_injective.comp hf)

variable [Finite G'] {f : G →* G'} {i : A' →* A}
  {S : Relative (f.comp p) ρ'}

omit [Finite G'] in
/-- Inflation injectivity in the fundamental situation. -/
theorem Fundamental.injective {u : H2 ρ} (h : Fundamental ρ u)
    (d : IsInflation ρ' ρ f i) :
    Function.Injective (H2.map ρ' ρ f i d.equivariant) := by
  have hk : VanH1 (ρ.comp f.ker.subtype) := (h _ Subtype.val_injective).vanH1
  exact d.h2_injective hk

private theorem cyclic_lower_regular {s : G'} (hs : Generates s)
    (h : Fundamental ρ R.cls) (d : IsInflation ρ' ρ f i) (l : R.Lowers f i S) :
    Regular ρ' S.cls := by
  have ho : orderOf R.cls = Nat.card f.ker * Nat.card G' := by
    rw [h.regular.order, ← f.ker.card_mul_index, Subgroup.index_ker,
      f.range_eq_top_of_surjective d.surjective, Subgroup.card_top]
  refine ⟨vanH1_lower d h.regular.vanH1, ?_, fun x => ?_⟩
  · rw [← orderOf_injective _ (h.injective d), l.cls d.equivariant,
      orderOf_pow_of_dvd Nat.card_pos.ne' (by rw [ho]; exact dvd_mul_right ..), ho]
    exact Nat.div_eq_of_eq_mul_right Nat.card_pos rfl
  · obtain ⟨n, hn⟩ := h.regular.generates (H2.map ρ' ρ f i d.equivariant x)
    have dvd : Nat.card f.ker ∣ n := by
      apply (Nat.mul_dvd_mul_iff_right (show 0 < Nat.card G' from Nat.card_pos)).mp
      rw [← ho]
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul, hn, ← map_pow, cyclic_exponent ρ' hs, map_one]
    obtain ⟨m, rfl⟩ := dvd
    refine ⟨m, h.injective d ?_⟩
    rw [map_pow, l.cls d.equivariant, ← pow_mul, hn]

omit [Finite G] [Finite G'] in
theorem low_onto (d : IsInflation ρ' ρ f i) (l : R.Lowers f i S)
    (u : (R.res f.ker).Universal) : S.Onto := by
  intro a
  obtain ⟨x, hx⟩ := u.lift (i a) (fun h => d.fixed a h h.prop)
  exact ⟨x, x.prop, d.injective ((l x).trans hx)⟩

private theorem quotient_step (f : G →* G') (hf : Function.Surjective f)
    {s : G'} (hs : Generates s) (h : Fundamental ρ R.cls) (u : (R.res f.ker).Universal) :
    R.Universal := by
  obtain ⟨B, τ, d⟩ := exists_descent ρ f hf
  obtain ⟨S, l⟩ := R.exists_lower _ _ d
  have v := S.cyclic_universal hs (R.low_onto d l u) (R.cyclic_lower_regular hs h d l)
  constructor
  · intro a ha
    obtain ⟨a', rfl⟩ := d.invariants a (fun g _ => ha g)
    obtain ⟨x, hx⟩ := v.lift a' ((fixed_iff d a').mp ha)
    exact ⟨x, by rw [← l.trace, hx]⟩
  · intro M _ χ hc x hx
    apply v.kernel χ _ x
    · apply d.injective
      rw [l.trace, hx, map_one]
    · intro y hy hy'
      let z : f.ker.comap p := ⟨y, hy⟩
      refine u.kernel (χ.comp (f.ker.comap p).subtype)
        (fun t ht ht' => hc t ((sub_eq_one_iff _ t).mp ht) (by rwa [res_psi] at ht'))
        z ?_
      rw [← l z, show (z : E) = y from rfl, hy', map_one]

private theorem ver_kernel {D : Type} [Group D] (j : D →* E) (hj : Function.Injective j)
    [j.range.FiniteIndex] (a : D →* A) (b : D →* A')
    (h : ∀ x, a x = 1 → b x = 1)
    (x : E) (hx : ver j a x = 1) : ver j b x = 1 := by
  let := Fintype.ofFinite (E ⧸ j.range)
  let s : CosetSection j := default
  rw [ver_eq_prod _ _ hj s] at hx ⊢
  have : (∏ i, a.prod b (s.cocycle x i)) ∈ (a.prod b).range :=
    Subgroup.prod_mem _ (fun _ _ => ⟨_, rfl⟩)
  obtain ⟨y, hy⟩ := this
  have ha := congrArg Prod.fst hy
  have hb := congrArg Prod.snd hy
  rw [Prod.fst_prod] at ha
  rw [Prod.snd_prod] at hb
  exact hb.symm.trans (h y (ha.trans hx))

private theorem trivial_of_each (a : A)
    (h : ∀ (q : ℕ) [Fact q.Prime], ∃ n, ¬ q ∣ n ∧ a ^ (n : ℕ) = 1) :
    a = 1 := by
  rw [← orderOf_eq_one_iff]
  by_contra he
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd he
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨n, hn, hn'⟩ := h q
  exact hn (hd.trans (orderOf_dvd_of_pow_eq_one hn'))

private theorem sylow_step
    (h : ∀ (q : ℕ) [Fact q.Prime],
      ∃ H : Subgroup G, ¬ q ∣ H.index ∧ (R.res H).Universal) :
    R.Universal := by
  constructor
  · intro a ha
    change a ∈ R.trace.range
    rw [← QuotientGroup.eq_one_iff]
    apply trivial_of_each
    intro q _
    obtain ⟨H, hn, u⟩ := h q
    refine ⟨H.index, hn, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    obtain ⟨x, rfl⟩ := u.lift a (fun g => ha g)
    exact ⟨x, R.trace_res_fixed H x ha⟩
  · intro B _ χ hc x hx
    apply trivial_of_each
    intro q _
    obtain ⟨H, hn, u⟩ := h q
    let j := (H.comap p).subtype
    have idx : j.range.index = H.index := by
      rw [Subgroup.range_subtype, H.index_comap_of_surjective R.surj]
    have : j.range.FiniteIndex := by
      rw [Subgroup.finiteIndex_iff, idx, ← Subgroup.finiteIndex_iff]
      infer_instance
    refine ⟨H.index, hn, ?_⟩
    rw [← idx, ← ver_res j Subtype.val_injective]
    rw [R.trace_ver_res H x] at hx
    apply ver_kernel j Subtype.val_injective _ _ _ x hx
    exact u.kernel (χ.comp j) fun y hy hy' =>
      hc y ((sub_eq_one_iff H y).mp hy) (by rwa [res_psi] at hy')

private theorem prime_power (h : Fundamental ρ R.cls) (ho : R.Onto)
    {q n : ℕ} [hq : Fact q.Prime] (hn : Nat.card G = q ^ n) : R.Universal := by
  induction n generalizing G E with
  | zero =>
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by simpa using hn)).1
    exact R.cyclic_universal (s := 1) (fun _ => ⟨0, Subsingleton.elim ..⟩) ho h.regular
  | succ n ih =>
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) (n := n)
      q (by rw [hn, pow_succ]; exact dvd_mul_right ..)
    have hidx : H.index = q := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card H from Nat.card_pos)
      rw [H.card_mul_index, hn, pow_succ, hH]
    have : H.Normal := by
      apply H.normal_of_index_eq_minFac_card
      rw [hidx, hn]
      have hp := Nat.minFac_prime (one_lt_pow₀ hq.out.one_lt (Nat.succ_ne_zero n)).ne'
      exact ((Nat.prime_dvd_prime_iff_eq hp hq.out).mp
        (hp.dvd_of_dvd_pow (Nat.minFac_dvd _))).symm
    have : IsCyclic (G ⧸ H) := isCyclic_of_prime_card hidx
    obtain ⟨s, hs⟩ := IsCyclic.exists_monoid_generator (α := G ⧸ H)
    apply R.quotient_step (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective _)
      (show Generates s from hs) h
    rw [QuotientGroup.ker_mk']
    exact ih (R.res H) (h.res R H) (ho.res H) hH

/-- The fundamental class transfer theorem. -/
theorem universal (h : Fundamental ρ R.cls) (ho : R.Onto) : R.Universal := by
  apply R.sylow_step
  intro q _
  let P : Sylow q G := default
  obtain ⟨n, hn⟩ := P.isPGroup'.exists_card_eq
  exact ⟨P, P.not_dvd_index, (R.res P).prime_power (h.res R P) (ho.res P) hn⟩

end OAI.NumberTheory.Langlands.Relative
