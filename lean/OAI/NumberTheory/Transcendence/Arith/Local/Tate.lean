module

public import OAI.NumberTheory.Transcendence.Arith.Local.TateSpec
import OAI.NumberTheory.Transcendence.Arith.Local.KW
import OAI.NumberTheory.Transcendence.Arith.Local.Unramified
import OAI.NumberTheory.Transcendence.Arith.Local.CycloTrace
import OAI.NumberTheory.Transcendence.Shared.PadicMod
import OAI.NumberTheory.Transcendence.PadicLogarithms.Gross.PFinitePart

/-!
# Tate's theorem on periods

Including a quantitative version for the log-cyclotomic cocycle at
large p (for Paper 1, Section J). We need only one lower bound; we
give a uniform argument for all p:

* Ax approximation descended to a finite cyclotomic field over unram;
* normalized trace bounded on a certain ball there;
* contradiction on evaluating at a chosen element of inertia.

We deduce the multiplicative versions by taking p-adic logs.

For scope conventions see headers of `Local.Basic` and `Local.Action`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField Algebra PadicComplex Filter

variable {p : ℕ} [hp : Fact p.Prime]

local notation "K" => (unram p : Type)
local notation "R" => expRadius p

section TraceTest

variable {n : ℕ} {ζ : Qpbar p}

private theorem root_norm (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    ‖ζ ^ p ^ n - 1‖ = R := by
  have h : IsPrimitiveRoot (ζ ^ p ^ n) (p ^ (0+1)) := by
    rw [pow_one]
    exact hζ.pow (pow_pos hp.out.pos _) (pow_succ _ _)
  have he := h.ultra_norm_sub_one_pow
  rw [pow_one, Nat.totient_prime hp.out, norm_p, ← expRadius_pow] at he
  exact (pow_left_inj₀ (norm_nonneg _) (expRadius_pos _).le
    (Nat.sub_pos_of_lt hp.out.one_lt).ne').mp he

private theorem trace_lt (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (y : Qpbar p) (hy : y ∈ K⟮ζ⟯) (h : ‖y‖ ≤ R) :
    ‖normalizedTrace K (Qpbar p) y‖ < 1 := by
  let E := K⟮ζ⟯
  have : FiniteDimensional K E :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  let z : E := AdjoinSimple.gen K ζ
  have hz : IsPrimitiveRoot z (p ^ (n + 1)) :=
    IsPrimitiveRoot.of_map_of_injective (f := E.val) hζ E.val.injective
  have top : K⟮z⟯ = ⊤ := by
    apply lift_injective E
    rw [lift_adjoin_simple, IntermediateField.lift_top]
    rfl
  rw [show y = E.val ⟨y, hy⟩ from rfl, normalizedTrace_map]
  apply lt_of_le_of_lt _ (inv_lt_one_of_one_lt₀
    (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt))
  refine hz.ultra_normalizedTrace_le_inv (norm_p p K) (unramNorm_unram p)
    _ (by rw [top]; trivial) ?_
  exact h.trans_eq (root_norm hζ).symm

private theorem cyclo_obstruction (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (g : GQp p) (hg : g ∈ inertia p) (y : Qpbar p) (hy : y ∈ K⟮ζ⟯)
    (h : ‖g y - y - 1‖ ≤ R) : False := by
  let f : Qpbar p →ₐ[K] Qpbar p :=
    { g.toRingHom with commutes' := fun a => (mem_unram p).mp a.prop g hg }
  have le : K⟮ζ⟯ ≤ K⟮ζ⟯.comap f := by
    rw [adjoin_simple_le_iff]
    change g ζ ∈ K⟮ζ⟯
    rw [cyc_spec g hζ.pow_eq_one]
    exact pow_mem (mem_adjoin_simple_self K _) _
  have e : normalizedTrace K (Qpbar p) 1 = 1 := by
    rw [← map_one (algebraMap K (Qpbar p)), normalizedTrace_algebraMap_apply_eq_self]
  have t := trace_lt hζ (f y - y - 1)
    (sub_mem (sub_mem (show f y ∈ K⟮ζ⟯ from le hy) hy) (one_mem _)) h
  rw [map_sub, map_sub, normalizedTrace_map, e,
    sub_self, zero_sub, norm_neg, norm_one] at t
  exact lt_irrefl _ t

end TraceTest

private def loss (p : ℕ) : ℝ := (p : ℝ) ^ (p / (p - 1 : ℝ) ^ 2)
local notation "δ" => (R / loss p)

private theorem loss_pos : 0 < loss p :=
  zero_lt_one.trans_le (one_le_ax_factor p)

private theorem delta_pos : 0 < δ :=
  div_pos (expRadius_pos _) loss_pos

private theorem sum_bound {x y : ℂ_[p]} {r : ℝ}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

/-- If an element moves by approximately one on some element of inertia,
it cannot be nearly fixed on the subgroup fixing a p-power root of unity. -/
private theorem obstruction {n : ℕ} {ζ : Qpbar p} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (g : GQp p) (hg : g ∈ inertia p) (x : ℂ_[p])
    (hsmall : ∀ σ ∈ inertia p, σ ζ = ζ → ‖σ • x - x‖ ≤ δ)
    (hone : ‖g • x - x - 1‖ ≤ δ) : False := by
  let E := K⟮ζ⟯.restrictScalars ℚ_[p]
  have h : ∀ σ ∈ E.fixingSubgroup, ‖σ • x - x‖ ≤ δ := by
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    refine hsmall σ ?_ (hσ ζ (mem_adjoin_simple_self K _))
    rw [← fixingSubgroup_unram, IntermediateField.mem_fixingSubgroup_iff]
    exact fun z hz => hσ z (K⟮ζ⟯.algebraMap_mem ⟨z, hz⟩)
  obtain ⟨y, hy, hyx⟩ := ax_cp E.fixingSubgroup x delta_pos h
  have hm : y ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, mem_fixedField_iff]
    exact hy
  let z := algebraMap (Qpbar p) ℂ_[p] y
  have hz : ‖x - z‖ ≤ R := hyx.trans_eq (div_mul_cancel₀ _ loss_pos.ne')
  refine cyclo_obstruction hζ g hg y hm ?_
  rw [← norm_algebraMap' ℂ_[p], map_sub, map_sub, algebraMap_gqp_apply, map_one]
  change ‖g • z - z - 1‖ ≤ _
  rw [show g • z - z - 1 = g • (z - x) + (x - z) + (g • x - x - 1)
    by rw [smul_sub]; abel]
  exact sum_bound (sum_bound (by rwa [norm_smul_cp, norm_sub_rev]) hz)
    (hone.trans (div_le_self (expRadius_pos _).le (one_le_ax_factor p)))

local notation "r₀" => PadicInt.principalRadius p

private def ell (g : GQp p) : ℂ_[p] :=
  algebraMap ℚ_[p] ℂ_[p] (Padic.log ((cyc p g : ℤ_[p]) : ℚ_[p]))

private theorem smul_ell (g σ : GQp p) : σ • ell g = ell g :=
  smul_algebraMap ..

private theorem norm_ell {g : GQp p} {x : ℤ_[p]} (h : (cyc p g).val = x)
    (hx : ‖x - 1‖ < R) : ‖ell g‖ = ‖x - 1‖ := by
  rw [ell, h, norm_algebraMap']
  exact LogTheory.norm_log (Padic.isLog _) hx

private theorem exists_ell : ∃ g ∈ inertia p, ‖ell g‖ = r₀ := by
  let a : ℚ_[p] := 1 + 2 * p
  have he : ‖a - 1‖ = r₀ := by
    rw [← norm_algebraMap' ℂ_[p]]
    simp [a, PadicInt.principalRadius, map_ofNat]
  have ha := he.trans_lt (PadicInt.principalRadius_lt p)
  have h := LogTheory.close_norm (ha.trans (expRadius_lt_one p))
  let b : ℤ_[p] := ⟨a, h.le⟩
  have hu : IsUnit b := PadicInt.isUnit_iff.mpr h
  obtain ⟨g, hg, hc⟩ := cyc_inertia_surjective p hu.unit
  exact ⟨g, hg, (norm_ell (x := b) (by rw [hc, hu.unit_spec]) ha).trans he⟩

private theorem exists_ell_small {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (ζ : Qpbar p), IsPrimitiveRoot ζ (p ^ (n + 1)) ∧
      ∀ σ : GQp p, σ ζ = ζ → ‖ell σ‖ ≤ ε := by
  have h1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hε (expRadius_pos p)) h1
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Qpbar p, IsPrimitiveRoot ζ (p ^ (n + 1)) :=
    ⟨_, (isPrimitiveRoot_tateRoot _).map_of_injective
      (Classical.arbitrary (qbar →+* Qpbar p)).injective⟩
  refine ⟨n, ζ, hζ, fun σ he => ?_⟩
  have ht : ‖(cyc p σ).val - 1‖ < min ε R := by
    apply lt_of_le_of_lt _ hn
    apply le_trans _ (pow_le_pow_of_le_one (by positivity) h1.le (Nat.le_succ n))
    rw [← PadicInt.toZModPow_eq_iff_norm, map_one]
    have eq := hζ.pow_inj (ZMod.val_lt _) (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero n))
      (((cyc_spec σ hζ.pow_eq_one).symm.trans he).trans (pow_one ζ).symm)
    rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow _ _), eq, Nat.cast_one]
  exact (norm_ell rfl (lt_min_iff.mp ht).2).trans_le (lt_min_iff.mp ht).1.le

/-- The log-cyclotomic cocycle stays a definite distance from coboundaries. -/
private theorem log_obstruction (v : ℂ_[p])
    (h : ∀ σ ∈ inertia p, ‖σ • v - v - ell σ‖ ≤ δ * r₀) :
    False := by
  obtain ⟨g, hg, he⟩ := exists_ell (p := p)
  have hr := PadicInt.principalRadius_pos p
  have ne : ell g ≠ 0 := norm_pos_iff.mp (he.symm ▸ hr)
  obtain ⟨n, ζ, hζ, hs⟩ := exists_ell_small (p := p) (mul_pos (delta_pos (p := p)) hr)
  refine obstruction hζ g hg (v / ell g) ?_ ?_
  · intro σ hσ hfix
    rw [smul_div₀', smul_ell, ← sub_div, norm_div, he, div_le_iff₀ hr]
    simpa only [sub_add_cancel] using sum_bound (h σ hσ) (hs σ hfix)
  · rw [smul_div₀', smul_ell, ← sub_div, div_sub_one ne, norm_div, he, div_le_iff₀ hr]
    exact h g hg

private theorem bound_large (hp' : 11 ≤ p) :
    (p : ℝ)⁻¹ ^ 2 ≤ δ * r₀ := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp11 : 11 ≤ (p : ℝ) := by exact_mod_cast hp'
  have h2 : ‖(2 : ℚ_[p])‖ = 1 := by
    simpa using Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes hp.out Nat.prime_two).mpr (by omega))
  have ht : ‖(2 : ℂ_[p])‖ = 1 := by
    rw [← map_ofNat (algebraMap ℚ_[p] ℂ_[p]) 2, norm_algebraMap', h2]
  rw [PadicInt.principalRadius, norm_mul, ht, one_mul, norm_p, sq]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [expRadius, loss, ← Real.rpow_sub (by positivity), ← Real.rpow_neg_one]
  refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
  have : 0 < (p - 1 : ℝ) := sub_pos.mpr hp1
  field_simp
  nlinarith

private theorem weight_eq (g : GQp p) (v w : ℂ_[p]) (h : g • w = w) (hne : w ≠ 0) :
    g • (-v / w) - (-v / w) - ell g = -(g • v - v + w * ell g) / w := by
  rw [smul_div₀', smul_neg, h]
  field_simp
  ring

public theorem log_cyc_weight_lt (hp' : 11 ≤ p) (v w : ℂ_[p])
    (hw : ∀ g ∈ inertia p, g • w = w)
    (h : ∀ g ∈ inertia p, ‖g • v - v +
      w * algebraMap ℚ_[p] ℂ_[p] (Padic.log ((cyc p g : ℤ_[p]) : ℚ_[p]))‖ ≤ (p : ℝ)⁻¹ ^ 2) :
    ‖w‖ < 1 := by
  by_contra! h'
  have ne := norm_pos_iff.mp (zero_lt_one.trans_le h')
  refine log_obstruction (-v / w) (fun g hg => ?_)
  rw [weight_eq _ _ _ (hw g hg) ne, norm_div, norm_neg]
  exact (div_le_self (norm_nonneg _) h').trans ((h g hg).trans (bound_large hp'))

/-! ### Open subgroups -/

private theorem ell_mul (g h : GQp p) :
    ell (g * h) = ell g + ell h := by
  simp only [ell, ← logIntUnits_apply, map_mul, toAdd_mul, map_add]

private theorem exact_obstruction (U : Subgroup (GQp p))
    (hU : IsOpen (U : Set (GQp p))) (x : ℂ_[p])
    (hx : ∀ g ∈ U, g • x - x = ell g) :
    False := by
  -- Average the affine orbit.
  let F (g : GQp p) := g • x - ell g
  have act (g h : GQp p) : g • F h = F (g * h) + ell g := by
    unfold F
    rw [smul_sub, smul_ell, ell_mul, mul_smul]
    abel
  let f : GQp p ⧸ U → ℂ_[p] := Quotient.lift F (by
    intro a b hab
    have e : F (a⁻¹ * b) = x :=
      sub_eq_of_eq_add' (sub_eq_iff_eq_add.mp (hx _ (QuotientGroup.leftRel_apply.mp hab)))
    have h := act a (a⁻¹ * b)
    rw [e, mul_inv_cancel_left] at h
    exact sub_eq_of_eq_add h)
  have ha (g : GQp p) (c : GQp p ⧸ U) :
      g • f c = f (MulAction.toPerm g c) + ell g :=
    QuotientGroup.induction_on c (fun h => act g h)
  have := U.quotient_finite_of_isOpen hU
  let := Fintype.ofFinite (GQp p ⧸ U)
  refine log_obstruction ((∑ c, f c) / (Fintype.card (GQp p ⧸ U) : ℂ_[p])) (fun g _ => ?_)
  have cast (n : ℕ) : g • (n : ℂ_[p]) = n := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), smul_algebraMap]
  simp_rw [smul_div₀', cast, Finset.smul_sum, ha]
  rw [Finset.sum_add_distrib, Equiv.sum_comp, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← sub_div, add_sub_cancel_left, mul_div_cancel_left₀ _
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    sub_self, _root_.norm_zero]
  exact mul_nonneg delta_pos.le (PadicInt.principalRadius_pos _).le

public theorem log_cyc_weight (U : Subgroup (GQp p)) (hU : IsOpen (U : Set (GQp p)))
    (v w : ℂ_[p]) (hw : ∀ g ∈ U, g • w = w)
    (h : ∀ g ∈ U, g • v - v +
      w * algebraMap ℚ_[p] ℂ_[p] (Padic.log ((cyc p g : ℤ_[p]) : ℚ_[p])) = 0) :
    w = 0 := by
  by_contra ne
  refine exact_obstruction U hU (-v / w) (fun g hg => sub_eq_zero.mp ?_)
  rw [weight_eq _ _ _ (hw g hg) ne, ell, h g hg, neg_zero, zero_div]

/-! ### Multiplicative consequences -/

public theorem smul_log (g : GQp p) (x : ℂ_[p]) :
    g • log x = log (g • x) :=
  (isLog p).map (isLog p) (LogTheory.approximation_cp _)
    (MulSemiringAction.toAlgHom ℚ_[p] ℂ_[p] g).toRingHom (isometry_smul ℂ_[p] g) x

private theorem period_weight
    (U : Subgroup (GQp p)) (hU : IsOpen (U : Set (GQp p)))
    (x : ℂ_[p]) (hx : x ≠ 0)
    (a : ℚ_[p])
    (h : ∀ g ∈ U, ∃ u : ℚ_[p], u ≠ 0 ∧ g • x = u • x ∧
      Padic.log u = a * Padic.log ((cyc p g : ℤ_[p]) : ℚ_[p])) :
    a = 0 := by
  rw [← map_eq_zero (algebraMap ℚ_[p] ℂ_[p])]
  refine log_cyc_weight U hU (-log x) _ (fun g _ => smul_algebraMap ..) fun g hg => ?_
  obtain ⟨u, hu, he, hlog⟩ := h g hg
  rw [smul_neg, smul_log, he, Algebra.smul_def, log_mul ((map_ne_zero _).mpr hu) hx,
    log_algebraMap, hlog, map_mul]
  abel

public theorem norm_character_one {G F : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [NormedField F]
    (χ : G →* Fˣ) (hc : Continuous χ) (g : G) :
    ‖(χ g).val‖ = 1 := by
  obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((Units.continuous_val.comp hc).norm.continuousOn)
  have pos (x : G) := norm_pos_iff.mpr (χ x).ne_zero
  have h (x : G) : ‖(χ x).val‖ ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ (pos m)
    rw [mul_one, ← _root_.norm_mul, ← Units.val_mul, ← map_mul]
    exact hm (Set.mem_univ _)
  have h' := h g⁻¹
  rw [map_inv, Units.val_inv_eq_inv_val, _root_.norm_inv, inv_le_one₀ (pos g)] at h'
  exact le_antisymm (h g) h'

private theorem sq_of_log_zero (ι : qbar →+* ℂ_[2]) (x : ℚ_[2])
    (hx : ‖x‖ = 1) (hl : Padic.log x = 0) :
    x ^ 2 = 1 := by
  let b : ℤ_[2] := ⟨x, hx.le⟩
  let u := (show IsUnit b from PadicInt.isUnit_iff.mpr hx).unit
  have e : PadicInt.inCp u = algebraMap ℚ_[2] ℂ_[2] x := rfl
  have he := PadicInt.finitePart_map ι u
  rw [e, log_algebraMap, hl, map_zero, NormedSpace.exp_zero, div_one] at he
  have h2 : PadicInt.finitePart ι u ^ 2 = 1 := (PadicInt.finitePart_spec ι u).1
  apply (algebraMap ℚ_[2] ℂ_[2]).injective
  rw [map_pow, ← he, ← map_pow, h2, map_one, map_one]

public theorem Tate.assemblyStep : Tate where
  log_not_coboundary := exact_obstruction
  eq_zero_of_weight_ne_zero {p} _ {n} hn U hU x h := by
    by_contra hx
    refine Int.cast_ne_zero.mpr hn (period_weight U hU x hx n (fun g hg => ?_))
    exact ⟨_, zpow_ne_zero _ (PadicInt.coe_ne_zero.mpr (cyc p g).ne_zero),
      h g hg, Padic.log_zpow ..⟩
  chi_sq_eq_one χ hc σ x hx h τ := by
    obtain ⟨a, ha⟩ := KW.proportional ((logUnits 2).comp χ)
      ((continuous_logUnits 2).comp hc)
    simp only [MonoidHom.comp_apply, logUnits_apply] at ha
    have hz : a = 0 := by
      refine period_weight ⊤ (by simp) x hx a (fun g _ => ⟨_, Units.ne_zero _, h g, ?_⟩)
      rw [ha, cycQ_resQ]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact sq_of_log_zero ((algebraMap (Qpbar 2) ℂ_[2]).comp σ) _
      (norm_character_one χ hc τ) (by rw [ha, hz, zero_mul])

end OAI.NumberTheory.Transcendence.Arith.Local
