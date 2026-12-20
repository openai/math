module

public import OAI.NumberTheory.RankCircuits.Place.Uniformizer
public import OAI.NumberTheory.RankCircuits.WBase
import OAI.NumberTheory.RankCircuits.Place.Split
import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spindle

open NumberField

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

open IntermediateField

structure Marker (v : FinEmb K p) where
  t : 𝓞 K
  c : Ainf p
  primitive : ℚ⟮(t : K)⟯ = ⊤
  periodic : W.phi (padF K p) c = c
  radius : ‖W.ghost 0 c - v t‖ = padRadius K p
  mass : ‖∏ σ : Gal(K/ℚ), (W.ghost 0 c - v (σ t))‖ = ‖(p.val : Cp p)‖


private lemma contract (y : Cp p) (hy : ‖y‖ ≤ 1) (r : ℝ)
    (hp : ‖(p.val : Cp p)‖ ≤ r) (hr : r ≤ 1)
    (x : Cp p) (hx : dist x y ≤ r)
    (f : ℕ) (hf : 0 < f) :
    dist (x ^ p.val ^ f) (y ^ p.val ^ f) ≤ r * dist x y := by
  rw [dist_eq_norm] at hx
  rw [dist_eq_norm,dist_eq_norm]
  obtain ⟨z,e⟩ := exists_add_pow_prime_pow_eq p.prop (⟨x-y,hx.trans hr⟩ : cpInt p) ⟨y,hy⟩ f
  have h := congrArg (cpInt p).subtype e
  simp only [map_pow,map_add,map_mul,map_natCast] at h
  change (x-y+y) ^ _ = (x-y)^_ + y^_ + (p.val: Cp p) * (x-y) * y * z at h
  rw [sub_add_cancel] at h
  rw [h, add_right_comm, add_sub_cancel_right]
  apply (IsUltrametricDist.norm_add_le_max ..).trans (max_le _ _)
  · rw [norm_pow]
    apply (pow_le_pow_of_le_one (norm_nonneg _) (hx.trans hr)
      (show 2 ≤ p.val^f from one_lt_pow₀ p.prop.one_lt hf.ne')).trans
    rw [sq]; gcongr
  · rw [norm_mul,norm_mul,norm_mul]
    apply (mul_le_of_le_one_right (by positivity) z.prop).trans
    apply (mul_le_of_le_one_right (by positivity) hy).trans
    gcongr


private lemma fixed (f : ℕ) (hf : 0 < f) (a : Cp p) (ha : ‖a‖ ≤ 1) (r : ℝ)
    (hp : ‖(p.val : Cp p)‖ ≤ r) (hr : r < 1)
    (h : dist (a ^ p.val ^ f) a ≤ r) :
    ∃ z : Cp p, dist z a ≤ r ∧ z ^ p.val ^ f = z := by
  have h0 := (norm_nonneg _).trans hp
  let S := Metric.closedBall a r
  let g : Cp p → Cp p := (· ^ p.val ^ f)
  have hm : Set.MapsTo g S S := by
    intro x hx
    apply (IsUltrametricDist.dist_triangle_max _ (g a) _).trans (max_le _ h)
    exact (contract a ha r hp hr.le x hx f hf).trans ((mul_le_of_le_one_left dist_nonneg hr.le).trans hx)
  have hc : ContractingWith ⟨r,h0⟩ (hm.restrict g S S) := by
    refine ⟨hr,LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    change dist y a ≤ r at hy
    refine contract y ?_ r hp hr.le x ?_ f hf
    · simpa using (IsUltrametricDist.dist_triangle_max y a 0).trans
        (max_le (hy.trans hr.le) (by simpa))
    · exact (IsUltrametricDist.dist_triangle_max _ a _).trans (max_le hx (dist_comm y a ▸ hy))
  obtain ⟨z,hz,he,-⟩ := hc.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hm
    (show a ∈ S from Metric.mem_closedBall_self h0) (edist_ne_top _ _)
  exact ⟨z,hz,he⟩


lemma periodic_lift (f : ℕ) (hf : 0 < f) (z : Cp p) (hz : ‖z‖ ≤ 1)
    (h : z ^ p.val ^ f = z) :
    ∃ c : Ainf p, W.phi f c = c ∧ W.ghost 0 c = z := by
  let a : ℤ → Cp p := fun i => z ^ p.val ^ (i % (f:ℤ)).toNat
  have h0 : a 0 = z := by simp [a]
  have hd (i) : a (i+1) = a i ^ p.val := by
    dsimp [a]
    rw [← pow_mul, ← pow_succ, ← Int.emod_add_emod]
    have hf' : 0 < (f:ℤ) := by omega
    generalize hm : i % (f:ℤ) = m
    have hlo : 0 ≤ m := hm ▸ Int.emod_nonneg _ hf'.ne'
    have hhi : m < f := hm ▸ Int.emod_lt_of_pos _ hf'
    by_cases he : m + 1 = f
    · simp [he, show m.toNat + 1 = f by omega, h]
    rw [Int.emod_eq_of_lt (by omega) (by omega), show (m+1).toNat = m.toNat + 1 by omega]
  obtain ⟨c,-,hc⟩ := W.Teich_exists_of_seq a hd (h0 ▸ hz)
  refine ⟨c,W.ext fun i => ?_,by rwa [W.ghost_eq,hc]⟩
  rw [W.ghost_phi]; simp [W.ghost_eq,hc,a]


variable [IsGalois ℚ K]
open Filter Topology

lemma primitive_approx (a : 𝓞 K) (p : Nat.Primes) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : 𝓞 K, ℚ⟮(t : K)⟯ = ⊤ ∧ ∀ v : FinEmb K p, dist (v t) (v a) < ε := by
  obtain ⟨b,-,hb⟩ := exists_integral_primitive K
  have crit := Field.primitive_element_iff_algHom_eq_of_eval ℚ K
    (E := K) (Normal.splits inferInstance)
  have hd : ∀ᶠ n : ℕ in cofinite, ℚ⟮(a : K) + n * (b : K)⟯ = ⊤ := by
    simp only [fun x : K => crit x 1, eventually_all]
    intro ψ
    by_cases h : (b : K) = ψ b
    · exact .of_forall fun _ _ => (crit _ 1).mp hb ψ h
    filter_upwards [Nat.cast_injective (R := K) |>.tendsto_cofinite.eventually
      (eventually_cofinite_ne ((ψ a - a)/(b - ψ b)))] with n hn e
    exfalso
    apply hn
    rw [eq_div_iff (sub_ne_zero.mpr h), mul_sub, sub_eq_sub_iff_add_eq_add]
    simpa [add_comm] using e


  rw [Nat.cofinite_eq_atTop] at hd
  obtain ⟨n,hn,he⟩ := (((tendsto_pow_atTop_atTop_of_one_lt p.prop.one_lt).eventually hd).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (cp_p_lt p)).eventually (gt_mem_nhds hε))).exists
  refine ⟨a + (p.val:𝓞 K)^n * b, by simpa using hn, fun v => ?_⟩
  simp [dist_eq_norm]
  exact (mul_le_of_le_one_right (by positivity) (finEmb_norm_le_one v b)).trans_lt he

local notation "G" => Gal(K/ℚ)
local notation "r" => padRadius K p
local notation "f" => padF K p

omit [IsGalois ℚ K] in
private lemma separator (v : FinEmb K p) :
    ∃ a : 𝓞 K, ∀ σ : G,
      dist (v (σ a)) (v a) < 1 ↔ σ ∈ padInertia v := by
  let k := 𝓞 K ⧸ padCenter v
  let : Field k := Ideal.Quotient.field _
  let π : 𝓞 K →+* k := Ideal.Quotient.mk _
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := kˣ)
  obtain ⟨a₀,he⟩ := Ideal.Quotient.mk_surjective (g:k)
  obtain ⟨a,ha,hb⟩ := weak_single v a₀ (finEmb_norm_le_one v a₀) (fun _ => 1) fun _ => one_pos
  have hqa : π a = g := by
    rw [← he, Ideal.Quotient.eq, mem_padCenter]
    simpa using ha v rfl


  refine ⟨a,fun σ => ⟨fun d => ?_,fun h => ?_⟩⟩
  · have eq : π (σ • a) = π a := Ideal.Quotient.eq.mpr ((mem_padCenter ..).mpr (by
      rw [dist_eq_norm] at d; change ‖v (σ a - a)‖ < 1; rwa [map_sub]))
    have hw : padAV (padTwist v σ) = padAV v := by
      by_contra h
      apply g.ne_zero
      rw [← hqa, ← eq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_padCenter ..).mpr (hb _ h))
    have key {x} (hx : π x = 0) : π (σ • x) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem,mem_padCenter] at *
      change (padAV (padTwist v σ)) x < 1
      rwa [hw]
    intro x
    apply Ideal.Quotient.eq.mp
    change π _ = π _
    by_cases hz : π x = 0
    · rw [key hz,hz]
    obtain ⟨n,hn⟩ := hg (Units.mk0 (π x) hz)
    have h : π x = π (a^n) := by
      beta_reduce at hn; rw [map_pow,hqa,← Units.val_pow_eq_pow_val,hn]; rfl
    have e := key (x:=x-a^n) (by rw [map_sub,h,sub_self])
    rwa [smul_sub, map_sub, sub_eq_zero, smul_pow',map_pow,eq,← map_pow,← h] at e
  · rw [dist_eq_norm]
    exact (mem_padInertia ..).mp h _ (finEmb_norm_le_one _ _)


private lemma dist_pow (v : FinEmb K p) (a : 𝓞 K) : dist (v a ^ p.val ^ f) (v a) ≤ r := by
  let k := 𝓞 K ⧸ padCenter v
  let : Field k := Ideal.Quotient.field _
  let : Fintype k := Fintype.ofFinite _
  rw [dist_eq_norm,← map_pow,← map_sub]
  apply le_padRadius_int v (a ^ p.val ^ f - a)
  rw [← Ideal.Quotient.eq,map_pow,← padCenter_card v]
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.pow_card (K := k) _

private lemma snap {x y z : Cp p} {δ : ℝ} (h : dist x y < δ) (e : dist y z = δ) : dist x z = δ := by
  subst δ; rw [dist_eq_norm, dist_eq_norm] at *; exact cp_norm_eq_of_sub_lt (by simpa)

theorem marker_exists (v : FinEmb K p) : Nonempty (Marker v) := by
  classical
  have h0 : 0 < r := padRadius_pos
  have hr : r < 1 := padRadius_lt
  have hp : ‖(p.val : Cp p)‖ ≤ r :=
    padRadius_pow (K:=K) (p:=p) ▸ pow_le_of_le_one h0.le hr.le padE_pos.ne'
  obtain ⟨a,ha⟩ := separator v
  obtain ⟨z,hz,hf⟩ := fixed f padF_pos _ (finEmb_norm_le_one _ _) r hp hr (dist_pow v a)
  have hz1 : ‖z‖ ≤ 1 := by
    rw [← dist_zero_right]
    exact (dist_triangle_max z (v a) _).trans (max_le (hz.trans hr.le)
      (by rw [dist_zero_right]; exact finEmb_norm_le_one _ _))


  obtain ⟨c,hc,hcz⟩ := periodic_lift f padF_pos z hz1 hf
  obtain ⟨ϖ,hϖ⟩ := exists_uniform_all K p
  obtain ⟨t,ht,hb⟩ := primitive_approx (a ^ p.val ^ f + ϖ) p r h0
  have ht' (w : FinEmb K p) : dist (w t) (w a ^ p.val ^ f) = r := by
    apply snap (hb w)
    simpa [dist_eq_norm] using hϖ w
  have fact (σ : G) :
      dist z (v (σ t)) = if σ ∈ padInertia v then r else 1 := by
    let w := padTwist v σ
    change dist z (w t) = _
    split
    next h =>
      have d : dist (w a) (v a) ≤ r := by
        have d := (ha σ).mpr h
        unfold w padTwist
        simp only [RingHom.comp_apply, dist_eq_norm, ← map_sub] at *
        exact le_padRadius v d
      have d' := (dist_triangle_max (w a) (v a) z).trans (max_le d (dist_comm z _ ▸ hz))
      have e := contract z hz1 r hp hr.le _ d' f padF_pos
      rw [hf, dist_comm] at e
      apply snap (e.trans_lt ?_) (dist_comm (w t) _ ▸ ht' w)
      exact mul_lt_of_lt_one_right h0 (d'.trans_lt hr)


    next h =>
      apply snap (hz.trans_lt hr)
      rw [dist_comm]
      have d := (dist_triangle_max _ _ _).trans (max_le (ht' w).le (dist_pow w a))
      apply snap (d.trans_lt hr)
      refine le_antisymm ((dist_triangle_max _ 0 _).trans ?_) (not_lt.mp (mt (ha σ).mp h))
      simp only [dist_zero_left, dist_zero_right]
      exact max_le (finEmb_norm_le_one _ _) (finEmb_norm_le_one _ _)
  refine ⟨t,c,ht,hc,?_,?_⟩
  · rw [hcz,← dist_eq_norm]
    simpa using fact 1
  · rw [hcz,norm_prod]
    simp only [← dist_eq_norm,fact]
    rw [Finset.prod_ite,Finset.prod_const, Finset.prod_const_one, mul_one,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_padInertia]
    exact padRadius_pow

end OAI.NumberTheory.RankCircuits.Spindle
