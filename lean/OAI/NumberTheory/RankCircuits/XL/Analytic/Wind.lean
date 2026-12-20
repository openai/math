module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Frost
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Coast

/-!
# The Gauss place and coupled action

Gauss-preservation under rational triangular matrices and diagonal Galois
isometries; residue action of upper unipotents at q, inertia and Frobenius.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

open FieldChart Filter Topology
variable {q : Primes} {v : AbsoluteValue ℂ ℝ} {σ : Gal(ℂ/ℚ)}

section

variable [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted] {x : X}

lemma gauss_cycl (hv : IsNonarchimedean v)
    (hσ : ∀ c, v (σ c) = v c) (y : X) :
    gaussV v (Duo.diag cyclC σ • y) = gaussV v y := by
  rw [companion_diag, gauss_diag hv hv σ hσ]

lemma gauss_rat (hv : IsNonarchimedean v)
    {g : QG} (hg : g.m.c = 0) (y : X) :
    gaussV v (Duo.rat cyclC g • y) = gaussV v y := by
  rw [companion_rat]
  exact gauss_line hv (line_of_upper g⁻¹ (by simp [GL2.inv_c, hg])) _

lemma residue_inertia (hv : IsNonarchimedean v)
    (hσ : ∀ c, v (σ c) = v c)
    (h : ∀ c, v c ≤ 1 → v (σ c - c) < 1)
    (hx : gaussV v x ≤ 1) :
    gaussV v (Duo.diag cyclC σ • x - x) < 1 := by
  rw [companion_diag]
  exact residue_diag hv σ hσ h hx

omit [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted] in
lemma froben_split {a : CX}
    (ha : a.ga = hereG q (GL2.diagA (uniformizer q)⁻¹)) :
    a = Duo.rat cyclC (QG.primeA q)⁻¹ * Duo.diag cyclC a.base := by
  have h : cyclC a.base = primeHat q := by
    rw [← a.eqn, ha, map_inv, map_inv, map_inv, dpos_diagA_uniformizer, inv_inv]
  refine Duo.ext ?_ (by simp)
  rw [ha, Duo.mul_ga, Duo.rat_ga, Duo.diag_ga, h, map_inv irat, map_inv, map_inv]
  have e := twistA_prime (primeHat q) q
  rw [twistA_eq, mul_inv_eq_iff_eq_mul] at e
  rw [hereG_diagA_uniformizer, mul_inv_rev, inv_inv, mul_inv_eq_iff_eq_mul, mul_assoc,
    e, inv_mul_cancel_left]

lemma gauss_froben (hv : IsNonarchimedean v) {a : CX}
    (ha : a.ga = hereG q (GL2.diagA (uniformizer q)⁻¹))
    (he : ∀ c, v (a.base c) = v c) (y : X) :
    gaussV v (a • y) = gaussV v y := by
  rw [froben_split ha, mul_smul, gauss_rat hv (by simp [GL2.inv_c]), gauss_cycl hv he]

lemma residue_froben (hv : Reduces v q) {a : CX}
    (ha : a.ga = hereG q (GL2.diagA (uniformizer q)⁻¹))
    (he : ∀ c, v (a.base c) = v c)
    (h : ∀ c, v c ≤ 1 → v (a.base c - c^q.val) < 1)
    (hx : gaussV v x ≤ 1) :
    gaussV v (a • x - x^q.val) < 1 := by
  rw [froben_split ha, mul_smul, companion_rat, companion_diag]
  exact residue_frob hv a.base he h (by rw [inv_inv]; exact line_prime q) hx

end

namespace FieldChart

def ratBreeze : Set GA := Set.range fun t => irat (QG.upper t)

lemma integral_breeze (t : ZHat) : ig (KA.upper t) ∈ closure ratBreeze := by
  let k := KA.upper t
  apply mem_closure_iff_nhds.mpr
  intro s hs
  have ht : Tendsto (fun g => ig k * g) (𝓝 1) (𝓝 (ig k)) := by
    simpa using (continuous_id.tendsto (1 : GA)).const_mul (ig k)
  obtain ⟨N,hN,h⟩ := Level.full_basis_ga.mem_iff.mp (ht hs)
  have : NeZero N := ⟨hN⟩
  let n : ℤ := (ZHat.res N t).val
  let y := irat (QG.upper n)
  have hy : (ig k)⁻¹ * y ∈ (Level.full N).ga := by
    rw [show y = ig (sgK (SG.upper n)) by rw [← irat_sgQ, SG.sgQ_upper],
      ← map_inv, ← map_mul, Level.ig_mem_ga, Level.mem_full]
    simp [k,n]
  exact ⟨y,mul_inv_cancel_left (ig k) y ▸ h hy,n,rfl⟩

def localAir (q : Primes) (t : ℚ_[q]) := hereG q (GL2.upper t)

lemma breeze_step (t : ℚ_[q]) (h : localAir q (q.val*t) ∈ closure ratBreeze) :
    localAir q t ∈ closure ratBreeze := by
  let g := irat (QG.primeA q)
  have e : g * localAir q t = localAir q (q.val*t) * g := by
    apply semiconj_hereG
    simp only [g, evG_irat, qrat_primeA, fieldUnit_primeRat]
    exact GL2.diagA_mul_upper _ _
  have m : Set.MapsTo (fun a => g⁻¹*(a*g)) ratBreeze ratBreeze := by
    rintro _ ⟨s,rfl⟩
    refine ⟨s/q.val, ?_⟩
    change irat _ = g⁻¹ * (irat _ * g)
    rw [eq_inv_mul_iff_mul_eq]
    unfold g
    rw [← map_mul, ← map_mul]
    congr 1
    apply QG.ext
    simp [GL2.diagA_mul_upper, mul_div_cancel₀, q.property.ne_zero]
  rw [← inv_mul_cancel_left g (localAir q t), e]
  exact m.closure (by fun_prop) h

lemma q_contract (t : ℚ_[q]) :
    Tendsto (fun n : ℕ => (q.val : ℚ_[q]) ^ n * t) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (Padic.norm_p_lt_one (p := q.val))).mul_const t

lemma breeze_int_local (y : ℤ_[q]) : localAir q y ∈ closure ratBreeze := by
  let t : ZHat := Pi.single q y
  have h : KA.single q (GL2.upper y) = KA.upper t := by
    funext l
    by_cases e : l = q
    · subst l; simp [t]
    · simp [t,e]
  rw [localAir, ← kin_upper, hereG_kin, ← ig_single, h]
  exact integral_breeze t

lemma breeze_local (t : ℚ_[q]) : localAir q t ∈ closure ratBreeze := by
  obtain ⟨n,hn⟩ := ((q_contract t).norm.eventually (ge_mem_nhds (show ‖(0 : ℚ_[q])‖ < 1 by simp))).exists
  have h : localAir q ((q.val : ℚ_[q]) ^ n * t) ∈ closure ratBreeze :=
    breeze_int_local ⟨_,hn⟩
  clear hn
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (breeze_step _ (by rwa [← mul_assoc, ← pow_succ']))

lemma air_tendsto (t : ℚ_[q]) :
    Tendsto (fun n => localAir q t ^ (q.val ^ n)) atTop (𝓝 1) := by
  have e (r : ℕ) : localAir q t ^ r = localAir q (r*t) := by
    induction r with
    | zero => simp [localAir]
    | succ r ih =>
      rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, localAir, localAir,
        localAir, GL2.upper_add, map_mul]
  simp_rw [e]
  simpa [localAir, Function.comp_def] using
    (((continuous_hereG q).comp GL2.continuous_upper).tendsto 0).comp (q_contract t)


lemma line_u (r : ℚ) : Line (QG.upper r)⁻¹ 1 (-r) := by
  have e : QG.upper (-r) = (QG.upper r)⁻¹ := QG.ext (GL2.upper_neg r)
  rw [← e]
  simpa using line_of_upper (QG.upper (-r)) (by simp)

end FieldChart

variable [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted]
variable {a : CX} {t : ℚ_[q]} {x : X}

lemma gauss_breeze (hv : IsNonarchimedean v)
    (ha : a.ga ∈ closure ratBreeze) (hb : a.base = 1) (x : X) :
    gaussV v (a • x) = gaussV v x := by
  have hk : dpos a.ga = 1 := by rw [a.eqn, hb, map_one]
  obtain ⟨_,h,r,rfl⟩ := mem_closure_iff_nhds.mp ha _ (beam_loc hk x)
  rw [companion_beam hb, ← h (dpos_irat _), beam_rat, gauss_line hv (line_u r)]

lemma gauss_upper (hv : IsNonarchimedean v)
    (ha : a.ga = hereG q (GL2.upper t)) (hb : a.base = 1) (x : X) :
    gaussV v (a • x) = gaussV v x :=
  gauss_breeze hv (ha ▸ breeze_local t) hb x

lemma residue_upper (hv : Reduces v q)
    (ha : a.ga = hereG q (GL2.upper t)) (hb : a.base = 1)
    (hx : gaussV v x ≤ 1) :
    gaussV v (a • x - x) < 1 := by
  conv_lhs => rhs; rhs; rw [← pow_one x]
  refine residue_on_light hv.nonarch (companion a) (gauss_upper hv.nonarch ha hb) 1 ?_ hx
  intro y hl hy
  obtain ⟨N,hN,hm⟩ := full_cover y
  have : NeZero N := ⟨hN.ne'⟩
  have hk : dpos a.ga = 1 := by rw [a.eqn, hb, map_one]
  have hbreeze : a.ga ∈ closure ratBreeze := ha ▸ breeze_local t
  have tend : Tendsto (fun n => a.ga ^ (q.val ^ n)) atTop (𝓝 1) := ha ▸ air_tendsto t
  obtain ⟨n,hn⟩ := (tend.eventually
    ((Level.good_full N).isOpen_ga.mem_nhds (one_mem _))).exists
  have p : ∀ᶠ g in 𝓝 a.ga, g ^ (q.val ^ n) ∈ (Level.full N).ga :=
    ((continuous_pow _).tendsto _).eventually ((Level.good_full N).isOpen_ga.mem_nhds hn)
  obtain ⟨_,⟨e,h⟩,r,rfl⟩ := mem_closure_iff_nhds.mp hbreeze _ ((beam_loc hk y).and p)
  rw [pow_one, companion_apply, companion_beam hb, ← e (dpos_irat _), beam_rat]
  rw [← map_pow] at h
  exact residue_upper_light hv (line_u r) hl (ratAct_fixed hm h) hy

end OAI.NumberTheory.RankCircuits.XL.Analytic
