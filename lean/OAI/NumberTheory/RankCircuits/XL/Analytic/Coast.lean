module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Companion
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Generic

/-!
# Properties of the coupled action on X

Horizontal full and coefficient fields characterized by fixedness; action
on levels and fibers. Cyclotomic models are characterized by fixedness by
the subgroup with trivial adelic part, in which case the stabilizer contains
the preimage of an open subgroup.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

open FieldChart OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {x : X} {N : ℕ} [NeZero N] {a : CX} {K : Subfield ℂ}

section
variable [Weighted]

lemma smul_constX (a : CX) (c : ℂ) : a • constX c = constX (a.base c) := by
  rw [companion_smul, diagAct_const]
  have := toward_ne (breath_dpos a)
  obtain ⟨g,h⟩ := (beam_limit (breath_dpos a) (constX (a.base c))).exists
  rw [← h, ratAct_const]

lemma scalar_X (u : ℚˣ) (x : X) : Duo.rat cyclC (QG.scalar u) • x = x := by
  rw [companion_rat, ratAct_scalar]

lemma based_iff : x ∈ based K ↔
    ∀ σ : Gal(ℂ/ℚ), (∀ c ∈ K, σ c = c) → Duo.diag cyclC σ • x = x := by
  simp only [companion_diag]
  exact ⟨fun hx _ hσ => diagAct_fixed hx hσ, based_of_fixed⟩


omit [Weighted] in
lemma cyclC_res_fixed (ha : a.ga ∈ (Level.full N).ga) :
    UnitHat.res N (cyclC a.base) = 1 := by
  obtain ⟨k,hk,he⟩ := ha
  rw [← a.eqn, ← he, dpos_ig, ← KA.det_res, (Level.mem_full ..).mp hk, map_one]

lemma smul_eq_diag (hx : x ∈ full N) (ha : a.ga ∈ (Level.full N).ga) :
    a • x = Duo.diag cyclC a.base • x := by
  have h : breath a ∈ (Level.full N).ga := by
    refine mul_mem ha (inv_mem ?_)
    rw [Level.ig_mem_ga, Level.mem_full, KA.res_diagA, cyclC_res_fixed ha, map_one]
  rw [companion_diag, companion_smul, beam_fixed (breath_dpos a) (diagAct_full hx _) h]

lemma fiber_fixed (hx : x ∈ fiber N K) (ha : a.ga ∈ (Level.full N).ga)
    (h : ∀ c ∈ K, a.base c = c) : a • x = x :=
  (smul_eq_diag hx.1 ha).trans ((based_iff.mp hx.2) _ h)

lemma full_fixed (hx : x ∈ full N) (ha : a.ga ∈ (Level.full N).ga)
    (h : a.base = 1) : a • x = x := by
  rw [smul_eq_diag hx ha, h, map_one, one_smul]

lemma full_iff : x ∈ full N ↔
    ∀ a : CX, a.ga ∈ (Level.full N).ga → a.base = 1 → a • x = x :=
  ⟨fun hx _ => full_fixed hx, fun h => full_of_fixed fun g hg =>
    (companion_rat g x).symm.trans (h _ hg rfl)⟩

lemma smul_model (N : ℕ) [NeZero N] (ha : a.ga ∈ Set.range ig) :
    ∃ γ : SG, ∀ x ∈ full N, a • x = sgAct γ (diagAct a.base x) := by
  have hb : breath a ∈ ig.range := ig.range.mul_mem ha (ig.range.inv_mem ⟨_, rfl⟩)
  obtain ⟨k,hk⟩ := hb
  have hd : KA.det k = 1 := by rw [← dpos_ig, hk, breath_dpos]
  obtain ⟨γ,hγ⟩ := exists_sgK_res hd N
  exact ⟨γ, fun y hy => by
    rw [companion_smul, ← hk, beam_sg hd (diagAct_full hy _) hγ]⟩

omit [NeZero N] in
lemma smul_full (ha : a.ga ∈ Set.range ig) (hx : x ∈ full N) :
    a • x ∈ full N := by
  by_cases hn : N = 0
  · simp [hn, full_zero]
  have : NeZero N := ⟨hn⟩
  obtain ⟨γ,hγ⟩ := smul_model N ha
  rw [hγ x hx]
  exact sgAct_full (diagAct_full hx _) _

lemma smul_fiber (hr : HasRoots K N)
    (ha : a.ga ∈ Set.range ig) (h : ∀ c ∈ K, a.base c ∈ K) (hx : x ∈ fiber N K) :
    a • x ∈ fiber N K := by
  obtain ⟨γ,hγ⟩ := smul_model N ha
  rw [hγ x hx.1]
  exact sgAct_fiber hr ⟨diagAct_full hx.1 _, diagAct_based hx.2 h⟩ γ

end

open Filter Topology

lemma near_full (N : ℕ) :
    ∀ᶠ a : CX in comap Duo.ga (𝓝 1), a.ga ∈ (Level.full N).ga :=
  mem_comap.mpr ⟨_, (Level.good_full N).isOpen_ga.mem_nhds (one_mem _), le_rfl⟩

lemma near_cycl {c : ℂ} (hc : c ∈ cycConst) :
    ∀ᶠ a : CX in comap Duo.ga (𝓝 1), a.base c = c := by
  induction hc using Subfield.closure_induction with
  | mem c hc =>
    obtain ⟨n,hn,hc⟩ := hc
    have : NeZero n := ⟨hn⟩
    filter_upwards [near_full n] with a ha
    rw [cyclHat_pow_complex a.base hc]
    change c ^ (UnitHat.res n (cyclC a.base) : ZMod n).val = c
    rw [cyclC_res_fixed ha, Units.val_one, ← Nat.cast_one, root_nat hc, pow_one]
  | one => exact Eventually.of_forall fun _ => map_one _
  | add c d _ _ h k | mul c d _ _ h k =>
    filter_upwards [h,k] with a hc hd
    simp [hc, hd]
  | neg c _ h | inv c _ h =>
    filter_upwards [h] with a hc
    simp [hc]

lemma fixed_closure {s : Set ℂ} {σ : Gal(ℂ/ℚ)} (h : ∀ c ∈ s, σ c = c) :
    ∀ c ∈ Subfield.closure s, σ c = c :=
  have e : Subfield.closure s ≤ σ.toRingEquiv.toRingHom.eqLocusField (.id ℂ) :=
    Subfield.closure_le.mpr (fun _ hc => h _ hc)
  fun _ hc => e hc

variable [Weighted]

lemma Xcyc_smooth (hx : x ∈ Xcyc) :
    ∃ n, 0 < n ∧ ∀ a : CX, a.ga ∈ (Level.full n).ga → a • x = x := by
  obtain ⟨n,hn,he⟩ := full_cover x
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s,hs,hc,hx⟩ := based_fin hx
  have hf : ∀ᶠ a : CX in comap Duo.ga (𝓝 1), ∀ c ∈ s, a.base c = c :=
    (eventually_all_finite hs).mpr fun c h => near_cycl (hc h)
  have ht : ∀ᶠ a : CX in comap Duo.ga (𝓝 1), a • x = x := by
    filter_upwards [hf, near_full n] with a h ha
    exact fiber_fixed ⟨he,hx⟩ ha (fixed_closure h)
  obtain ⟨m,hm,h⟩ := (Level.full_basis_ga.comap Duo.ga).eventually_iff.mp ht
  exact ⟨m, Nat.pos_of_ne_zero hm, fun _ ha => h ha⟩

lemma Xcyc_fixed (hx : x ∈ Xcyc) (ha : a.ga = 1) : a • x = x :=
  let ⟨_,_,h⟩ := Xcyc_smooth hx; h a (ha ▸ one_mem _)

lemma Xcyc_iff : x ∈ Xcyc ↔ ∀ a : CX, a.ga = 1 → a • x = x := by
  refine ⟨fun hx _ => Xcyc_fixed hx, fun h => based_iff.mpr fun σ hσ => h _ ?_⟩
  have : cyclC σ = 1 := UnitHat.ext_res fun n _ => by
    rw [map_one, cyclC_res]
    exact cyc_fixed (fun _ => mem_cyc_of_pow_eq_one (NeZero.ne n)) hσ
  simp [this]

/-- Change of absolute value along the coupled action. -/
def ride (v : AbsoluteValue X ℝ) (a : CX) : AbsoluteValue X ℝ :=
  v.comp (companion a).injective

omit [Weighted] in
lemma ride_apply (v) (a) (x) : ride v a x = v (a • x) := rfl

lemma XPlace.ride {v} (hv : XPlace v) (a : CX) : XPlace (ride v a) where
  nonarch x y := by
    rw [ride_apply, smul_add]
    exact hv.nonarch _ _
  trivial c hc := by
    rw [ride_apply, smul_constX, hv.trivial _ ((map_ne_zero _).mpr hc)]
  nontriv := by
    obtain ⟨x,h⟩ := hv.nontriv
    exact ⟨a⁻¹ • x, by rw [ride_apply, smul_inv_smul]; exact h⟩

lemma Horiz.smul {L L' : Subfield X} {n : ℕ}
    (hx : Horiz L n x) (h : ∀ y ∈ L, a • y ∈ L') : Horiz L' n (a • x) where
  mem := h x hx.mem
  ne := (map_ne_zero (companion a)).mpr hx.ne
  unit v hv := by
    obtain ⟨z,hz,e⟩ := hx.unit _ (hv.ride a)
    rw [ride_apply, ← companion_apply, map_div₀, map_pow] at e
    exact ⟨_, h z hz, e⟩

omit [NeZero N] in
lemma Horiz.smul_full {n : ℕ}
    (hx : Horiz (full N) n x) (ha : a.ga ∈ Set.range ig) :
    Horiz (full N) n (a • x) :=
  hx.smul fun _ => Analytic.smul_full ha


lemma smul_full_of_level {M : ℕ} [NeZero M]
    (ha : ∀ g ∈ (Level.full M).ga, a.ga⁻¹*g*a.ga ∈ (Level.full N).ga)
    (hx : x ∈ full N) : a • x ∈ full M := by
  rw [full_iff]
  intro b hb h
  have e := full_fixed hx (a := a⁻¹*b*a) (ha b.ga hb) (by simp [h])
  rwa [mul_smul, mul_smul, inv_smul_eq_iff] at e

lemma smul_level (a : CX) (N : ℕ) [NeZero N] :
    ∃ M, 0 < M ∧ ∀ y ∈ full N, a • y ∈ full M := by
  have h : ∀ᶠ g in 𝓝 (1 : GA), a.ga⁻¹*g*a.ga ∈ (Level.full N).ga :=
    ((tendsto_id.const_mul _).mul_const _).eventually
      ((Level.good_full N).isOpen_ga.mem_nhds (by simp))
  obtain ⟨m,hm,h⟩ := Level.full_basis_ga.eventually_iff.mp h
  have : NeZero m := ⟨hm⟩
  exact ⟨m, NeZero.pos m, fun _ => smul_full_of_level (fun _ hg => h hg)⟩

end OAI.NumberTheory.RankCircuits.XL.Analytic
