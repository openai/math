module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.AlgebraicClosure
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
import OAI.NumberTheory.Transcendence.Schanuel.Places.TensorPowers
import OAI.NumberTheory.Transcendence.Schanuel.Places.Global
import OAI.NumberTheory.Transcendence.Schanuel.Places.Feasibility
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Bounds

/-!
# Existence of a conic profile with a joint mean

An assumed violation of the mean inequality gives a strict upper bound on the price of each of a
family of integral tensors. The family spans a tensor power whose price exceeds this bound.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}
open scoped ComplexConjugate

variable {f : Arch → ℝ} {v : Profile} {t : Tags} {x : X → ℂ}
variable {L L' : Layout Plane X} {r b ε : ℝ}

variable {n : ℕ} {y : (Fin n → X) → ℂ}

def colors (t : Tags) (x : X → ℂ) (n : ℕ) : Set ((Fin n → X) → ℂ) :=
  {z | ∃ τ : Arch, t.Pair 1 τ ∧ z = tpow (τ ∘ x) n}

lemma symmetric_colors : ∀ z ∈ colors t x n, IsSymmetric z := by
  rintro _ ⟨τ,-,rfl⟩
  exact isSymmetric_tpow _ _

lemma among (hy : Packed t x f n b ε y) :
    y ∈ Submodule.span ℂ (colors t x n) := by
  obtain ⟨K,_,_,-,τ,c,hc,r⟩ := hy.rep 1
  change y = _ at r
  rw [r]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases h : c k = 0
  · simp [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨τ k,(hc k h).1,rfl⟩)

variable [Finite X] [Nonempty X]

def Major (v : Profile) (L : Layout Plane X) (x : X → ℂ) (f : Arch → ℝ) :=
  ∀ s : Sample v 1, s.P.log L (s.σ ∘ x) ≤ f s.σ

lemma lower (hv : Global v) (h : Major v L x f) (σ : Arch) :
    (Place.arch σ).lmax x ≤ f σ := by
  obtain ⟨P,hP⟩ := hv.prices σ
  let s : Sample v 1 := ⟨σ,P,hv.extend hP⟩
  simpa [s] using (s.lower L x).trans (h s)

lemma symmetrize (hv : Global v) (h : Major v L x f) (hf : Cyl f) :
    ∃ g, Major v L x g ∧ Cyl g ∧ (∀ σ, g (mirror σ) = g σ) ∧ ∀ σ, g σ ≤ f σ := by
  let g σ := min (f σ) (f (mirror σ))
  have le (σ) : g σ ≤ f σ := min_le_left ..
  have m : Major v L x g := by
    intro s
    refine le_min (h s) ?_
    have k := h ⟨mirror s.σ, s.P.conjugate, s.friendly.conjugate⟩
    simpa only [Thermal.log,Thermal.conjugate_ρ,
      show conj ∘ mirror s.σ ∘ x = s.σ ∘ x by ext; simp [mirror_apply]] using k
  refine ⟨g, m, ⟨(LogBoundedOn.lmax x).sandwich hf.light (lower hv m) le, ?_⟩,
    fun σ => by simp [g,mirror_twice,min_comm], le⟩
  obtain ⟨t,ht,p⟩ := hf.view
  exact ⟨t,ht,fun σ τ q => congrArg₂ min (p σ τ q)
    (p _ _ (fun z hz => congrArg conj (q z hz)))⟩

structure Match (v : Profile) (L : Layout Plane X) (x : X → ℂ) (f : Arch → ℝ)
    (t : Tags) : Prop where
  icy (τ) : t.Pair 1 τ → v.ρ L (τ ∘ x) = v.ρ L x
  cap {σ τ P} : t.Pair σ τ → AdmissiblePrice P v σ → P.log L (τ ∘ x) ≤ f τ

lemma match_exists (hv : Global v) (h : Major v L x f) (hf : Cyl f) :
    ∃ t, Match v L x f t := by
  obtain ⟨s,hs,p⟩ := hf.view
  have := hs.fintype
  obtain ⟨t,tag⟩ := tagged (Sum.elim x (Subtype.val : s → ℂ))
  refine ⟨t, ?_, ?_⟩
  · intro τ pair
    obtain ⟨g,hg,e⟩ := tag _ _ pair
    rw [← show g ∘ x = τ ∘ x from funext fun i => e (.inl i)]
    exact hv.invariant L x hg
  · intro σ τ P pair like
    obtain ⟨g,hg,e⟩ := tag _ _ pair
    rw [← show (g.trans σ) ∘ x = τ ∘ x from funext fun i => e (.inl i),
      ← p (g.trans σ) τ (fun z hz => e (.inr ⟨z,hz⟩))]
    exact h ⟨g.trans σ, P, hv.extend (like.congr (fun z hz => congrArg σ (hg z hz).symm))⟩

lemma cold_cost (hv : Global v) (hm : Match v L x f t) (hx : x ≠ 0)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ y, Packed t x f n b ε y → y ≠ 0 →
      ice v (L.pow n) y ≤ n * (ice v L x + δ) := by
  have hp := ice_pos_exp v L hx
  have lt : v.ρ L x < Real.exp (ice v L x + δ) :=
    (Real.log_lt_iff_lt_exp hp).mp (by unfold ice; exact lt_add_of_pos_right _ hd)
  filter_upwards [span_loss hv.tight.good L hp lt] with n loss y hy hne
  apply (Real.log_le_iff_le_exp (ice_pos_exp _ _ hne)).mpr
  rw [Real.exp_nat_mul]
  refine loss _ symmetric_colors ?_ _ (among hy)
  rintro _ ⟨τ,hτ,rfl⟩
  rw [v.pow, hm.icy τ hτ]

lemma hot_cost (hm : Match v L x f t) {S : Finset Plane} (hs : S.Nonempty)
    (supp : L.supp ⊆ S) (hy : Packed t x f n b ε y) (hne : y ≠ 0)
    {σ P} (like : AdmissiblePrice P v σ) :
    P.log (L.pow n) (σ ∘ y) ≤ n * ((width S + 1) * ε + b) := by
  obtain ⟨K,_,_,hk,τ,c,hc,eq⟩ := hy.rep σ
  rw [eq, mul_add, mul_left_comm (n:ℝ) (width S + 1)]
  have card := (Real.log_le_iff_le_exp (by positivity)).mpr hk
  refine (P.log_sum_le hs ((L.supp_pow n).trans supp)
    (eq ▸ conjugated_ne σ hne) ?_).trans
    (add_le_add (mul_le_mul_of_nonneg_left card
      (add_nonneg (PeriodRelations.TensorCost.width_nonneg _) zero_le_one)) le_rfl)
  intro k hk
  obtain ⟨nz,tz⟩ := smul_ne_zero_iff.mp hk
  rw [P.log_smul _ nz tz, one_mul, P.log_pow]
  have coeff := (Real.log_le_iff_le_exp (norm_pos_iff.mpr nz)).mpr (hc k nz).2
  linarith only [coeff, mul_le_mul_of_nonneg_left (hm.cap (hc k nz).1 like)
    (Nat.cast_nonneg (α := ℝ) n)]

variable [Arith.TransferLaws] {μ : Law}

lemma high (hv : Global v) (hx : x ≠ 0) (h : Major v L x f) (hf : Cyl f)
    (sym : ∀ σ, f (mirror σ) = f σ)
    (budget : μ.arch f + μ.fin (fun w => (Place.fin w).lmax x) < b)
    (he : 0 < ε) {δ : ℝ} (hd : 0 < δ) (L' : Layout Plane X) (t : Tags) :
    ∀ᶠ n in atTop, ∃ y, Packed t x f n b ε y ∧ y ≠ 0 ∧
      n * (ice v L' x - δ) ≤ ice v (L'.pow n) y := by
  let := Fintype.ofFinite X
  have low : Real.exp (ice v L' x - δ) < v.ρ L' x :=
    (Real.lt_log_iff_exp_lt (ice_pos_exp _ _ hx)).mp (sub_lt_self _ hd)
  obtain ⟨c,lo,hi⟩ := exists_between low
  filter_upwards [packed_span t x μ sym hf.light (lower hv h) he budget,
      span_loss hv.tight.good L' (Real.exp_pos _) lo, eventually_gt_atTop 0]
    with n span loss pos
  by_contra! small
  have le := loss _
    (fun y hy => span_le_symmetricSpace symmetric_colors (among hy))
    (fun y hy => by
      by_cases nz : y = 0
      · rw [nz,v.zero]; positivity
      rw [← Real.exp_nat_mul]
      exact (Real.log_le_iff_le_exp (ice_pos_exp _ _ nz)).mp (small y hy nz).le)
    _ span
  rw [v.pow] at le
  exact le.not_gt (pow_lt_pow_left₀ hi ((Real.exp_pos _).trans lo).le pos.ne')

lemma budget_conflict (hv : Global v) (hx : x ≠ 0) (h : Major v L x f) (hf : Cyl f)
    (sym : ∀ σ, f (mirror σ) = f σ)
    (budget : μ.arch f + μ.fin (fun w => (Place.fin w).lmax x) < b)
    (mv : Move 1 L L' r) :
    due v L L' x r ≤ b := by
  classical
  obtain ⟨t,hm⟩ := match_exists hv h hf
  let S := insert 0 L.finite_supp.toFinset
  have hs : S.Nonempty := Finset.insert_nonempty ..
  have supp : L.supp ⊆ S := fun z hz =>
    Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hz)

  -- compare as error δ→0
  have lim : Tendsto (fun δ : ℝ => b + ((width S + 1) * δ + 3 * δ)) (𝓝[>] 0) (𝓝 b) := by
    have cont : Continuous (fun δ : ℝ => b + ((width S + 1) * δ + 3 * δ)) := by fun_prop
    simpa only [ContinuousWithinAt,mul_zero,add_zero] using
      cont.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds lim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hd
  obtain ⟨n, pos, cold, y, hy, nz, tall⟩ :=
    ((eventually_gt_atTop 0).and
      ((cold_cost (b := b) (ε := δ) hv hm hx hd).and
        (high hv hx h hf sym budget hd hd L' t))).exists
  obtain ⟨σ,P,like,pays⟩ := hv.weak (mv.pow n) nz hy.integral
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr pos)
  unfold due at *
  linarith only [tall, pays, cold y hy nz, hot_cost hm hs supp hy nz like]

lemma clear (hv : Global v) (μ : Law) : Clear μ v := by
  intro X _ _ L L' r move x hx f hf major
  obtain ⟨g,h,hg,sym,le⟩ := symmetrize hv major hf
  refine le_of_forall_gt_imp_ge_of_dense fun b bd =>
    budget_conflict hv hx h hg sym
      ((add_le_add (μ.arch_mono hg.light hf.light le) le_rfl).trans_lt bd) move

end Coupling

public theorem HasConicProfile.of_estimates [Arith.TransferLaws]
    (src : TensorHeight.HeightObstruction) (pay : ThermalPrice.BridgeBound) : HasConicProfile := by
  obtain ⟨_,globalPrice⟩ := Coupling.globals src pay
  exact Coupling.heat globalPrice.toTightConic (Coupling.clear globalPrice)

end OAI.NumberTheory.Transcendence.Schanuel.Places
