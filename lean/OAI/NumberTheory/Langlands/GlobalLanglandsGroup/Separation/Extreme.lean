module

public import OAI.NumberTheory.Langlands.SmRep.Defs
import Mathlib.Analysis.Convex.KreinMilman

/-! Pure positive invariant forms by Krein–Milman. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Separation

open Set
open scoped ComplexConjugate

variable {G : Type} [Group G] [TopologicalSpace G] (π : SmRep G)

abbrev Kernel := π → π → ℂ

structure Positive (F : Kernel π) : Prop where
  invariant (g x y) : F (π.ρ g x) (π.ρ g y) = F x y
  add (x y z) : F (x+y) z = F x z + F y z
  smul (c : ℂ) (x y) : F (c • x) y = conj c * F x y
  flip (x y) : star (F y x) = F x y
  nonneg (x) : 0 ≤ (F x x).re

variable {π} {F H : Kernel π}

abbrev Positive.core (h : Positive π F) : PreInnerProductSpace.Core ℂ π where
  inner := F
  conj_inner_symm := h.flip
  re_inner_nonneg := h.nonneg
  add_left := h.add
  smul_left x y c := h.smul c x y

lemma Positive.mix (hf : Positive π F) (hh : Positive π H)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Positive π (a • F + b • H) where
  invariant g x y := by simp [hf.invariant,hh.invariant]
  add x y z := by simp [hf.add,hh.add]; ring
  smul c x y := by simp [hf.smul,hh.smul]; ring
  flip x y := by simp only [Pi.add_apply,Pi.smul_apply,star_add,star_smul,hf.flip,hh.flip,star_trivial]
  nonneg x := by
    simpa using add_nonneg (mul_nonneg ha (hf.nonneg x)) (mul_nonneg hb (hh.nonneg x))

private def size (F : Kernel π) (x : π) := Real.sqrt (F x x).re

private lemma Positive.bound (h : Positive π F) (x y) :
    ‖F x y‖ ≤ size F x * size F y :=
  InnerProductSpace.Core.norm_inner_le_norm (c := h.core) x y

variable (x : ℕ → π) (w : ℕ → ℝ)

private def charge (s : Finset ℕ) (F : Kernel π) := ∑ i ∈ s, w i * (F (x i) (x i)).re

private def good := {F | Positive π F ∧ ∀ s, charge x w s F ≤ 1}

open Filter Topology

private lemma closed : IsClosed (good x w) := by
  rw [isClosed_iff_forall_filter]
  intro F l hne hl ht
  have ev : ∀ᶠ H in l, H ∈ good x w := le_principal_iff.mp hl
  have t (u v) : Tendsto (fun H => H u v) l (𝓝 (F u v)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_id'.mpr ht) u) v
  have tr u v := (Complex.continuous_re.tendsto _).comp (t u v)
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact fun g u v => tendsto_nhds_unique_of_eventuallyEq (t ..) (t ..)
      (ev.mono fun _ h => h.1.invariant g u v)
  · exact fun u v z => tendsto_nhds_unique_of_eventuallyEq (t ..) ((t ..).add (t ..))
      (ev.mono fun _ h => h.1.add u v z)
  · exact fun c u v => tendsto_nhds_unique_of_eventuallyEq (t ..) ((t ..).const_mul _)
      (ev.mono fun _ h => h.1.smul c u v)
  · exact fun u v => tendsto_nhds_unique_of_eventuallyEq (t ..).star (t ..)
      (ev.mono fun _ h => h.1.flip u v)
  · exact fun u => ge_of_tendsto (tr u u) (ev.mono fun _ h => h.1.nonneg u)
  · intro s
    have tc : Tendsto (charge x w s) l (𝓝 (charge x w s F)) :=
      tendsto_finsetSum _ (fun i _ => (tr (x i) (x i)).const_mul (w i))
    exact le_of_tendsto tc (ev.mono fun _ h => h.2 s)

private lemma compact (hx : Submodule.span ℂ (range x) = ⊤) (hw : ∀ i, 0 < w i) :
    IsCompact (good x w) := by
  have bounds (u : π) : ∃ b, ∀ F ∈ good x w, size F u ≤ b := by
    have hu : u ∈ Submodule.span ℂ (range x) := by rw [hx]; trivial
    induction hu using Submodule.span_induction with
    | mem u h =>
      obtain ⟨i,rfl⟩ := h
      refine ⟨Real.sqrt (1/w i),fun F h => Real.sqrt_le_sqrt ((le_div_iff₀' (hw i)).mpr ?_)⟩
      simpa [charge] using h.2 {i}
    | zero =>
      refine ⟨0,fun F h => ?_⟩
      have z : F 0 0 = 0 := by simpa using h.1.smul 0 0 0
      simp [size,z]
    | add u v _ _ ihu ihv =>
      obtain ⟨a,ha⟩ := ihu
      obtain ⟨b,hb⟩ := ihv
      refine ⟨a+b,fun F h => le_trans ?_ (add_le_add (ha F h) (hb F h))⟩
      let : Norm π := ⟨size F⟩
      exact (InnerProductSpace.Core.toSeminormedSpaceCore h.1.core).norm_triangle ..
    | smul c u _ ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨‖c‖*a,fun F h => le_trans ?_ (mul_le_mul_of_nonneg_left (ha F h) (norm_nonneg c))⟩
      let : Norm π := ⟨size F⟩
      exact ((InnerProductSpace.Core.toSeminormedSpaceCore h.1.core).norm_smul ..).le
  choose b hb using bounds
  refine (isCompact_pi_infinite fun u => isCompact_pi_infinite fun v =>
    isCompact_closedBall (0 : ℂ) (b u*b v)).of_isClosed_subset (closed x w) ?_
  intro F h u v
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (h.1.bound u v).trans (mul_le_mul (hb u F h) (hb v F h)
    (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans (hb u F h)))

private lemma charge_mix (s : Finset ℕ) (F H : Kernel π) (a b : ℝ) :
    charge x w s (a • F + b • H) = a * charge x w s F + b * charge x w s H := by
  unfold charge
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

private lemma convex : Convex ℝ (good x w) := by
  intro F h H k a b ha hb e
  refine ⟨h.1.mix k.1 ha hb,fun s => ?_⟩
  rw [charge_mix]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h.2 s) ha)
    (mul_le_mul_of_nonneg_left (k.2 s) hb)).trans_eq (by simpa using e)

private lemma find_extreme (hc : IsCompact (good x w)) (h : F ∈ good x w)
    (v : π) (hne : F v v ≠ 0) :
    ∃ H ∈ (good x w).extremePoints ℝ, H v v ≠ 0 := by
  by_contra! hh
  let B := {H : Kernel π | H v v = 0}
  suffices good x w ⊆ B from hne (this h)
  rw [← closure_convexHull_extremePoints hc (convex x w)]
  apply closure_minimal _ (isClosed_eq (by fun_prop) continuous_const)
  apply convexHull_min (fun H he => hh H he)
  intro H h K k a b _ _ _
  change H v v = 0 at h
  change K v v = 0 at k
  change (a • H + b • K) v v = 0
  simp [h,k]

private lemma charge_mono (hw : ∀ i, 0 < w i) (hf : Positive π F) {s t} (h : s ⊆ t) :
    charge x w s F ≤ charge x w t F :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => mul_nonneg (hw _).le (hf.nonneg _)

private lemma pure (hw : ∀ i, 0 < w i) (hf : Positive π F) (hh : Positive π H)
    (he : F + H ∈ (good x w).extremePoints ℝ) :
    ∃ r : ℝ, F = r • (F+H) := by
  have sum (s t) : charge x w s F + charge x w t H ≤ 1 := by
    refine (add_le_add (charge_mono x w hw hf (Finset.subset_union_left (s₁ := s) (s₂ := t)))
      (charge_mono x w hw hh (Finset.subset_union_right (s₁ := s)))).trans ?_
    have e := charge_mix x w (s ∪ t) F H 1 1
    simp only [one_smul,one_mul] at e
    rw [← e]
    exact he.1.2 _
  let r := ⨆ s, charge x w s F
  have up s : charge x w s F ≤ 1 := by simpa [charge] using sum s ∅
  have a s : charge x w s F ≤ r := le_ciSup (f := fun t => charge x w t F) ⟨1, by rintro _ ⟨t,rfl⟩; exact up t⟩ s
  have b t : charge x w t H ≤ 1-r :=
    le_sub_comm.mp (ciSup_le fun s => le_sub_iff_add_le.mpr (sum s t))
  have r0 : 0 ≤ r := by simpa [charge] using a ∅
  have r1 : r ≤ 1 := ciSup_le up
  have goodmix {p q : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q) (eq : p*r+q*(1-r)=1) :
      p • F + q • H ∈ good x w := by
    refine ⟨hf.mix hh p0 q0,fun s => ?_⟩
    rw [charge_mix,← eq]
    exact add_le_add (mul_le_mul_of_nonneg_left (a s) p0)
      (mul_le_mul_of_nonneg_left (b s) q0)
  have hx : (2-r) • F + (1-r) • H ∈ good x w := goodmix (by linarith) (by linarith) (by ring)
  have hy : r • F + (1+r) • H ∈ good x w := goodmix r0 (by linarith) (by ring)
  have e := he.2 hx hy ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by module⟩
  exact ⟨r, sub_eq_zero.mp ((show F - r • (F+H) = ((2-r) • F + (1-r) • H) - (F+H)
    by module).trans (sub_eq_zero.mpr e))⟩

def Pure (K : Kernel π) :=
  ∀ F H, Positive π F → Positive π H → F + H = K → ∃ r : ℝ, F = r • K

theorem exists_pure (hx : Submodule.span ℂ (range x) = ⊤)
    (unitary : π.Unitarizable) {v : π} (hv : v ≠ 0) :
    ∃ K, Positive π K ∧ Pure K ∧ K v v ≠ 0 := by
  obtain ⟨c,hc⟩ := unitary
  let F := c.inner
  have h : Positive π F :=
    ⟨hc,c.add_left,fun _ _ _ => c.smul_left ..,c.conj_inner_symm,c.re_inner_nonneg⟩
  let w (i : ℕ) := (1/2)^i / ((F (x i) (x i)).re + 1) / 2
  have pos i := add_pos_of_nonneg_of_pos (h.nonneg (x i)) zero_lt_one
  have hw (i) : 0 < w i := div_pos (div_pos (by positivity) (pos i)) (by norm_num)
  have hf : F ∈ good x w := by
    refine ⟨h, fun s => ?_⟩
    calc
      charge x w s F ≤ ∑ i ∈ s, w i * ((F (x i) (x i)).re + 1) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith) (hw i).le
      _ = ∑ i ∈ s, (1/2:ℝ)^i / 2 := by
        apply Finset.sum_congr rfl
        intro i _
        have := pos i
        unfold w
        field_simp
      _ ≤ 1 := by
        simp_rw [div_eq_mul_inv ((1/2:ℝ)^_)]
        rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
        have h₀ : (0:ℝ) ≤ 1/2 := by norm_num
        have h₁ : (1:ℝ)/2 < 1 := by norm_num
        apply le_trans ((summable_geometric_of_lt_one h₀ h₁).sum_le_tsum s (by intros; positivity))
        rw [tsum_geometric_of_lt_one h₀ h₁]
        norm_num
  obtain ⟨K,hk,hne⟩ := find_extreme x w (compact x w hx hw) hf v (fun e => hv (c.definite _ e))
  exact ⟨K,hk.1.1,by rintro _ _ hp hp' rfl; exact pure x w hw hp hp' hk,hne⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Separation
