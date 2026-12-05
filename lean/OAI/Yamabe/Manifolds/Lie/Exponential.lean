module
public import OAI.Yamabe.Manifolds.Lie.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

namespace OAI

/-!
# Exponential calculus and the differential of a smooth homomorphism

We prove `SmoothGroupHom.map_exp` without integrating vector fields: linearize,
raise to powers, and pass to the limit. A similar argument gives
the Lie product formula (`Lie.exp_trotter`).
-/

public section
namespace Yamabe.Manifolds
open Filter Function Set
open scoped Topology LieCharts

variable (G : Type*) [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
variable (H : Type*) [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
variable (K : Type*) [Group K] [TopologicalSpace K] [Space K] [LieGroup K]

namespace Lie

@[simp]
lemma exp_neg (x : Lie G) : exp G (-x) = (exp G x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa only [neg_smul, one_smul, neg_add_cancel, zero_smul, exp_zero] using
    (exp_add_smul G (-1) 1 x).symm

lemma exp_natCast_smul (n : ℕ) (x : Lie G) : exp G ((n : ℝ) • x) = exp G x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, exp_add_smul, ih, one_smul, pow_succ]

lemma exp_nsmul (n : ℕ) (x : Lie G) : exp G (n • x) = exp G x ^ n := by
  simpa only [Nat.cast_smul_eq_nsmul] using exp_natCast_smul G n x

lemma exp_smul_inj_ee {x y : Lie G}
    (h : ∀ᶠ t : ℝ in 𝓝 0, exp G (t • x) = exp G (t • y)) : x = y := by
  have aux (z : Lie G) : ∀ᶠ t : ℝ in 𝓝 0, log G (exp G (t • z)) = t • z := by
    have ht : Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using! (tendsto_id (α := ℝ) (x := 𝓝 0)).smul (tendsto_const_nhds (x := z))
    exact ht.eventually (log_exp_ee G)
  obtain ⟨t, ht, he, hx, hy⟩ := ((eventually_mem_nhdsWithin (s := {0}ᶜ)).and
    ((h.and ((aux x).and (aux y))).filter_mono nhdsWithin_le_nhds)).exists
  exact smul_right_injective _ (show t ≠ 0 from ht)
    (hx.symm.trans ((congrArg (log G) he).trans hy))

lemma exp_smul_inj {x y : Lie G}
    (h : ∀ t : ℝ, exp G (t • x) = exp G (t • y)) : x = y :=
  exp_smul_inj_ee G (.of_forall h)

lemma exp_tendsto_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → G} {L : E →L[ℝ] Lie G} (h₀ : f 0 = 1) (hc : ContinuousAt f 0)
    (hd : HasFDerivAt (fun x => log G (f x)) L 0) (x : E) :
    Tendsto (fun n : ℕ => f ((n : ℝ)⁻¹ • x) ^ n) atTop (𝓝 (exp G (L x))) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have hz := (hd.hasLineDerivAt x).tendsto_slope_zero_right.comp ht
  simp only [comp_def, zero_add, h₀, log_one, sub_zero, inv_inv] at hz
  apply (((smooth_exp G).continuous.tendsto (L x)).comp hz).congr'
  have hy := (ht.mono_right nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := x))
  rw [zero_smul] at hy
  have hf := hc.tendsto.comp hy
  rw [h₀] at hf
  filter_upwards [hf.eventually (exp_log_ee G)] with n hn
  rw [comp_apply] at hn ⊢
  rw [exp_natCast_smul, hn]

/-- The local group law has derivative addition. -/
lemma hasFDerivAt_log_mul_exp :
    HasFDerivAt (fun p : Lie G × Lie G => log G (exp G p.1 * exp G p.2))
      ((.fst ℝ _ _ : Lie G × Lie G →L[ℝ] Lie G) + .snd ℝ _ _) 0 := by
  let f (p : Lie G × Lie G) := exp G p.1 * exp G p.2
  let g := fun p => log G (f p)
  let L := fderiv ℝ g 0
  have hd : HasFDerivAt g L 0 := by
    have hf : Smooth ⊤ f :=
      ((smooth_exp G).comp smooth_id.fst).gmul ((smooth_exp G).comp smooth_id.snd)
    have h : SmoothAt ⊤ (log G) (f 0) := by simpa [f] using smoothAt_log G
    exact ((h.comp (hf 0)).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  let L' : Lie G × Lie G →L[ℝ] Lie G := (.fst ℝ _ _ : Lie G × Lie G →L[ℝ] Lie G) + .snd ℝ _ _
  have aux (i : Lie G →L[ℝ] Lie G × Lie G)
      (hi : ∀ x, f (i x) = exp G x) (hi' : ∀ x, L' (i x) = x) :
      L.comp i = L'.comp i := by
    have hg : HasFDerivAt g L (i 0) := (map_zero i).symm ▸ hd
    apply (hg.comp 0 i.hasFDerivAt).unique
    refine (L'.comp i).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [log_exp_ee G] with x hx
    change log G (f (i x)) = L' (i x)
    rwa [hi, hi']
  change HasFDerivAt g L' 0
  suffices L = L' from this ▸ hd
  apply ContinuousLinearMap.prod_ext <;> apply aux <;> simp [f, L']

lemma exp_trotter (x y : Lie G) :
    Tendsto (fun n : ℕ => (exp G ((n : ℝ)⁻¹ • x) * exp G ((n : ℝ)⁻¹ • y)) ^ n)
      atTop (𝓝 (exp G (x + y))) := by
  refine exp_tendsto_pow G (f := fun p => exp G p.1 * exp G p.2)
    (by simp) ?_ (hasFDerivAt_log_mul_exp G) (x, y)
  exact (((smooth_exp G).continuous.comp continuous_fst).mul
    ((smooth_exp G).continuous.comp continuous_snd)).continuousAt

lemma exp_pow_inv_smul (x : Lie G) {n : ℕ} (hn : 0 < n) :
    exp G ((n : ℝ)⁻¹ • x) ^ n = exp G x := by
  rw [← exp_natCast_smul, smul_inv_smul₀ (by positivity : (n : ℝ) ≠ 0)]

lemma exp_add_of_commute (x y : Lie G)
    (h : ∀ t : ℝ, Commute (exp G (t • x)) (exp G (t • y))) :
    exp G (x + y) = exp G x * exp G y := by
  refine tendsto_nhds_unique (exp_trotter G x y) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [(h _).mul_pow, exp_pow_inv_smul G x hn, exp_pow_inv_smul G y hn]

lemma exp_add [IsMulCommutative G] (x y : Lie G) :
    exp G (x + y) = exp G x * exp G y :=
  exp_add_of_commute G x y fun t => mul_comm' (exp G (t • x)) (exp G (t • y))

lemma closure_range_exp [PreconnectedSpace G] :
    Subgroup.closure (range (exp G)) = ⊤ := by
  let S := Subgroup.closure (range (exp G))
  have ho : IsOpen (S : Set G) :=
    S.isOpen_of_mem_nhds ((exp_log_ee G).mono fun _ hh => Subgroup.subset_closure ⟨_, hh⟩)
  exact SetLike.coe_injective (IsClopen.eq_univ ⟨S.isClosed_of_isOpen ho, ho⟩ ⟨1, S.one_mem⟩)

end Lie

namespace SmoothGroupHom
open Lie
variable {G H K}

lemma hasFDerivAt_dLie (f : G →G H) :
    HasFDerivAt (fun x => Lie.log H (f (Lie.exp G x))) f.dLie 0 := by
  have hl : SmoothAt ⊤ (Lie.log H) (f (Lie.exp G 0)) := by simpa using Lie.smoothAt_log H
  have h := (hl.comp (f.smooth _)).comp (Lie.smooth_exp G 0)
  exact (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt

lemma map_exp (f : G →G H) (x : Lie G) :
    f (Lie.exp G x) = Lie.exp H (f.dLie x) := by
  have ht := exp_tendsto_pow H (f := fun y => f (Lie.exp G y))
    (by simp) (f.smooth.continuous.comp (Lie.smooth_exp G).continuous).continuousAt
    f.hasFDerivAt_dLie x
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← map_pow, exp_pow_inv_smul G x hn]

lemma log_map_exp_ee (f : G →G H) :
    ∀ᶠ x in 𝓝 0, Lie.log H (f (Lie.exp G x)) = f.dLie x := by
  simp_rw [map_exp]
  exact (f.dLie.continuous.tendsto' 0 0 (map_zero _)).eventually (Lie.log_exp_ee H)

lemma map_log_ee (f : G →G H) :
    ∀ᶠ g in 𝓝 1, f.dLie (Lie.log G g) = Lie.log H (f g) := by
  have ht := (Lie.smoothAt_log G).continuousAt.tendsto
  rw [Lie.log_one] at ht
  filter_upwards [Lie.exp_log_ee G, ht.eventually f.log_map_exp_ee] with g hg hg'
  rw [← hg', hg]

lemma dLie_unique_ee (f : G →G H) (L : Lie G →L[ℝ] Lie H)
    (h : ∀ᶠ x in 𝓝 0, f (Lie.exp G x) = Lie.exp H (L x)) : f.dLie = L := by
  refine f.hasFDerivAt_dLie.unique (L.hasFDerivAt.congr_of_eventuallyEq ?_)
  filter_upwards [h, (L.continuous.tendsto' 0 0 (map_zero _)).eventually
    (Lie.log_exp_ee H)] with x hx
  rw [hx]; exact fun h' => h'

lemma dLie_unique (f : G →G H) (L : Lie G →L[ℝ] Lie H)
    (h : ∀ x, f (Lie.exp G x) = Lie.exp H (L x)) : f.dLie = L :=
  f.dLie_unique_ee L (.of_forall h)

@[simp]
lemma dLie_comp (f : H →G K) (g : G →G H) :
    (f.comp g).dLie = f.dLie.comp g.dLie := by
  apply dLie_unique; intro x; rw [comp_apply, map_exp, map_exp]; rfl

lemma injective_dLie (f : G →G H) (hf : Injective f) : Injective f.dLie := by
  intro x y h
  refine Lie.exp_smul_inj G fun t => hf ?_
  rw [map_exp, map_exp, map_smul, map_smul, h]

variable (G H)

@[simp]
lemma dLie_id : (SmoothGroupHom.id G).dLie = .id ℝ _ :=
  dLie_unique _ _ fun _ => rfl

@[simp]
lemma dLie_one : (1 : G →G H).dLie = 0 :=
  dLie_unique _ _ fun _ => (Lie.exp_zero H).symm

lemma dLie_injective [PreconnectedSpace G] :
    Injective (dLie : (G →G H) → _) := by
  intro f g h
  have hfg : f.toMonoidHom = g.toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense (Lie.closure_range_exp G)
    rintro _ ⟨x, rfl⟩
    change f _ = g _
    rw [map_exp, map_exp, h]
  exact DFunLike.ext _ _ fun x => DFunLike.congr_fun hfg x

variable {G} {C : Type*} [CommGroup C] [TopologicalSpace C] [Space C] [LieGroup C]

@[simp]
lemma dLie_mul (f g : G →G C) : (f * g).dLie = f.dLie + g.dLie := by
  apply dLie_unique
  intro x
  rw [add_apply, Lie.exp_add, mul_apply, map_exp, map_exp]

@[simp]
lemma dLie_inv (f : G →G C) : f⁻¹.dLie = -f.dLie := by
  apply dLie_unique
  intro x
  rw [neg_apply, Lie.exp_neg, inv_apply, map_exp]

end SmoothGroupHom
end Yamabe.Manifolds

end

end OAI
