module

public import OAI.NumberTheory.Transcendence.TateAlgebra.DaggerPoints
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Tate points

Analogue of W noetherianity and finiteness of residue fields for the Tate
algebra T. The shear argument for T is reduced to the one for W by perturbing
and using strict dominance on a slightly larger radius.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TateAlgebra

open Filter Topology

lemma tendsto_correct {X : Type*} [MetricSpace X] [CompleteSpace X]
    (e : X → ℝ) (nn : ∀ x, 0 ≤ e x)
    (step : ∀ x, ∃ y, dist x y ≤ e x ∧ e y ≤ e x / 2) (x : X) :
    ∃ u : ℕ → X, Tendsto (fun n => e (u n)) atTop (𝓝 0) ∧ ∃ y, Tendsto u atTop (𝓝 y) := by
  choose f hf hf' using step
  let u n := f^[n] x
  have recu n : u (n+1) = f (u n) := Function.iterate_succ_apply' ..
  have h n : e (u n) ≤ (1/2)^n * e x := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [recu, pow_succ, mul_right_comm]
      simpa [div_eq_mul_inv] using (hf' (u n)).trans (div_le_div_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 2))

  refine ⟨u, squeeze_zero (fun n => nn _) h ?_, cauchySeq_tendsto_of_complete ?_⟩
  · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (e x))
  · refine cauchySeq_of_le_geometric (1/2) (e x) (by norm_num) (fun n => ?_)
    rw [recu, mul_comm]
    exact (hf _).trans (h n)

lemma onto_of_approx {X Y : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    [NormedAddCommGroup Y]
    (f : X → Y) (hf : Continuous f) (ha : ∀ x y, f (x + y) = f x + f y)
    (h : ∀ y, ∃ x, ‖x‖ ≤ 2 * ‖y‖ ∧ ‖y - f x‖ ≤ ‖y‖ / 2) :
    Function.Surjective f := by
  intro y
  let e x := 2 * ‖y - f x‖
  obtain ⟨u, h0, x, hx⟩ := tendsto_correct e (by unfold e; intro; positivity) (fun x => by
    obtain ⟨z, hz, hz'⟩ := h (y - f x)
    refine ⟨x + z, by simpa using hz, ?_⟩
    unfold e
    rw [ha, ← sub_sub, mul_div_assoc]
    gcongr) 0
  have ce : Continuous e := by unfold e; fun_prop
  exact ⟨x, by simpa [e, sub_eq_zero, eq_comm] using tendsto_nhds_unique (ce.continuousAt.tendsto.comp hx) h0⟩

variable {ι κ : Type*} {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K]

lemma W.dense : DenseRange (incl : W ι K → T ι K 1) := by
  let R := (incl (ι := ι) (K := K)).range
  change Dense (R : Set (T ι K 1))
  intro f
  change f ∈ R.topologicalClosure
  induction f using T.induction with
  | closed => exact R.isClosed_topologicalClosure
  | add _ _ h h' => exact add_mem h h'
  | monomial a d =>
    apply R.le_topologicalClosure
    exact ⟨a • mon X d, by simp [map_mon]⟩

namespace T

variable {r s : Radius}

lemma res_rename (h : s ≤ r) (e : ι → κ) (f : T ι K r) :
    res h (rename e f) = rename e (res h f) :=
  map_unique ((res h).comp (rename e)) ((rename e).comp (res h))
    (cont_comp (continuous_res h) (continuous_rename e))
    (cont_comp (continuous_rename e) (continuous_res h)) (by simp) f

lemma res_shift (h : s ≤ r) (d) (f : T (Option ι) K r) :
    res h (shift d f) = shift d (res h f) := by
  induction f using T.induction with
  | closed =>
    have := continuous_res (ι := Option ι) (K := K) h
    exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ h h' => rw [map_add, map_add, map_add, map_add, h,h']
  | monomial a e =>
    simp [map_mon, shift, lift_mon, term, apply_ite (res h)]

variable (d : ℕ)

def replaceLead (f z : T (Option ι) K r) :=
  z + (f - X none ^ d) * shift d z

lemma res_replaceLead (h : s ≤ r) (f z : T (Option ι) K r) :
    res h (replaceLead d f z) = replaceLead d (res h f) (res h z) := by
  simp [replaceLead, res_shift]

lemma strict {f : T (Option ι) K r} (h : ‖f - X none ^ d‖ < (r : ℝ) ^ d)
    (g : T (Option ι) K r) :
    ∃ z, ‖z‖ ≤ ‖g‖ ∧ replaceLead d f z = g := by
  let e := f - X none ^ d
  let U := fun z => g - e * shift d z
  have := r.property
  have hc : ContractingWith ⟨‖e‖ * ((r : ℝ) ^ d)⁻¹, by positivity⟩ U := by
    refine ⟨show ‖e‖ * _ < (1 : ℝ) by rwa [← div_eq_mul_inv, div_lt_one (pow_pos r.property d)], ?_⟩
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_sub_left, dist_eq_norm, dist_eq_norm, ← mul_sub, ← map_sub]
    change _ ≤ (‖e‖ * _) * _
    rw [mul_assoc]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (norm_shift ..) (norm_nonneg _))
  obtain ⟨z, hz, -⟩ := hc.exists_fixedPoint g (edist_ne_top _ _)
  refine ⟨z, ?_, (sub_eq_iff_eq_add.mp hz).symm⟩
  by_contra! h
  have := hc.2.dist_le_mul z 0 |>.trans_lt (mul_lt_of_lt_one_left
    (by simpa using (norm_nonneg g).trans_lt h) hc.1)
  rw [hz.eq, show U 0 = g by simp [U], dist_eq_norm, dist_zero_right] at this
  exact lt_irrefl _ (calc
    ‖z‖ = ‖z - g + g‖ := by rw [sub_add_cancel]
    _ < ‖z‖ := (norm_add_le_max ..).trans_lt (max_lt this h))

lemma perturb {f : W (Option ι) K} (h : W.Dominant f d)
    (u : T (Option ι) K 1) (hu : ‖W.incl f - u‖ ≤ 1/4) :
    Function.Surjective (replaceLead d u) := by
  refine onto_of_approx _ (by unfold replaceLead; fun_prop)
    (by intros; simp only [replaceLead,map_add,mul_add]; abel) ?_
  intro g
  by_cases hg : g = 0
  · exact ⟨0, by simp [hg,replaceLead]⟩
  have p := norm_pos_iff.mpr hg
  obtain ⟨g₀, h₀⟩ := W.dense.exists_dist_lt g (half_pos p)
  rw [dist_eq_norm] at h₀
  have pg : ‖g₀‖ < 2 * ‖g‖ := by
    rw [← W.norm_incl]
    linarith [norm_le_norm_add_norm_sub' (W.incl g₀) g, norm_sub_rev g (W.incl g₀)]
  obtain ⟨r,⟨hr,F,rfl,hF⟩,_,G,rfl,pG⟩ := (h.and (W.eventually_norm g₀ pg)).exists

  obtain ⟨z,hz,rfl⟩ := strict d hF G
  rw [W.incl_toW, res_replaceLead] at h₀
  rw [W.incl_toW] at hu
  have hz₁ := (norm_res_le hr.le z).trans (hz.trans pG)
  refine ⟨_,hz₁,?_⟩
  rw [← sub_add_sub_cancel _ (replaceLead d (res hr.le F) (res hr.le z))]
  refine (norm_add_le_max ..).trans (max_le h₀.le ?_)
  unfold replaceLead
  rw [add_sub_add_left_eq_sub, ← sub_mul, sub_sub_sub_cancel_right]
  have hs : ‖shift d (res hr.le z)‖ ≤ ‖res hr.le z‖ := by simpa using norm_shift d (res hr.le z)
  refine (norm_mul_le ..).trans ((mul_le_mul hu (hs.trans hz₁) (norm_nonneg _) (by norm_num)).trans ?_)
  linarith

lemma divide_of_surj {f : T (Option ι) K r}
    (h : Function.Surjective (replaceLead d f)) (g) :
    ∃ q, ∃ b : ℕ → T ι K r,
      g = f * q + ∑ i ∈ Finset.range d, X none ^ i * rename some (b i) := by
  obtain ⟨z,rfl⟩ := h g
  refine ⟨shift d z, fun i => nth i z, ?_⟩
  unfold replaceLead
  nth_rw 1 [decompose d z]
  rw [sub_mul]
  abel

end T
open Shear

-- Same proof as W.exists_dominant; we record the specific shear.
lemma W.exists_shear [Finite ι] {f : W (Option ι) K} (hf : f ≠ 0) :
    ∃ (m : Option ι → ℕ) (b : K) (d : ℕ), W.Dominant (b • Shear.equiv m f) d := by
  classical
  obtain ⟨R,hR,g,rfl⟩ := (W.eventually_lift f).exists
  obtain ⟨m,hm,hm',e,p,ev⟩ := select hR (f := g) (by rintro rfl; exact hf (map_zero _))
  refine ⟨m, (T.coeff e g)⁻¹, wt m e, ?_⟩
  filter_upwards [gt_one, ev] with r hr ⟨h,hmax⟩
  have lead := lead_vars (K := K) hm hm' hr
  have hy i := (lead i).bound.trans (h i)
  refine ⟨hr, (T.coeff e g)⁻¹ • T.eval hy g, ?_, ?_⟩
  · rw [map_smul]
    refine congrArg _ (W.bind_toW (pos_bound m) hR hr hy ?_ g).symm
    rintro (_|i) <;> simp [vars, pos]
  have hs := T.hasSum_map (T.eval hy) (T.continuous_eval _) g
  simp only [T.eval_X] at hs
  refine norm_sum_lt ((hs.const_smul _).sub (hasSum_ite_eq' e _)) (pow_pos r.property _) fun a => ?_
  by_cases he : e = a
  · subst a
    rw [ite_eq_left rfl, inv_smul_smul₀ (norm_pos_iff.mp p)]
    exact lead_mon lead e
  rw [ite_eq_right he, sub_zero, norm_smul, norm_inv, inv_mul_lt_iff₀ p, norm_smul]
  exact (mul_le_mul_of_nonneg_left (lead_mon lead a).bound (norm_nonneg _)).trans_lt (hmax a (Ne.symm he))

namespace T

variable (m : Option ι → ℕ)

lemma comp_bind [Finite ι] {x : ι → W κ K} (hx : ∀ i, ‖x i‖ ≤ 1) (f : W ι K) :
    eval (W.incl_bound hx) (W.incl f) = W.incl (W.bind hx f) := by
  rw [W.incl_bind]
  rfl

section

variable [Finite ι]

omit [Finite ι] in
lemma inverse [Finite κ] {x : ι → W κ K} {y : κ → W ι K} (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (e : ∀ i, W.bind hy (x i) = W.X i) :
    (eval (W.incl_bound hy)).comp (eval (W.incl_bound hx)) = .id K (T ι K 1) :=
  AlgHom.ext (map_unique _ _ (cont_comp (continuous_eval _) (continuous_eval _)) continuous_id
    (by intro i; rw [AlgHom.comp_apply, eval_X, comp_bind hy, e, W.incl_X]; rfl))

def shear : T (Option ι) K 1 ≃ₐ[K] T (Option ι) K 1 :=
  .ofAlgHom (eval (W.incl_bound (pos_bound m))) (eval (W.incl_bound (neg_bound m)))
    (inverse (neg_bound m) (pos_bound m) (by rintro (_|i) <;> simp [pos, neg]))
    (inverse (pos_bound m) (neg_bound m) (by rintro (_|i) <;> simp [pos, neg]))

lemma norm_shear (f : T (Option ι) K 1) : ‖shear m f‖ = ‖f‖ := by
  refine le_antisymm (norm_eval_le (W.incl_bound (pos_bound m)) _) ?_
  nth_rw 1 [← (shear m).symm_apply_apply f]
  exact norm_eval_le (W.incl_bound (neg_bound m)) _

end

omit [CompleteSpace K] in
lemma norm_dominant (f : W (Option ι) K) {d} (h : W.Dominant f d) :
    ‖W.incl f‖ ≤ 1 := by
  have l : Tendsto (fun r : Radius => (r : ℝ) ^ d) above (𝓝 1) := by simpa using tendsto_coe.pow d
  refine ge_of_tendsto l ?_
  filter_upwards [h] with r hr
  obtain ⟨hr,F,rfl,hF⟩ := hr
  rw [W.incl_toW]
  exact (norm_res_le _ _).trans (Lead.bound hF)

lemma smaller [Finite ι] {I : Ideal (T (Option ι) K 1)} (hI : I ≠ ⊥) :
    ∃ φ : T ι K 1 →ₐ[K] T (Option ι) K 1 ⧸ I, φ.Finite := by
  obtain ⟨f,hf,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have p := norm_pos_iff.mpr hn
  obtain ⟨g,hg⟩ := W.dense.exists_dist_lt f (by positivity : 0 < ‖f‖/8)
  rw [dist_comm, dist_eq_norm] at hg
  have pg : ‖f‖/2 < ‖W.incl g‖ := by
    linarith [norm_le_norm_add_norm_sub' f (W.incl g), norm_sub_rev f (W.incl g)]
  obtain ⟨m,b,d,h⟩ := W.exists_shear (f := g) (norm_pos_iff.mp (by
    rw [← W.norm_incl]
    exact (half_pos p).trans pg))
  refine W.smaller_aux hf (rename some) (shear m) b d (fun i => X none ^ i)
    (divide_of_surj d (perturb d h _ ?_))
  have bd := norm_dominant _ h
  have e : shear m (W.incl g) = W.incl (Shear.equiv m g) := comp_bind (pos_bound m) _
  rw [map_smul, ← e, norm_smul, norm_shear] at bd
  rw [map_smul, ← e, ← smul_sub, ← map_sub, norm_smul,norm_shear]
  have : ‖W.incl g - f‖ ≤ ‖W.incl g‖ / 4 := by linarith
  linarith [mul_le_mul_of_nonneg_left this (norm_nonneg b)]

-- As for W.
def renameEquiv (e : ι ≃ κ) : T ι K 1 ≃ₐ[K] T κ K 1 :=
  .ofAlgHom (rename e) (rename e.symm)
    (AlgHom.ext (map_unique _ _ (cont_comp (continuous_rename _) (continuous_rename _))
      continuous_id (by simp)))
    (AlgHom.ext (map_unique _ _ (cont_comp (continuous_rename _) (continuous_rename _))
      continuous_id (by simp)))

lemma surj_empty [IsEmpty ι] :
    Function.Surjective (algebraMap K (T ι K 1)) := by
  have h : ∀ i : ι, ‖(0 : K)‖ ≤ 1 := by simp
  intro f
  refine ⟨eval (r := 1) h f, ?_⟩
  exact T.map_unique ((Algebra.ofId K _).comp (eval (r := 1) h)) (.id _ _)
    (cont_comp (continuous_algebraMap ..) (continuous_eval (r := 1) h)) continuous_id isEmptyElim f

def emptyEquiv [IsEmpty ι] : K ≃ₐ[K] T ι K 1 :=
  .ofBijective (Algebra.ofId K _) ⟨(Algebra.ofId K _).injective, surj_empty⟩

instance [Finite ι] : IsNoetherianRing (T ι K 1) := by
  refine W.varInduction ?_ ?_ ?_ ι
  · intro _ _ _ _ e ih
    exact isNoetherianRing_of_ringEquiv _ (renameEquiv e).toRingEquiv
  · exact isNoetherianRing_of_ringEquiv K emptyEquiv.toRingEquiv
  · intro ι _ ih
    refine (isNoetherianRing_iff_ideal_fg _).mpr fun I => ?_
    by_cases h : I = ⊥
    · exact h.symm ▸ Submodule.fg_bot
    obtain ⟨f,hf,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    let J := Ideal.span {f}
    obtain ⟨φ,hφ⟩ := smaller (I := J) (mt Ideal.span_singleton_eq_bot.mp hn)
    have := W.noeth_of_finite (φ := φ.toRingHom) hφ
    refine Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective (isNoetherian_def.mp inferInstance _)
      ?_ (Ideal.Quotient.mk_surjective (I := J))
    rw [Ideal.mk_ker, inf_of_le_right (show J ≤ I from I.span_singleton_le_iff_mem.mpr hf)]
    exact Submodule.fg_span_singleton _

lemma not_max_bot (i : ι) : ¬ (⊥ : Ideal (T ι K 1)).IsMaximal := by
  intro h
  have hz : ∀ (_ : ι), ‖(0 : K)‖ ≤ 1 := by simp
  have e := h.eq_of_le (RingHom.ker_ne_top (eval (r := 1) hz)) bot_le
  have : (X i : T ι K 1) ∈ (⊥ : Ideal (T ι K 1)) := by
    rw [e, RingHom.mem_ker, eval_X]
  exact (norm_pos_iff.mp (by rw [norm_X]; exact zero_lt_one)) (Ideal.mem_bot.mp this)

lemma finite_field [Finite ι] {B : Type*} [CommRing B] [Algebra K B]
    (h : (⊥ : Ideal B).IsMaximal) :
    ∀ φ : T ι K 1 →ₐ[K] B, φ.Finite → Module.Finite K B := by
  refine W.varInduction ?_ ?_ ?_ ι
  · intro _ _ _ _ e ih φ hf
    exact ih _ (hf.comp (.of_surjective (renameEquiv (K := K) e).toAlgHom (renameEquiv (K := K) e).surjective))
  · intro φ hf
    have h' := hf.comp (.of_surjective (Algebra.ofId K _) surj_empty)
    rw [Subsingleton.elim (φ.comp _) (Algebra.ofId K B)] at h'
    exact RingHom.finite_algebraMap.mp h'
  · intro ι _ ih φ hf
    have hm : (RingHom.ker φ).IsMaximal := W.max_ker (φ := φ.toRingHom) hf h
    obtain ⟨θ,hθ⟩ := smaller (I := RingHom.ker φ) (fun e => not_max_bot none (e ▸ hm))
    obtain ⟨ψ,hψ⟩ := W.finite_lift hf
    exact ih _ (hψ.comp hθ)

lemma finite_field' [Finite ι] {B : Type*} [CommRing B] [Algebra K B] (h : IsField B)
    (φ : T ι K 1 →ₐ[K] B) (hf : Function.Surjective φ) :
    Module.Finite K B :=
  finite_field (by let := h.toField; infer_instance) φ (.of_surjective φ hf)

end T

end OAI.NumberTheory.Transcendence.TateAlgebra
