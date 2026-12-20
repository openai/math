module
public import OAI.NumberTheory.ShaFiniteness.Jets.TransferTrack
public import OAI.NumberTheory.ShaFiniteness.Jets.PairTrack
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Polynomial Jet Classical

variable {B : Type*} [Field B] {k : ℕ}

def translateEnd (x : B) (k : ℕ) : Module.End B (Jet k B) :=
  (Jet.trunc k).toLinearMap.comp ((taylor x).comp Jet.rem)

def translate (x : B) (k : ℕ) : Matrix (Fin k) (Fin k) B :=
  scan (translateEnd x k)

lemma rem_trunc (k : ℕ) (f : B[X]) : Jet.rem (Jet.trunc k f) = f %ₘ X^k := by
  rw [show Jet.trunc k f = AdjoinRoot.mk _ f from AdjoinRoot.aeval_eq ..]
  exact AdjoinRoot.modByMonicHom_mk _ _

lemma rem_small {f : B[X]} (h : f.degree < k) :
    Jet.rem (Jet.trunc k f) = f := by
  rwa [rem_trunc, modByMonic_eq_self_iff (monic_X_pow k), degree_X_pow]

lemma translate_ind (x : B) (i : Fin k) :
    translateEnd x k (ind ^ i.val) = Jet.trunc k ((X+C x)^i.val) := by
  change Jet.trunc k (taylor x (Jet.rem _)) = _
  rw [← trunc_X, ← map_pow, rem_small (by simp)]
  simp

lemma translate_apply (x : B) (i j : Fin k) :
    translate x k i j = x^(j.rev.val-i.rev.val) * j.rev.val.choose i.rev.val := by
  rw [translate, scan_apply, translate_ind, cf_trunc, coeff_X_add_C_pow]

lemma translate_inverse (x : B) (k) : translate x k * translate (-x) k = 1 := by
  rw [translate, translate, ← map_mul, ← map_one scan]
  ext i j
  rw [scan_apply, scan_apply, Module.End.mul_apply, Module.End.one_apply,
    translate_ind]
  congr 1
  change Jet.trunc k (taylor x (Jet.rem _)) = _
  rw [rem_small]
  · simp
  · rw [degree_pow, degree_X_add_C]
    simpa using j.rev.isLt

lemma translate_unit (x : B) (k) : IsUnit (translate x k) :=
  IsUnit.of_mul_eq_one _ (translate_inverse x k)

lemma toe_scan (q : Jet k B) : toe q = scan ((Algebra.lmul B _) q) := Matrix.ext fun _ _ => by
  rw [toe_apply,scan_apply]; rfl

lemma scan_bracket (V : Module.End B (Jet k B)) (p q : Jet k B) (i j : Fin k) :
    (scan V * toe p - toe q * scan V) i j =
      cf i.rev (V (p * ind^j.rev.val)) - cf i.rev (q * V (ind^j.rev.val)) := by
  rw [toe_scan,toe_scan,← map_mul,← map_mul,Matrix.sub_apply,scan_apply,scan_apply]
  rfl

lemma translate_error (x : B) (i j : Fin k) (f : B[X]) :
    let g := f * X^j.rev.val
    (translate x k * toe (Jet.trunc k f) -
      toe (Jet.trunc k (taylor x f)) * translate x k) i j =
        (taylor x (g %ₘ X^k - g)).coeff i.rev := by
  dsimp only
  rw [translate,scan_bracket,translate_ind]
  change cf _ (Jet.trunc k (taylor x (Jet.rem (Jet.trunc k f * _)))) -
    cf _ (Jet.trunc k _ * _) = _
  rw [← trunc_X, ← map_pow, ← map_mul, rem_trunc, cf_trunc,
    ← map_mul, cf_trunc, map_sub, coeff_sub, taylor_mul, taylor_pow, taylor_X]

variable {p : Nat.Primes} {e : ℂ ≃+* Cp p}

lemma norm_tail {f : ℂ[X]} (hf : f ∈ polys (ball e)) (i : Fin k) :
    (World.fin e).v ((taylor (p.val : ℂ) (f %ₘ X^k - f)).coeff i.rev) ≤
      ((p.val : ℝ)⁻¹) ^ i.val := by
  let g := f %ₘ X^k - f
  have hg : g ∈ polys (ball e) :=
    sub_mem (polys.mod hf (pow_mem polys.x _) (monic_X_pow _)) hf
  have hv : X^k ∣ g := by
    unfold g
    rw [modByMonic_eq_sub_mul_div, sub_sub_cancel_left, dvd_neg]
    exact dvd_mul_right _ _
  rw [taylor_coeff, eval_eq_sum]
  have hp : (1:ℝ) ≤ p.val := by exact_mod_cast p.prop.one_lt.le
  apply le_trans ((World.fin e).v_sum _ _
    (by positivity : 0 ≤ ((p.val : ℝ)⁻¹) ^ i.val) _)
  · simp
  intro n hn
  replace hn := Polynomial.mem_support_iff.mp hn
  rw [hasseDeriv_coeff] at hn ⊢
  have hnk : k ≤ n + i.rev.val := by
    by_contra! h
    exact hn (by rw [X_pow_dvd_iff.mp hv _ h,mul_zero])
  have hc := mul_mem (natCast_mem _ ((n + i.rev.val).choose i.rev.val))
    (polys.cf hg (n + i.rev.val))
  rw [map_mul, map_pow]
  refine le_trans (mul_le_of_le_one_left (pow_nonneg ((World.fin e).v.nonneg _) _) hc) ?_
  change ‖e (p.val : ℂ)‖ ^ n ≤ _
  rw [map_natCast,cp_norm_p]
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp) (by simp at hnk; omega)

variable {K : Amb}

lemma pair_record {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Bool → Matrix (ι × Fin k) (ι × Fin k) K}
    {R : Bool → Matrix ι ι (Jet k ℂ)}
    (copy : ∀ b, Copy (M b) (flat (R b)))
    (recR : ∀ x y, Record K e (pairNode p) (fun b => R b x y))
    (x y : ι × Fin k) :
    let V := separate (fun _ : ι => translate (p.val : K) k)
    (World.fin e).v ((V * M false - M true * V) x y : ℂ) ≤
      ((p.val : ℝ)⁻¹)^x.2.val := by
  have hc (i j : Fin k) : (translate (p.val : K) k i j : ℂ) =
      translate (p.val : ℂ) k i j := by simp [translate_apply]
  obtain ⟨f,hf,h⟩ := recR x.1 y.1
  dsimp only at h ⊢
  have he : R false x.1 y.1 = Jet.trunc k f := by rw [h]; simp [pairNode,pair]
  have ht : R true x.1 y.1 = Jet.trunc k (taylor (p.val : ℂ) f) := h true
  have cs (a b : K) : ((a-b : K) : ℂ) = (a : ℂ) - b := rfl
  simp only [Matrix.sub_apply,separate_mul,mul_separate,cs,
    IntermediateField.coe_sum,IntermediateField.coe_mul,copy _ _ _,flat_apply,hc,he,ht]
  rw [← Matrix.mul_apply, ← Matrix.mul_apply, ← Matrix.sub_apply, translate_error]
  exact norm_tail (mul_mem (polys.mem.mpr (fun n => (polys.cf hf n).2)) (pow_mem polys.x _)) _

variable {E : Geo} {u : Param} [NumberField K] [IsGalois ℚ K] {A : Arena E u K}
    {d : ℕ} [NeZero d]

theorem Fixture.p_path (F : Fixture A d)
    {v : FinEmb K A.p} {e : ℂ ≃+* Cp A.p} (he : ∀ x : K, e x = v x)
    {P Q} (hp : F.Site P) (hq : F.Site Q) (h : E.delta (.fin e) (P-Q) < 1) :
    ∃ a b, F.LocalPath v P a ∧ F.LocalPath v Q b ∧
      ∀ j, Dyad j → ∀ k (x y : Leaf d j k),
        let V := separate (fun _ : Coord d j => translate (A.p.val : K) k)
        ‖v ((V * F.forward P a j k - F.forward Q b j k * V) x y)‖ ≤
          ((A.p.val : ℝ)⁻¹)^x.2.val := by
  obtain ⟨a,t⟩ := pair_track A hp.point hq.point h
  have hs (i) : F.Site (pair P Q i) := by cases i; exact hp; exact hq
  have hv := Site.localPath A.need hp t (sameBall_of_ext he)
  refine ⟨_, _, hv false hp, hv true hq, fun j hj k x y => ?_⟩
  dsimp only; rw [← he]
  exact pair_record (fun i => (hs i).forward_copy (a i) hj k)
    (Site.record A.need hp hj t k) x y

lemma translate_integral {x : B} (hx : IsIntegral ℤ x) (i j : Fin k) :
    IsIntegral ℤ (translate x k i j) := by
  rw [translate_apply]
  exact (hx.pow _).mul (isIntegral_natCast _)

lemma translate_arch (v : Arch B) (p : Nat.Primes) (i j : Fin k) :
    ‖v (translate (p.val : B) k i j)‖ ≤ (p.val * 2 : ℝ)^k := by
  rw [translate_apply,map_mul,map_pow,map_natCast,map_natCast,norm_mul,norm_pow,mul_pow]
  simp only [Complex.norm_natCast]
  refine mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast p.prop.one_lt.le)
    ((Nat.sub_le ..).trans j.rev.isLt.le)) ?_ (by positivity) (by positivity)
  exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) j.rev.isLt.le)

lemma translate_small (v : FinEmb B p) (i j : Fin k) :
    ‖v (translate (p.val : B) k i j)‖ ≤ ((p.val : ℝ)⁻¹)^(i.val-j.val) := by
  rw [translate_apply,map_mul,map_pow,map_natCast,map_natCast,norm_mul,norm_pow,cp_norm_p,
    show j.rev.val - i.rev.val = i.val - j.val by simp; omega]
  exact mul_le_of_le_one_right (by positivity) (show _ ∈ cpInt p from natCast_mem ..)

end OAI.NumberTheory.ShaFiniteness.Jets
