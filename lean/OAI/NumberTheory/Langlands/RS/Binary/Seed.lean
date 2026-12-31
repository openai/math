module

public import OAI.NumberTheory.Langlands.Targets
public import OAI.NumberTheory.Langlands.MGL.Maps
public import OAI.NumberTheory.Langlands.RS.EisensteinAPI
import OAI.NumberTheory.Langlands.ParabolicMap
import OAI.NumberTheory.Langlands.ParabolicLemmas
import OAI.NumberTheory.Langlands.Parabolic
import OAI.NumberTheory.Langlands.MGL.Topology

/-!
# Pairing two realizations

A uniformly bounded evaluation pairing on Levi targets (“joined scalar tensor”)
composes with evaluation maps to produce a parabolic realization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.RS.Binary

open MGL Filter

variable {a b : ℕ} {F : Type} [Field F] [NumberField F]
variable {P : Family a F} {Q : Family b F}

structure Pairing (T : Targets P Q) (r : Realization P) (s : Realization Q)
    (u₀ : P.Vec) (w₀ : Q.Vec) where
  total : Total T
  vacuum_left : P.IsVacuum u₀
  vacuum_right : Q.IsVacuum w₀
  J : MGL a (Adele F) × MGL b (Adele F) → T.Vec → ℂ
  uniform : IsFamily J
  eval (g h) {u w} : Admits u₀ u → Admits w₀ w →
    J (g, h) (T.join u w) = r u g * s w h

namespace Pairing

variable {r : Realization P} {s : Realization Q}
  {u₀ : P.Vec} {w₀ : Q.Vec} {T : Targets P Q}
  (B : Pairing T r s u₀ w₀)

lemma translates {g h} {c : ℂ}
    (he : ∀ u w, r u g * s w h = c * (r u 1 * s w 1)) {y}
    (hy : Admits (T.join u₀ w₀) y) :
    B.J (g, h) y = c * B.J (1, 1) y := by
  refine B.total.ext (B.uniform.form _) ((B.uniform.form _).smul c) ?_ hy
  intro u w hu hw
  rw [B.eval _ _ hu hw, B.eval _ _ hu hw, he]

private lemma parts (q : ℝ) (g : MGL a (Adele F)) :
    let c : Place F → ℂ := fun v => Complex.ofReal (detNorm (MGL.eval v g) ^ q)
    (∀ᶠ v in cofinite, c v = 1) ∧ (∏ᶠ v, c v) = ((detNorm g ^ q : ℝ) : ℂ) := by
  classical
  intro c
  set S := (eventually_cofinite.mp (eventually_detNorm_one g)).toFinset
  have hc : ∀ v ∉ S, c v = 1 := by
    intro v hv
    simp [S] at hv
    simp [c, hv]
  refine ⟨S.eventually_cofinite_notMem.mono hc, ?_⟩
  rw [detNorm_eq_finprod g, finprod_eq_prod_of_mulSupport_subset _ (s := S),
    finprod_eq_prod_of_mulSupport_subset _ (s := S)]
  · rw [← Real.finsetProd_rpow, Complex.ofReal_prod]
    exact fun _ _ => (detNorm_pos _).le
  · simp [Function.mulSupport, S]
  · exact fun v hv => by_contra fun hn => hv (hc v hn)

variable {z : ℝ} {A : Family (a+b) F} (E : Evaluation T z A)

lemma equivariant (p : par a b (Adele F)) {x}
    (hx : Admits (T.join u₀ w₀) (E.eval x)) :
    B.J (1, 1) (E.eval (A.act p.val x)) =
      weight z p * B.J (first p, second p) (E.eval x) := by
  let q (v : Place F) := (blocks a b).lowerMap (Adele.eval v).toRingHom p
  choose L hL hj using fun v => (E.good v).equivariant (q v)
  have eq : E.eval (A.act p.val x) = fun v => L v (E.eval x v) :=
    funext fun v => hL v (x v)
  rw [eq]
  refine B.total.ext ((B.uniform.comp L).form _) ((B.uniform.form _).smul _) ?_ hx
  intro u w hu hw
  have hu' := B.vacuum_left.admits_act (first p) |>.mpr hu
  have hw' := B.vacuum_right.admits_act (second p) |>.mpr hw
  let y := T.join (P.act (first p) u) (Q.act (second p) w)
  let c v : ℂ := weight z (q v)
  obtain ⟨hc, hp⟩ : (∀ᶠ v in cofinite, c v = 1) ∧ (∏ᶠ v, c v) = weight z p :=
    parts (-z) (first p)
  rw [show (fun v => L v (T.join u w v)) = fun v => c v • y v from
      funext fun v => hj v (u v) (w v),
    (B.uniform.form _).scales c hc y, hp, B.eval _ _ hu hw, B.eval _ _ hu' hw']
  rw [← r.equivariant, ← s.equivariant, one_mul, one_mul]

structure Model (B : Pairing T r s u₀ w₀) (E : Evaluation T z A) where
  vac : A.Vec
  vacuum : A.IsVacuum vac
  eval : E.eval vac = T.join u₀ w₀
  φ : Realization A
  restricted : φ.Restricted vac
  eq {x} : Admits vac x → ∀ g, φ x g = B.J (1, 1) (E.eval (A.act g x))

theorem exists_model : Nonempty (B.Model E) := by
  obtain ⟨x, hx, he⟩ := E.vacuum B.vacuum_left B.vacuum_right
  obtain ⟨φ, hr, hf⟩ :=
    E.act.realize hx ((B.uniform.comp E.loc).form (1,1))
  exact ⟨⟨x, hx, he, φ, hr, fun h => hf _ h⟩⟩

namespace Model

variable {B E} (m : B.Model E)

theorem admits_eval {x} (hx : Admits m.vac x) (g) :
    Admits (T.join u₀ w₀) (E.eval (A.act g x)) :=
  m.eval ▸ E.admits ((m.vacuum.admits_act _).mpr hx)

theorem covariance {x} (hx : Admits m.vac x) (p : par a b (Adele F)) (g) :
    m.φ x (p.val * g) =
      weight z p * B.J (first p, second p) (E.eval (A.act g x)) := by
  rw [m.eq hx, A.act_mul, B.equivariant E p (m.admits_eval hx g)]

theorem zero {x} (hx : ¬ Admits m.vac x) (g) : m.φ x g = 0 :=
  by_contra fun e => hx (m.restricted _ _ e)

theorem eigen (p : par a b (Adele F)) {c : ℂ}
    (he : ∀ u w, r u (first p) * s w (second p) = c * (r u 1 * s w 1))
    (x g) :
    m.φ x (p.val * g) = (weight z p * c) * m.φ x g := by
  by_cases hx : Admits m.vac x
  · rw [m.covariance hx, B.translates he (m.admits_eval hx g), mul_assoc, m.eq hx]
  · rw [m.zero hx, m.zero hx, mul_zero]

theorem vac_eval (p : par a b (Adele F)) :
    m.φ m.vac p.val = weight z p * (r u₀ (first p) * s w₀ (second p)) := by
  have h := m.covariance (.refl _) p 1
  rwa [mul_one, A.act_one, m.eval, B.eval _ _ (.refl _) (.refl _)] at h

open Topology Function

theorem bound [DecidableEq (Place F)]
    (K : Set (MGL (a+b) (Adele F))) (hK : IsCompact K)
    (x : A.Vec) (v) (y : (A v).V) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y' in 𝓝 y,
      ∀ p : par a b (Adele F), ∀ k ∈ K,
      ‖m.φ (update x v y') (p.val * k)‖ ≤ C * weight z p := by
  have hpos (p : par a b (Adele F)) : 0 ≤ weight z p :=
    Real.rpow_nonneg (detNorm_pos _).le _
  by_cases hx : Admits m.vac x
  · obtain ⟨C, hC⟩ := E.act.bound m.vacuum (B.uniform.comp E.loc) x hx v y K hK
    refine ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left ..), hC.mono ?_⟩
    intro y' hy p k hk
    rw [m.covariance ((admits_update ..).mpr hx),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hy k hk _).trans (le_max_right _ _)) (hpos _)
  · refine ⟨1, one_pos, .of_forall ?_⟩
    intro y' p k _
    rw [m.zero (mt (admits_update ..).mp hx), norm_zero, one_mul]
    exact hpos _

theorem replace (x : A.Vec) (v) (y : (A v).V)
    (c : MGL (a+b) v.Comp → ℂ)
    (he : ∀ g, E.loc v ((A v).act g y) =
      c g • E.loc v ((A v).act g (x v))) :
    ∃ x', ∀ g, m.φ x' g = c (MGL.eval v g) * m.φ x g := by
  classical
  by_cases hx : Admits m.vac x
  · refine ⟨update x v y, fun g => ?_⟩
    let z := E.eval (A.act g x)
    have h : E.eval (A.act g (update x v y)) =
        update z v (c (MGL.eval v g) • z v) := by
      rw [A.act_update]
      funext w
      unfold Evaluation.eval
      by_cases hw : w = v
      · subst w
        rw [update_self, update_self, he]
        rfl
      · rw [update_of_ne hw, update_of_ne hw]
        rfl
    rw [m.eq ((admits_update ..).mpr hx), m.eq hx, h]
    exact (B.uniform.form _).scale z v _
  · exact ⟨x, fun g => by rw [m.zero hx, mul_zero]⟩

end Model
end Pairing
end OAI.NumberTheory.Langlands.RS.Binary
end
end

/-! Eisenstein seed from paired realizations and evaluation data. -/

@[expose] public section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.RS.Binary
open MGL
variable {a b : ℕ} {F : Type} [Field F] [NumberField F]

def HasSeed (a b : ℕ) (ψ : AddCharacter (Adele F)) (z : ℝ) (A : Family (a+b) F) : Prop :=
  ∃ φ : Realization A,
    GoodSection (a := a) (b := b) rfl z φ ∧
    HasCutoffs (a := a) (b := b) rfl φ ∧
    (∃ c : ℂ, c.re = -z * (a / (a+b : ℝ)) ∧ ∀ x, SplitEigen c (φ x)) ∧
    (∃ x, A.IsVacuum x ∧ φ.Restricted x ∧
      leviPeriod (a := a) (b := b) rfl ψ (φ x) ≠ 0)

structure Input (ψ : AddCharacter (Adele F)) {P : Family a F}
    (r : Realization P) (x : P.Vec) : Prop where
  rational (u γ g) : r u (rat γ * g) = r u g
  eigen : ∃ c : ℂ, c.re = 0 ∧ ∀ u, SplitEigen c (r u)
  nonzero : whittakerCoeff ψ (r x) 1 ≠ 0

variable {P : Family a F} {Q : Family b F}
    {r : Realization P} {s : Realization Q} {u₀ : P.Vec} {w₀ : Q.Vec}
    {T : Targets P Q}
    {ψ : AddCharacter (Adele F)} {z : ℝ} {A : Family (a+b) F}

namespace Pairing.Model

open Analysis.Langlands

variable {B : Pairing T r s u₀ w₀} {E : Evaluation T z A} (m : B.Model E)

lemma cutoffs : HasCutoffs (a := a) (b := b) rfl m.φ := by
  intro v U hu hp g hg
  obtain ⟨t, ht, hl, hs, hn, he⟩ := (E.good v).cutoffs U hu hp g hg
  refine ⟨t, ht, hl, hs, hn, fun x => ?_⟩
  obtain ⟨y, hy⟩ := he (x v)
  exact m.replace x v y (fun g => (t g : ℂ)) hy

lemma unipotent (x : unip a (Adele F)) (y : unip b (Adele F)) :
    m.φ m.vac (block₂ a b rfl (x.1, y.1)) = r u₀ x.1 * s w₀ y.1 := by
  let p : par a b (Adele F) := ⟨_, block₂_mem_lower rfl (x.1, y.1)⟩
  have hx : first p = x.1 := Units.ext (slice_block₂_ul ..)
  have hy : second p = y.1 := Units.ext (slice_block₂_lr ..)
  have hd : detNorm (first p) = 1 := by
    rw [hx, detNorm_adele, det_of_mem_unip x.2, map_one]
    rfl
  change m.φ m.vac p.val = _
  rw [m.vac_eval, weight, hd, Real.one_rpow, Complex.ofReal_one, one_mul, hx, hy]

lemma period [SFinite (unipDHaar a F)] [SFinite (unipDHaar b F)] :
    leviPeriod (a := a) (b := b) rfl ψ (m.φ m.vac) =
      whittakerCoeff ψ (r u₀) 1 * whittakerCoeff ψ (s w₀) 1 := by
  rw [leviPeriod, whittakerCoeff, whittakerCoeff, ← integral_prod_mul]
  congr 1
  funext u
  rw [m.unipotent, mul_one, mul_one]
  ring

lemma section_good (hr : Input ψ r u₀) (hs : Input ψ s w₀)
    (hd : ∀ g : MGL a F, detNorm (rat g) = 1) :
    GoodSection (a := a) (b := b) rfl z m.φ where
  bound x v y := m.bound _ (isCompact_adelK ..) x v y
  rat x γ g := by
    let p := (blocks a b).lowerMap (algebraMap F (Adele F)) γ
    have hx : first p = rat (first γ) := rfl
    have hy : second p = rat (second γ) := rfl
    have he (u w) :
        r u (first p) * s w (second p) = 1 * (r u 1 * s w 1) := by
      rw [hx, hy, one_mul]
      exact congrArg₂ (· * ·) (by simpa using hr.rational u (first γ) 1)
        (by simpa using hs.rational w (second γ) 1)
    change m.φ x (p.val * g) = _
    rw [m.eigen p he, weight, hx, hd, Real.one_rpow, Complex.ofReal_one, one_mul, one_mul]


private lemma splitUnit_scale {k n : ℕ} [NeZero k] (t : Multiplicative ℝ) :
    splitUnit n F t = splitUnit k F (.ofAdd (k/n * t.toAdd)) := by
  change Idele.split F (rpowHom _ (logEquiv.symm _)) = Idele.split F (rpowHom _ (logEquiv.symm _))
  congr 1
  apply Units.ext
  apply NNReal.eq
  rw [rpowHom_val, rpowHom_val, NNReal.coe_rpow, NNReal.coe_rpow,
    coe_logEquiv_symm_apply, coe_logEquiv_symm_apply,
    ← Real.exp_mul, ← Real.exp_mul]
  congr 1
  change _ = ((k : ℝ) / n * t.toAdd) * _
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  rw [div_eq_mul_inv]
  field_simp

lemma splitEigen [NeZero a] [NeZero b] (hr : Input ψ r u₀) (hs : Input ψ s w₀) :
    ∃ c : ℂ, c.re = -z * (a / (a+b : ℝ)) ∧ ∀ x, SplitEigen c (m.φ x) := by
  obtain ⟨d, hd', hd⟩ := hr.eigen
  obtain ⟨e, he', he⟩ := hs.eigen
  let r₁ : ℝ := a / ((a+b : ℕ) : ℝ)
  let r₂ : ℝ := b / ((a+b : ℕ) : ℝ)
  refine ⟨(-z + d) * r₁ + e * r₂, ?_, ?_⟩
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, hd', he']
    simp [r₁]
  intro x t g
  let point := splitUnit (a+b) F t
  let p : par a b (Adele F) :=
    ⟨_, (blocks a b).block_mem_lower (fun _ => scalar _ point)⟩
  let t₁ := Multiplicative.ofAdd (r₁ * t.toAdd)
  let t₂ := Multiplicative.ofAdd (r₂ * t.toAdd)
  have hp : (blocks a b).lowerProj p = _ := (blocks a b).lowerProj_block _
  have hx : first p = split a F t₁ :=
    (congrFun hp false).trans (congrArg _ (splitUnit_scale t))
  have hy : second p = split b F t₂ :=
    (congrFun hp true).trans (congrArg _ (splitUnit_scale t))
  have he' (u w) : r u (first p) * s w (second p) =
      (Complex.exp (d * t₁.toAdd) * Complex.exp (e * t₂.toAdd)) * (r u 1 * s w 1) := by
    rw [hx, hy, mul_mul_mul_comm (Complex.exp _)]
    exact congrArg₂ (· * ·) (by simpa using hd u t₁ 1) (by simpa using he w t₂ 1)
  rw [show split (a+b) F t = p.val from (blocks a b).scalar_eq_block point,
    m.eigen p he', weight, hx, detNorm_split, ← Real.exp_mul, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add]
  refine congrArg (fun c => Complex.exp c * _) ?_
  simp [t₁, t₂]
  ring

end Pairing.Model

lemma Pairing.hasSeed [NeZero a] [NeZero b]
    [SFinite (unipDHaar a F)] [SFinite (unipDHaar b F)]
    (B : Pairing T r s u₀ w₀) (hr : Input ψ r u₀) (hs : Input ψ s w₀)
    (E : Evaluation T z A)
    (hd : ∀ g : MGL a F, detNorm (rat g) = 1) :
    HasSeed a b ψ z A := by
  obtain ⟨m⟩ := B.exists_model E
  exact ⟨m.φ, m.section_good hr hs hd, m.cutoffs, m.splitEigen hr hs,
    m.vac, m.vacuum, m.restricted,
    by rw [m.period]; exact mul_ne_zero hr.nonzero hs.nonzero⟩

end OAI.NumberTheory.Langlands.RS.Binary
