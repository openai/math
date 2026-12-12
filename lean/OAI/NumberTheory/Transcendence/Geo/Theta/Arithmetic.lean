module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.CMAPI
public import OAI.NumberTheory.Transcendence.Geo.Theta.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.AV.AV
import OAI.NumberTheory.Transcendence.Fields.TopAuto
import OAI.NumberTheory.Transcendence.Geo.Theta.Compare
import OAI.NumberTheory.Transcendence.Exponential.CM.Transport
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Analysis.Complex.IsIntegral

noncomputable section

namespace OAI.NumberTheory.Transcendence
open Exponential Exponential.Siegel Filter Matrix Topology CategoryTheory AlgebraicGeometry
open scoped Matrix.Norms.Elementwise

variable {g : ℕ} {τ : Mat g}

namespace Theta

/-- Algebraic variation needed here: realize periods of an algebraic
family through the given Siegel parameter, with a single theta ratio
coming along algebraically. Only an eval relation is needed. -/
public class LiftRatio : Prop where
  lift {g : ℕ} {τ₀ : Mat g} (h : IsSiegel τ₀) (a b : TChar g) (hne : θ₀ b τ₀ ≠ 0) :
    ∃ (S : SchFT qbar) (A : AGp S.X) (p : S.pt qc) (τ : S.pt qc → Mat g) (f : S.X.Raw),
      A.AbVar ∧ τ p = τ₀ ∧
      ∀ᶠ s in 𝓝 p, IsSiegel (τ s) ∧
        s.val.eval f = θ₀ a (τ s) / θ₀ b (τ s) ∧
        ∃ m : A.Mark s.val (Idx g), m.J = C (τ s)

end Theta


namespace Exponential.CMType
open IntermediateField

private lemma descendGal {m n : Type*} [Finite m] [Finite n]
    {V : Submodule ℂ (Matrix m n ℂ)} {A : Matrix m n ℂ}
    (fix : ∀ σ : Gal(ℂ/qbar), A.map σ = A)
    (mem : ∀ σ : Gal(ℂ/ℚ), A.map σ ∈ V) : A ∈ rationalSpan V := by
  let s := Set.range fun i : m × n => A i.1 i.2
  have hs : s.Finite := Set.finite_range _
  let K := adjoin ℚ s
  have := hs.to_subtype
  have : FiniteDimensional ℚ K := finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact (Fields.fixed_iff_mem qbar _).mp fun σ =>
      congrArg (fun M => M i.1 i.2) (fix σ))
  have : NumberField K := .mk (to_finiteDimensional := this)
  let B : Matrix m n K := of fun i j => ⟨A i j, subset_adjoin ℚ s ⟨(i, j), rfl⟩⟩
  refine descend B (fun x => ?_) K.val.toRingHom
  obtain ⟨σ, h⟩ := Fields.exists_extend_adjoin hs x.toRatAlgHom
  rw [show B.map x = A.map σ from Matrix.ext fun i j => (h (B i j)).symm]
  exact mem σ

variable {E n : Type*} [Field E] [Fintype n]
variable {p : CMType E} {J : Matrix n n ℝ} {v : n → E}

private lemma Pure.map_apply (h : p.Pure J v) (σ : ℂ →+* ℂ) (x y : E →+* ℂ)
    (hxy : σ.comp y = x) :
    ((J.map Complex.ofReal).map σ) *ᵥ (x ∘ v) =
      σ (p.weight y) • (x ∘ v) := by
  subst x
  funext i
  rw [show ⇑(σ.comp y) ∘ v = σ ∘ (y ∘ v) from rfl, ← σ.map_mulVec, h y]
  exact map_mul σ _ _

end Exponential.CMType

private lemma autFix (σ : Gal(ℂ/qbar)) {x : ℂ} (hx : x ∈ qbar) : σ x = x :=
  σ.commutes ⟨_, hx⟩

private lemma emb_qbar {E : Type*} [Field E] [NumberField E] (x : E →+* ℂ) (r : E) :
    x r ∈ qbar :=
  ((Algebra.IsAlgebraic.isAlgebraic r).algHom x.toRatAlgHom).isIntegral

private lemma autFix_I (σ : Gal(ℂ/qbar)) : σ Complex.I = Complex.I :=
  autFix σ (Complex.isIntegral_I ℚ)

private lemma re_qbar (x : qbar) : ((x : ℂ).re : ℂ) ∈ qbar := by
  rw [Complex.re_eq_add_conj]
  exact qbar.div_mem (qbar.add_mem x.property
    (((x.property : _root_.IsIntegral ℚ (x : ℂ))).map
      (starRingEnd ℂ).toRatAlgHom)) (by simp)

open Exponential.CMType

private lemma Exponential.Siegel.IsCM.matrix {E : Type} [Field E] [NumberField E] (h : IsCM τ E) :
    (C τ).map Complex.ofReal ∈ rationalSpan (intertwiners (C τ) (C τ)) := by
  refine descendGal (fun σ => ?_) (fun σ => ?_)
  · refine toLin'.injective (LinearMap.ext_on h ?_)
    rintro _ ⟨p, v, x, hv, rfl⟩
    have hm : σ.toAlgHom.toRingHom.comp x = x :=
      RingHom.ext fun a => autFix σ (emb_qbar x a)
    rw [toLin'_apply, toLin'_apply, hv x]
    refine (hv.map_apply _ x x hm).trans ?_
    rw [show σ.toAlgHom.toRingHom (p.weight x) = p.weight x from by
      change σ _ = _
      unfold weight
      split <;> simp [autFix_I]]
  · rw [mem_intertwiners]
    refine toLin'.injective (LinearMap.ext_on h ?_)
    rintro _ ⟨p, v, x, hv, rfl⟩
    have hm := hv.map_apply σ.toAlgHom.toRingHom x (σ.symm.toAlgHom.toRingHom.comp x)
      (RingHom.ext fun _ => σ.apply_symm_apply _)
    change ((C τ).map Complex.ofReal).map σ *ᵥ _ = _ at hm
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec,
      hv x, mulVec_smul, hm, mulVec_smul, hv x, smul_comm]

private abbrev galHom (σ : Gal(ℂ/qbar)) : ℂ →+* ℂ := σ.toAlgHom.toRingHom

namespace AGp.Mark

variable [ExpTheory] [HomTheory]
variable {k : Type} [Field k] [IsAlgClosed k]
variable {A : AGp (Sp k)} {s t : (Sp k).pt ℂ}
variable {n : Type*} [Fintype n]
variable (m : A.Mark s n) (m' : A.Mark t n)

/-- If the complex structure lies in the span of rational Hodge endomorphisms
with algebraic coefficients, the conjugate complex structure has algebraic
entries too. -/
private lemma conjugate_qbar (ha : A.AbVar) (σ : Gal(ℂ/qbar)) (e : s.map (galHom σ) = t)
    (hm : (m.J).map Complex.ofReal ∈ rationalSpan (intertwiners m.J m.J))
    (i j : n) :
    (m'.J i j : ℂ) ∈ qbar := by
  classical
  let ψ := A.lieMap (galHom σ) e
  obtain ⟨v, hv⟩ := ((lieMap_bijective (G := A) σ.toRingEquiv e).2.comp m.real.surjective)
    (m'.real (Pi.single j 1))
  change ψ (m.real v) = _ at hv
  let f (P : Matrix n n ℝ) : ℂ :=
    (m'.real.symm (ψ (m.real (P *ᵥ v))) i : ℝ)
  have fadd (P Q) : f (P + Q) = f P + f Q := by
    simp only [f, add_mulVec, map_add, Pi.add_apply, Complex.ofReal_add]
  have fr (P : Matrix n n ℚ) (hP : P.map Rat.cast ∈ intertwiners m.J m.J)
      (a : ℝ) (ha' : (a : ℂ) ∈ qbar) :
      f (a • P.map Rat.cast) ∈ qbar := by
    obtain ⟨d, hd, u, hu⟩ := m.exists_hom_nsmul m ha ha P
      ((rational_intertwiner _).mp hP)
    obtain ⟨Q, hQ⟩ := m'.exists_rep_d m' u
    let r : ℝ := a / d
    have hr : (r : ℂ) ∈ qbar := by
      unfold r; push_cast
      exact qbar.div_mem ha' (qbar.natCast_mem _)
    have hψ (w) : ψ (r • w) = r • ψ w := by
      rw [← Complex.coe_smul, map_smulₛₗ, show galHom σ ↑r = _ from autFix σ hr,
        Complex.coe_smul]
    have Pe : a • P.map (Rat.cast : ℚ → ℝ) = r • (d • P).map Rat.cast := by
      ext
      simp only [Matrix.smul_apply, map_apply, nsmul_eq_mul (α := ℚ), Rat.cast_mul, Rat.cast_natCast,
        smul_eq_mul, r]
      rw [← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
    rw [Pe]
    have du (x) : ψ (u.d s x) = u.d t (ψ x) := (d_lieMap ..).symm
    unfold f
    rw [smul_mulVec, map_smul, hψ, ← hu.real v, du, hv, hQ.real, map_smul,
      LinearEquiv.symm_apply_apply, mulVec_single_one, Pi.smul_apply, smul_eq_mul,
      col_apply, map_apply, Complex.ofReal_mul, Complex.ofReal_ratCast]
    exact qbar.mul_mem hr (qbar.algebraMap_mem _)
  have fc {P} (hp : P ∈ rationalSpan (intertwiners m.J m.J)) (c : qbar) :
      f ((c • P).map Complex.re) ∈ qbar := by
    induction hp using Submodule.span_induction generalizing c with
    | mem _ h =>
      obtain ⟨h, P, rfl⟩ := h
      have e : (c • P.map Rat.cast).map Complex.re =
          (c : ℂ).re • P.map Rat.cast := by
        ext
        change ((c : ℂ) * (_ : ℚ)).re = _
        simp
      rw [e]
      exact fr P h _ (re_qbar c)
    | zero =>
      simp [f]
      have hψ : m'.real.symm (ψ 0) = 0 :=
        (congrArg m'.real.symm (map_zero ψ)).trans (map_zero m'.real.symm)
      have hi := congrFun hψ i
      exact (congrArg Complex.ofReal hi).symm ▸ zero_mem qbar
    | add x y _ _ ih jh =>
      rw [smul_add, show (c • x + c • y).map Complex.re =
        (c • x).map Complex.re + (c • y).map Complex.re from rfl, fadd]
      exact qbar.add_mem (ih c) (jh c)
    | smul _ _ _ ih => rw [← mul_smul]; exact ih _
  have h := fc hm 1
  rw [one_smul] at h
  change f m.J ∈ _ at h
  unfold f at h
  rwa [m.i, map_smulₛₗ, show galHom σ Complex.I = _ from autFix_I σ, hv, ← m'.i,
    LinearEquiv.symm_apply_apply, mulVec_single_one, col_apply] at h

private def rationalOrbit (J : Matrix n n ℝ) : Set (Matrix n n ℝ) :=
  Set.range fun r : Matrix n n ℚ × Matrix n n ℚ =>
    r.1.map Rat.cast * J * r.2.map Rat.cast

omit [ExpTheory] [HomTheory] in
private lemma countable_rationalOrbit (J : Matrix n n ℝ) : (rationalOrbit J).Countable :=
  have : Countable (Matrix n n ℚ) := inferInstanceAs (Countable (n → n → ℚ))
  Set.countable_range _

private lemma rationalOrbit_of_J_eq {B : AGp (Sp k)}
    (l : B.Mark s n) (l' : B.Mark t n)
    (ha : A.AbVar) (hb : B.AbVar) (h : m.J = l.J) :
    m'.J ∈ rationalOrbit l'.J := by
  classical
  obtain ⟨f, g, d, hd, he, _⟩ := m.exists_isogeny_pair l ha hb h
  obtain ⟨P, hP⟩ := m'.exists_rep_d l' f
  obtain ⟨Q, hQ⟩ := l'.exists_rep_d m' g
  have hr := hQ.comp hP
  rw [← d_comp, he, d_nsmul, d_id] at hr
  have eq := hr.unique_matrix (m'.rep_id.nsmul d)
  let R := (d : ℚ)⁻¹ • Q
  have e : R * P = 1 := by
    rw [show R = _ from rfl, Matrix.smul_mul, eq, ← Nat.cast_smul_eq_nsmul ℚ,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr hd.ne')]
  refine ⟨(R, P), ?_⟩
  dsimp only
  rw [Matrix.mul_assoc, ← hP.comm, ← Matrix.mul_assoc,
    mul_eq_one_cast e, Matrix.one_mul]

end AGp.Mark

namespace Theta

private def galNear : Filter (Gal(ℂ/qbar)) :=
  Filter.comap (fun σ => (σ : ℂ → ℂ)) (𝓝 id)

private lemma galNear_alg {x : ℂ} {s : Set ℂ} (hs : s.Countable)
    (h : ∀ᶠ σ in galNear, σ x ∈ s) : x ∈ qbar :=
  isIntegral_trans x (Fields.isAlgebraic_of_countable_orbit_nhds s hs
    (eventually_comap.mp h)).isIntegral

private lemma galNear_tendsto_apply (x : ℂ) :
    Tendsto (fun σ => (galHom σ) x) galNear (𝓝 x) :=
  tendsto_pi_nhds.mp tendsto_comap _

private lemma galNear_tendsto_map {X : Scheme.{0}} (x : X.pt ℂ) :
    Tendsto (fun σ => x.map (galHom σ)) galNear (𝓝 x) := by
  rw [Scheme.pt.tendsto_iff]
  constructor
  · simp only [Scheme.pt.support_map]
    exact tendsto_const_nhds
  · intro f _
    simp only [Scheme.pt.eval_map]
    exact galNear_tendsto_apply _

private lemma qc_map_gal (σ : Gal(ℂ/qbar)) :
    qc.map (galHom σ) = qc := by
  have : (galHom σ).comp (algebraMap qbar ℂ) = algebraMap qbar ℂ :=
    RingHom.ext fun x => σ.commutes x
  simp [qc]
  exact congrArg Sp.pt this

private abbrev cc : (Sp ℂ).pt ℂ := Sp.pt (.id ℂ)

private abbrev cs (σ : Gal(ℂ/qbar)) : (Sp ℂ).pt ℂ := Sp.pt (galHom σ)

variable [AGp.ExpTheory]

private lemma lift_mark {U : Scheme.{0}} {p t : U.pt ℂ} {q : (Sp ℂ).pt ℂ}
    {A : AGp U} (m : A.Mark t (Idx g)) (e : p.hom.pt q = t) :
    ∃ l : (A.baseChange p.hom).Mark q (Idx g), l.J = m.J :=
  let c := A.cart p.hom
  ⟨_, m.transport_J _ (c.symm_d_mem_latticeQ e)⟩

variable [LiftRatio]

private lemma arithmetic_of_countable
    (hτ : IsSiegel τ) (W : Set (EndMat g)) (hW : W.Countable)
    (hm : ∀ B : AGp (Sp ℂ), B.AbVar →
      ∀ m : B.Mark cc (Idx g), m.J = C τ →
        ∀ (σ : Gal(ℂ/qbar)) (l : B.Mark (cs σ) (Idx g)), l.J ∈ W) :
    IsArithmetic τ := by
  intro a b
  by_cases hz : θ₀ b τ = 0
  · simp [hz]
  obtain ⟨S, A, p, z, f, ha, rfl, h⟩ := LiftRatio.lift hτ a b hz
  obtain ⟨_, ef, m, em⟩ := h.self_of_nhds
  obtain ⟨n, en⟩ := lift_mark (p := p.val) (q := cc) m (by rw [cc, Scheme.pt.pt_hom, Scheme.pt.map_id])
  let ps (σ : Gal(ℂ/qbar)) : S.pt qc :=
    (p.map (galHom σ)).cast (qc_map_gal σ)
  have hp : Tendsto ps galNear (𝓝 p) := tendsto_subtype_rng.mpr (galNear_tendsto_map _)
  rw [← ef]
  refine galNear_alg (hW.image fun J => θ₀ a (ofC J) / θ₀ b (ofC J)) ?_
  filter_upwards [hp.eventually h] with σ hσ
  obtain ⟨hs, ef', m', em'⟩ := hσ
  obtain ⟨l, el⟩ := lift_mark m' (q := cs σ) (p := p.val) (p.val.pt_hom (galHom σ))
  refine ⟨_, hm _ (ha.baseChange _) n (en.trans em) σ l, ?_⟩
  beta_reduce
  rw [el, em', hs.ofC_C, ← ef']
  exact p.val.eval_map (galHom σ) f

open AGp.Mark

variable [AGp.HomTheory]

public lemma arithmetic_of_mark {A : AGp (Sp qbar)}
    (hτ : IsSiegel τ) (ha : A.AbVar) (m : A.Mark qc (Idx g)) (hm : m.J = C τ) :
    IsArithmetic τ := by
  refine arithmetic_of_countable hτ _ (countable_rationalOrbit m.J) ?_
  intro B hb n hn σ n'
  obtain ⟨l, hl⟩ := lift_mark (p := qc) (q := cc) m
    ((qc.pt_hom _).trans qc.map_id)
  obtain ⟨l', hl'⟩ := lift_mark (p := qc) (q := cs σ) m
    ((qc.pt_hom _).trans (qc_map_gal σ))
  rw [← hl']
  exact n.rationalOrbit_of_J_eq n' l l' hb (ha.baseChange _) (by rw [hl, hm, hn])

public theorem Descends.assemblyStep [AGp.RiemannTheory] : Descends where
  exists_mark _ h :=
    let ⟨g, τ, m, hτ, hm⟩ := h.exists_siegel qc
    ⟨g, τ, m, hτ, arithmetic_of_mark hτ h m hm, hm⟩

public theorem assemblyStepCMArithmetic : CMArithmetic where
  arithmetic := by
    intro g E _ _ _ τ hτ cm
    have : Countable qbar := Cardinal.mk_le_aleph0_iff.mp
      ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ qbar).trans (by simp))
    refine arithmetic_of_countable hτ _ (Set.countable_range
      (fun J : Idx g → Idx g → qbar => of fun i j => (J i j : ℂ).re)) ?_
    intro A ha m hm σ l
    have e : cc.map (galHom σ) = cs σ := by simp [cc, cs]
    have hl := m.conjugate_qbar l ha σ e (by rw [hm]; exact cm.matrix)
    exact ⟨fun i j => ⟨_, hl i j⟩, rfl⟩

end Theta
end OAI.NumberTheory.Transcendence
