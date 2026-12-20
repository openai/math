module

public import OAI.NumberTheory.ShaAV.MX.Bridge.OnPlate
public import OAI.NumberTheory.ShaAV.Smooth.SystemArith
public import OAI.NumberTheory.ShaAV.Disc.Basic
public import OAI.NumberTheory.ShaAV.MX.Path.Kit
import OAI.NumberTheory.ShaAV.Smooth.SystemInf
import OAI.NumberTheory.ShaAV.Metric.Aff

/-!
# Interpolate paths from center records

At close good centers around zero, suppose we have integral records
at the centers (order zero). Interpolate the parameters by a polynomial;
along each node this gives a probe series of desired parameter values.
Substitute in the regular chart arc at each center. By implicit
lifting through a common good system, the resulting family has records
to all orders.

The choice uses admissible arcs as needed globally (coefficients in
the number field, controlled growth), but local recording is for
the given place.
-/

noncomputable section
namespace SAV.MX.Bridge

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets OAI.NumberTheory.ShaFiniteness.Jets.Record OAI.NumberTheory.RankCircuits EC Filter

variable {X : AV} {q : Nat.Primes} {K : Amb} {p : X.Params} {I : Type*}

public structure Nice (p : X.Params) (e : ℂ ≃+* Cp q) : Prop where
  slack : X.slack (.fin e) = 1
  disc : p.Disc (.fin e) 1
  coeff (i d) : ((p.system p.reg_zero).q i).coeff d ∈ ball e
  mat (i a) : (p.system p.reg_zero).A i a ∈ ball e

public lemma cofinite_nice [DiscKit] [X.Algebraic] (hp : p.Defined alg) :
    ∀ᶠ q : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp q, Nice p e := by
  obtain ⟨F, _, hF⟩ := AV.Algebraic.exists_defined (X := X)
  have hX := hF.mono (le_alg F)
  let S := p.system p.reg_zero
  have hs : S.Defined alg := p.system_defined p.reg_zero hX hp hX.rat_zero
  have hc : ∀ᶠ q in cofinite, ∀ i, ∀ d ∈ (S.q i).support, ∀ e : ℂ ≃+* Cp q,
      (S.q i).coeff d ∈ ball e :=
    eventually_all.mpr fun _ => (eventually_all_finset _).mpr fun _ _ =>
      cofinite_v_le_one (hs.coeff ..)
  have hm : ∀ᶠ q in cofinite, ∀ i a, ∀ e : ℂ ≃+* Cp q, S.A i a ∈ ball e :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      cofinite_v_le_one (hs.mat ..)
  filter_upwards [X.slack.cofinite, p.discSlack.cofinite, hc, hm] with q hs hd hc hm e
  refine ⟨hs e, ?_, fun i d => ?_, fun i a => hm i a e⟩
  · simpa [hd e] using DiscKit.global_disc hp (.fin e)
  · rcases eq_or_ne ((S.q i).coeff d) 0 with he | he
    · exact he.symm ▸ zero_mem _
    · exact hc i d (MvPolynomial.mem_support_iff.mpr he) e

variable {e : ℂ ≃+* Cp q} {Y : I → Polynomial ℂ}

section jac

open MvPolynomial hiding X

private lemma det_mem {α : Type*} [Fintype α] [DecidableEq α]
    {P : Subring (I → ℂ)} (m : I → Matrix α α ℂ)
    (hm : ∀ j k, (fun i => m i j k) ∈ P) : (fun i => (m i).det) ∈ P := by
  let M : Matrix α α P := Matrix.of fun j k => ⟨_, hm j k⟩
  suffices (fun i => (m i).det) = M.det.val by rw [this]; exact M.det.property
  funext i
  exact (((Pi.evalRingHom _ i).comp P.subtype).map_det M).symm

private lemma jac_unit (S : p.System 0) {z : I → ℂ}
    (hc : ∀ j d, (S.q j).coeff d ∈ slice K e)
    (hz : Centers K e z) (x : I → X.ι → ℂ)
    (hx : ∀ j, (fun i => x i j) ∈ terms K e z)
    (o : I) (ho : x o = 0) (i : I) :
    (World.fin e).v (Matrix.of fun j k => eval (x i) (pderiv k (S.q j))).det = 1 := by
  let m (i) := Matrix.of fun j k => eval (x i) (pderiv k (S.q j))
  have : m o = 1 := by
    ext j k
    simpa [m, ho, Matrix.one_apply, dPol_apply, Pi.single_apply] using S.jac j (Pi.single k 1)
  refine hz.transfer (det_mem m (fun j k => ?_)) o (by simp [this]) i
  have hp (d) : (pderiv k (S.q j)).coeff d ∈ slice K e := by
    rw [coeff_pderiv]
    exact mul_mem (hc ..) (add_mem (natCast_mem ..) (one_mem _))
  simpa [m] using pi_aeval_mem (f := pderiv k (S.q j)) (fun d => terms_const (hp d)) hx

end jac

section adm

variable [NumberField K] [PathKit]

local notation "PS" => MvPowerSeries Unit ℂ

private lemma adm_poly {f : Polynomial ℂ} (hf : f ∈ polys (slice K e)) :
    Adm K (σ := Unit) (f : PowerSeries ℂ) := by
  change Adm K (σ := Unit) (Polynomial.coeToPowerSeries.ringHom f)
  rw [f.as_sum_support_C_mul_X_pow, map_sum]
  apply Adm.sum
  intro i _
  rw [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  exact (Adm.C (polys.cf hf i).1).mul ((Adm.X ()).pow i)

open MvPowerSeries hiding X

private lemma prescribe [SmoothKit]
    (hX : X.Defined K) (hp : p.Defined K)
    (hy : Nodes K e Y) (x : I → X)
    (hr : ∀ i, X.Rat K (x i)) (hg : ∀ i, p.Reg (x i))
    (hx : ∀ a, (fun i => p.eval (x i) a) ∈ terms K e (tip Y)) :
    ∃ t : I → X.Arc Unit, (∀ i, (t i).base = x i) ∧ (∀ i, (t i).Adm K) ∧
      ∀ a, (fun i => p.evalInf (t i) a) ∈ psRing K e Y := by
  choose f hf heq using fun a => hx a
  let u (i) (a) : PS := (((f a).comp (Y i)) : PowerSeries ℂ)
  let inc (i) (a) := u i a - C (p.eval (x i) a)
  have hcc (i a) : constantCoeff (u i a) = p.eval (x i) a := by
    change PowerSeries.constantCoeff _ = _
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_comp]
    exact (heq a i).symm
  have hs (i) : HasSubst (inc i) :=
    hasSubst_of_constantCoeff_zero (by simp [inc, hcc])
  refine ⟨fun i => (p.arc (x i)).subst (inc i), by simp, fun i => ?_, fun a => ?_⟩
  · exact (p.adm_arc hX hp (hr i) (hg i)).subst (hs i) (fun a =>
      (adm_poly (polys.comp (hf a) (hy.mem i))).sub
        (.C (terms_eval hy.centers.mem (hx a) i).1))
  · have ht (i) : p.evalInf ((p.arc (x i)).subst (inc i)) a = u i a := by
      rw [PV.Inf.subst_eq_map _ (hs i), p.evalInf_map, p.evalInf_arc (hg i),
        map_add, substAlgHom_apply, subst_X (hs i), substAlgHom_apply, subst_C]
      simp [inc]
    simp only [ht]
    exact full_poly (hf a)

end adm

variable [MetricKit] [X.Standard] [X.Algebraic]

public lemma den_peak (hs : X.slack (.fin e) = 1) : X.Peak (.fin e) 0 X.den := by
  have h := X.weight_upper (.fin e) 0
  rw [hs, X.weight_zero, one_mul] at h
  rw [PV.Peak, X.coord_zero_den, map_one]
  exact (X.one_le_size ..).antisymm h

variable [Finite I]

private lemma recover (hX : X.Defined K) (hp : p.Defined K)
    (hn : Nice p e) (hy : Nodes K e Y)
    (o : I) (x : I → X) (ho : x o = 0)
    (hg : ∀ i, p.Reg (x i))
    (ha : ∀ j, (fun i => X.aff (x i) X.den j) ∈ terms K e (tip Y))
    (t : I → X.Arc Unit) (ht : ∀ i, (t i).base = x i)
    (he : ∀ a, (fun i => p.evalInf (t i) a) ∈ psRing K e Y) :
    On e (psRing K e Y) o t := by
  let S := p.system p.reg_zero
  have hS := p.system_defined p.reg_zero hX hp hX.rat_zero
  have hc (i d) : (S.q i).coeff d ∈ slice K e := ⟨hS.coeff .., hn.coeff ..⟩
  let c := X.aff 0 X.den
  have hz (j) : c j ∈ slice K e := by
    simpa [ho, c] using terms_eval hy.centers.mem (ha j) o
  let u (i) (j) := (t i).aff X.den j - algebraMap ℂ _ (c j)
  let z (i) (j) := PowerSeries.constantCoeff (u i j)
  have ez (i j) : z i j = X.aff (x i) X.den j - c j := by
    change Aug.res ((t i).aff _ j - _) = _
    rw [map_sub, PV.Inf.res_aff, ht, AlgHom.commutes, Algebra.algebraMap_self_apply]
  have low (j) : (fun i => z i j) ∈ terms K e (tip Y) := by
    simp only [ez]
    exact sub_mem (ha j) (terms_const (hz j))
  have hz0 : z o = 0 := by funext j; simp [ez, ho, c]
  refine On.of_aff hn.slack (j := X.den) (by rw [ht, ho]; exact den_peak hn.slack)
    (fun j => ?_)
  suffices (fun i => u i j) ∈ psRing K e Y by
    simpa only [Pi.add_def, u, sub_add_cancel] using add_mem this (hy.plate.const (hz j))
  refine through_implicit hy.mem S.q hc u low (jac_unit S hc hy.centers z low o hz0) ?_ j
  intro k
  have eout (i) : MvPolynomial.aeval (u i) (S.q k) =
      ∑ a, algebraMap ℂ _ (S.A k a) * p.evalInf (t i) a := by
    have hd : X.coord (t i).base X.den ≠ 0 := by rw [ht]; exact (hg i).1
    simpa only [p.eval_zero, Pi.zero_apply, map_zero, sub_zero] using S.eqn_inf k (t i) hd
  change (fun i => MvPolynomial.aeval (u i) _) ∈ psRing K e Y
  simp only [eout]
  exact pi_sum_mem fun a _ =>
    mul_mem (hy.plate.const ⟨hS.mat k a, hn.mat k a⟩) (he a)

/-- Interpolate admissible paths with recorded coordinates.
The input records (at order zero) need not use coefficients in
the number field. They are first descended by integral interpolation. -/
public theorem Nice.interpolate [PathKit] [SmoothKit] [NumberField K]
    (hn : Nice p e) (hX : X.Defined K) (hp : p.Defined K)
    (hy : Nodes K e Y) (o : I) (x : I → X) (ho : x o = 0)
    (hr : ∀ i, X.Rat K (x i))
    (hx : On e (terms ⊤ e (tip Y)) o (fun i => X.lift (x i))) :
    ∃ t : I → X.Arc Unit, (∀ i, (t i).base = x i) ∧
      (∀ i, (t i).Adm K) ∧
      On e (psRing K e Y) o t ∧
      ((∀ i, x i = 0) → ∀ i, t i = 0) := by
  by_cases hstill : ∀ i, x i = 0
  · refine ⟨fun _ => 0, by simp [hstill], fun _ => PV.Inf.adm_zero hX,
      ?_, by simp⟩
    simpa using On.const (o := o) hn.slack hy.plate hX.rat_zero
  have hz := hy.centers
  have hd := den_peak hn.slack
  have ha (j) : (fun i => X.aff (x i) X.den j) ∈ terms K e (tip Y) := by
    refine hz.descend ?_ (fun i => K.div_mem (hr i _) (hr i _))
    simpa [lift_aff] using (hx.aff hn.slack hz.top.plate (j := X.den)
      (by rw [PV.lift_base, ho]; exact hd)).2 j
  have hg (i) : p.Reg (x i) := by
    apply hn.disc.reg_of_lt
    rw [X.chord_comm, one_pow]
    refine (X.chord_le_aff _ hd.ne _).trans_lt ?_
    rw [World.loss_ultra, one_mul]
    exact World.sup_lt _ one_pos fun j => by
      simpa [ho] using hz.close_terms (ha j) o i
  have hm (a j) : p.mat a j ∈ slice K e :=
    ⟨hp a j, show (World.fin e).v _ ≤ 1 by simpa using hn.disc.mat a j⟩
  obtain ⟨t, ht, hadm, he⟩ := prescribe hX hp hy x hr hg (fun a =>
    pi_sum_mem fun j _ => mul_mem (terms_const (hm a j)) (ha j))
  exact ⟨t, ht, hadm, recover hX hp hn hy o x ho hg ha t ht he, fun h => (hstill h).elim⟩

end SAV.MX.Bridge
