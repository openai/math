module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Edge

/-!
# Dlog edges: analytic identity

Weight edges by a character with normalizing scalar. Show that weighted
dlog is the Kronecker one-form. Compare first the vertical coefficient,
then the horizontal coefficient; in each case, the difference has the
nontrivial multiplier and extends holomorphically over zero. Thus it
vanishes by elliptic function theory.

Also compute the regularized value, using the same formula.
-/

@[expose] public section
noncomputable section

open Filter Topology UpperHalfPlane PeriodPair

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
namespace Wheel

local notation "ω" => tatePeriod

variable {M : ℕ}

/-- Character parameter. -/
def twist (r : ZMod M) : ℂ := r.val / (M : ℂ)

def phase (r : ZMod M) := ex (twist r)

def weight (r b : ZMod M) :=
  phase (r*b) / (phase r + phase (-r) - 2)

variable [NeZero M]

lemma twist_off (z : ℍ) {r : ZMod M} (hr : r ≠ 0) : twist r ∉ lat z := by
  intro h
  obtain ⟨m,n,e⟩ := mem_lat.mp h
  have k : (M : ℤ) * n = r.val := (indep_int z (a := M*m) (c := 0) (by
    push_cast
    rw [zero_mul,zero_add, mul_assoc, ← mul_add, e, twist, mul_div_cancel₀]
    exact Nat.cast_ne_zero.mpr (NeZero.ne M))).2
  exact hr (by simpa using congrArg (Int.cast : ℤ → ZMod M) k.symm)

lemma phase_int (n : ℤ) : phase (n : ZMod M) = ex (n/(M:ℂ)) := by
  rw [phase,twist, ← div_eq_one_iff_eq (ex_ne _), ← ex_sub,ex_eq_one]
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n:ZMod M).val - n) M).mp (by simp)
  refine ⟨k,?_⟩
  rw [← sub_div,div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne M)),mul_comm]
  exact_mod_cast hk

lemma phase_add (r s : ZMod M) : phase (r+s) = phase r * phase s := by
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective r
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective s
  rw [← Int.cast_add,phase_int,phase_int,phase_int,Int.cast_add,add_div,ex_add]

lemma phase_neg (r : ZMod M) : phase (-r) = (phase r)⁻¹ := by
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective r
  rw [← Int.cast_neg,phase_int,phase_int,Int.cast_neg,neg_div,ex_neg]

omit [NeZero M] in
lemma phase_zero : phase (0 : ZMod M) = 1 := by simp [phase,twist]

omit [NeZero M] in
lemma phase_ne (r : ZMod M) : phase r ≠ 0 := ex_ne _

lemma phase_pow (r : ZMod M) (n : ℕ) : phase r ^ n = phase ((n : ZMod M)*r) := by
  induction n with
  | zero => simp [phase_zero]
  | succ n ih => rw [pow_succ,ih, Nat.cast_succ, add_mul,one_mul,phase_add]

lemma phase_tors (r : ZMod M) : phase r ^ M = 1 := by simp [phase_pow,phase_zero]

variable {r : ZMod M}

lemma phase_nontrivial (hr : r ≠ 0) : phase r ≠ 1 := by
  intro e
  obtain ⟨n,hn⟩ := ex_eq_one.mp e
  exact twist_off UpperHalfPlane.I hr (mem_lat.mpr ⟨0,n,by simp [hn]⟩)

lemma weight_galois (σ : ℂ ≃+* ℂ) (a : ZMod M)
    (ha : ∀ w : ℂ, w ^ M = 1 → σ w = w ^ a.val) (r b : ZMod M) :
    σ (weight r b) = weight (a*r) b := by
  have e (x) : σ (phase x) = phase (a*x) := by
    rw [ha _ (phase_tors x), phase_pow, ZMod.natCast_zmod_val]
  simp [weight,e,map_ofNat,mul_assoc]

lemma weight_shift (r b : ZMod M) :
    weight r (b-1) = ex (-twist r) * weight r b := by
  rw [weight,weight, mul_sub,mul_one,sub_eq_add_neg,phase_add,phase_neg,ex_neg, ← phase]
  ring

lemma residue (hM : 5 ≤ M) (hr : r ≠ 0) :
    ∑ b, weight r b * (eorder b : ℂ) = 1 := by
  have := level_nontrivial hM
  have e (b : ZMod M) : (eorder b : ℂ) = (if b = 1 then 1 else 0) +
      (if b = -1 then 1 else 0) - 2 * (if b = 0 then 1 else 0) := by
    by_cases h : b = 0
    · simp [eorder,h]
    by_cases hp : b = 1
    · simp [eorder,hp,one_ne_neg_one' hM]
    simp [eorder,h,hp]
  have n : phase r + phase (-r) - 2 ≠ 0 := by
    intro h
    apply pow_ne_zero 2 (sub_ne_zero.mpr (phase_nontrivial hr))
    rw [phase_neg] at h
    linear_combination phase r * h - mul_inv_cancel₀ (phase_ne r)
  simp only [e,mul_sub,mul_add,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  rw [weight,weight,weight,mul_one,mul_neg,mul_one,mul_zero,phase_zero]
  field_simp

/-! ## Analytic principle -/

variable {z : ℍ} {t : ℂ}

lemma vanish (hr : r ≠ 0) (F : ℂ → ℂ)
    (ha : ∀ t, t ∉ lat z → AnalyticAt ℂ F t)
    (h0 : ExtHol F 0)
    (h1 : ∀ t, t ∉ lat z → F (t+1) = F t)
    (hz : ∀ t, t ∉ lat z → F (t+z) = ex (-twist r) * F t)
    (ht : t ∉ lat z) : F t = 0 := by
  have pow (n : ℕ) (t : ℂ) (ht : t ∉ lat z) :
      F (t+n*z) = (phase r)⁻¹ ^ n * F t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul, ← add_assoc,hz _ (off_add ht
        (mem_lat.mpr ⟨n,0,by simp⟩)),ih, pow_succ',ex_neg,← phase,mul_assoc]
  have p1 : Per F 1 := fun x => (punct_off (stdPair z) x).mono h1
  have pz : Per F (times M z) := by
    rw [coe_times (NeZero.pos M)]
    intro x
    filter_upwards [punct_off (stdPair z) x] with t ht using
      (pow M t ht).trans (by rw [inv_pow,phase_tors,inv_one,one_mul])
  have ext (t) : ExtHol F t := by
    by_cases ht : t ∈ lat z
    · obtain ⟨a,b,rfl⟩ := mem_lat.mp ht
      let n := (a : ZMod M).val
      have m : a*(z:ℂ)+b-n*z ∈ lat (times M z) := by
        obtain ⟨q,e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-n) M).mp (by simp [n])
        have e' : (a:ℂ) = (M:ℂ)*q+n := by exact_mod_cast sub_eq_iff_eq_add.mp e
        exact mem_lat.mpr ⟨q,b,by rw [e',coe_times (NeZero.pos M)]; ring⟩
      have he : ExtHol F (a*z+b-n*z) :=
        (Per.lattice pz p1 m).neg.translate (by simpa)
      refine ((ExtHol.analytic (analyticAt_const (v := (phase r)⁻¹ ^ n))).mul
        (he.comp (g := fun t => t-n*z) (by fun_prop) (punct_sub _ _))).congr ?_
      filter_upwards [(punct_sub (a*z+b) (n*z)).eventually (punct_off (stdPair z) _)]
        with x hx
      rw [← pow n _ hx, sub_add_cancel]
    · exact .analytic (ha _ ht)
  have e := elliptic_const (stdPair (times M z)) pz p1 ext (t+z) t
  rw [fill_apply (ha _ (off_add ht (tau_mem z))).continuousAt,fill_apply (ha _ ht).continuousAt,
    hz _ ht,ex_neg, ← phase] at e
  by_contra hn
  exact phase_nontrivial hr (inv_eq_one.mp (mul_right_cancel₀ hn (e.trans (one_mul _).symm)))

/-! ## Dlogs -/

def D (f : ℂ × ℂ → ℂ) (p v : ℂ × ℂ) := fderiv ℂ f p v / f p

lemma D_ana {f : ℂ × ℂ → ℂ} {p} (hf : AnalyticAt ℂ f p) (hn : f p ≠ 0) (v) :
    AnalyticAt ℂ (fun q => D f q v) p :=
  (((ContinuousLinearMap.apply ℂ ℂ) v).analyticAt _ |>.comp hf.fderiv).div hf hn

lemma D_factor {f g h : ℂ × ℂ → ℂ} {p}
    (hg : AnalyticAt ℂ g p) (gn : g p ≠ 0)
    (hh : AnalyticAt ℂ h p) (hn : h p ≠ 0) (k : ℤ)
    (e : f =ᶠ[𝓝 p] fun q => g q ^ k * h q) (v) :
    D f p v = D h p v + k * D g p v := by
  unfold D
  have d := (hasDerivAt_zpow (x := g p) (m := k) (.inl gn)).comp_hasFDerivAt p
    hg.differentiableAt.hasFDerivAt
  rw [(((d.mul hh.differentiableAt.hasFDerivAt).congr_of_eventuallyEq e)).fderiv,e.eq_of_nhds]
  simp [zpow_sub₀ gn]
  field_simp

variable (S : CurvePackage M)

def sumD (r : ZMod M) (z : ℍ) (t : ℂ) (v : ℂ × ℂ) :=
  ∑ b, weight r b * D (S.H b) (z,t) v

def err (r : ZMod M) (z : ℍ) (t : ℂ) (v : ℂ × ℂ) :=
  sumD S r z t v - (kron z t (twist r) * v.2 + Kron.d z t (twist r) / ω * v.1)

lemma err_add (z t r v u) :
    err S r z t (v + u) = err S r z t v + err S r z t u := by
  simp only [err,sumD,D,map_add,add_div,mul_add,Finset.sum_add_distrib,Prod.fst_add,Prod.snd_add]
  ring

variable (hr : r ≠ 0)

include hr in
lemma err_analytic (ht : t ∉ lat z) (v) :
    AnalyticAt ℂ (fun t => err S r z t v) t := by
  have hs : AnalyticAt ℂ (fun t => sumD S r z t v) t := by
    apply Finset.analyticAt_fun_sum
    intro b _
    exact analyticAt_const.mul ((D_ana (S.H_ana b ht) (S.H_ne b ht) v).comp
      (x := t) (f := fun u => ((z : ℂ),u)) (analyticAt_const.prod analyticAt_id))
  have k := Kron.joint ht (twist_off z hr)
  exact hs.sub ((k.transp.slice.mul analyticAt_const).add
    ((k.deriv.transp.slice.div analyticAt_const tatePeriod_ne_zero).mul analyticAt_const))

lemma err_one (z : ℍ) (t : ℂ) (v) :
    err S r z (t+1) v = err S r z t v := by
  have d (b) : D (S.H b) (z,t+1) v = D (S.H b) (z,t) v := by
    let q : ℂ × ℂ := (z,t)
    have e : (fun p => S.H b (p + (0,1))) =ᶠ[𝓝 q] S.H b := by
      filter_upwards [continuousAt_fst.eventually (nearby_tau z)] with ⟨τ,w⟩ h
      change ∃ z : ℍ, τ = z at h
      obtain ⟨z,rfl⟩ := h
      simp [Prod.mk_add_mk,S.H_one]
    rw [D,D,S.H_one,← e.fderiv_eq,fderiv_comp_add_right,Prod.mk_add_mk,add_zero]
  simp [err,sumD,d,Kron.one,Kron.d_one]

omit [NeZero M] in
lemma D_tau (b) (ht : t ∉ lat z) (v : ℂ × ℂ) :
    D (S.H b) (z,t+z) (v.1,v.2+v.1) = D (S.H (b+1)) (z,t) v := by
  let L : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
    (ContinuousLinearMap.fst ..).prod ((ContinuousLinearMap.snd ..) + (ContinuousLinearMap.fst ..))
  let q : ℂ × ℂ := (z,t)
  have e : S.H b ∘ L =ᶠ[𝓝 q] S.H (b+1) := by
    filter_upwards [continuousAt_fst.eventually (nearby_tau z)] with ⟨τ,w⟩ h
    change ∃ z : ℍ, τ = z at h
    obtain ⟨z,rfl⟩ := h
    exact S.H_tau ..
  have a : DifferentiableAt ℂ (S.H b) (L q) :=
    (S.H_ana b (off_add ht (tau_mem z))).differentiableAt
  rw [D,D,S.H_tau,←e.fderiv_eq,(a.hasFDerivAt.comp q L.hasFDerivAt).fderiv]
  rfl

include hr in
lemma err_tau (ht : t ∉ lat z) (v : ℂ × ℂ) :
    err S r z (t+z) (v.1,v.2+v.1) = ex (-twist r) * err S r z t v := by
  have e : sumD S r z (t+z) (v.1,v.2+v.1) = ex (-twist r) * sumD S r z t v := by
    rw [sumD,sumD,← Equiv.sum_comp (Equiv.subRight 1), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by
      simp only [Equiv.subRight_apply,D_tau S _ ht,sub_add_cancel,weight_shift,mul_assoc])
  rw [err,err,e,Kron.tau,Kron.d_tau ht (twist_off z hr)]
  dsimp
  field_simp
  ring

/-! ## At zero -/

def param (p : ℂ × ℂ) : ℂ := S.w (ofComplex p.1) * p.2

def Dscale (z : ℍ) : ℂ := deriv (S.w ∘ ofComplex) z / S.w z

omit [NeZero M] in
lemma param_ana (z : ℍ) (t) : AnalyticAt ℂ (param S) ((z:ℂ),t) :=
  ((S.analytic_w z).comp (x := ((z:ℂ),t)) (f := Prod.fst) analyticAt_fst).mul analyticAt_snd

omit [NeZero M] in
lemma D_param (z : ℍ) (ht : t ≠ 0) (v : ℂ × ℂ) :
    D (param S) (z,t) v = Dscale S z * v.1 + 1/t * v.2 := by
  have hw := (S.analytic_w z).differentiableAt.hasDerivAt.hasFDerivAt
  have d : HasFDerivAt (param S) _ ((z:ℂ),t) :=
    (hw.comp (f := Prod.fst) ((z:ℂ),t) hasFDerivAt_fst).mul hasFDerivAt_snd
  rw [D,d.fderiv]
  simp [param,Dscale]
  have := S.w_ne z
  field_simp; ring

variable (R : ∀ b, S.Regularize b)

include hr in
lemma regular_sum (z : ℍ) (v : ℂ × ℂ) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), sumD S r z t v =
      (∑ b, weight r b * D (R b).G (z,t) v) + (Dscale S z * v.1 + 1/t * v.2) := by
  have ev (b) : ∀ᶠ t in 𝓝[≠] (0:ℂ), D (S.H b) (z,t) v =
      D (R b).G (z,t) v + (eorder b : ℂ) * D (param S) (z,t) v := by
    have c : Tendsto (fun t => ((z:ℂ),t)) (𝓝[≠] (0:ℂ)) (𝓝 ((z:ℂ),0)) :=
      tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
    have g := (R b).analytic z
    filter_upwards [punct_off (stdPair z) 0,c.eventually g.eventually_analyticAt,
      c.eventually (g.continuousAt.eventually_ne ((R b).ne_zero z))] with t ht ha hn
    refine D_factor (param_ana S z t) ?_ ha hn (eorder b) ?_ v
    · simp [param,S.w_ne, ne_of_off ht]
    · filter_upwards [nearby_off ht] with ⟨τ,u⟩ h
      change ∃ z : ℍ, τ = z ∧ u ∉ lat z at h
      obtain ⟨_,rfl,hu⟩ := h
      simpa [param] using (R b).eq hu
  filter_upwards [eventually_all.mpr ev, eventually_mem_nhdsWithin]
    with t he ht
  simp only [sumD, he,mul_add,Finset.sum_add_distrib]
  rw [← D_param S z ht]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul,residue S.hM hr, one_mul]

include hr in
lemma regular_err (z : ℍ) (v : ℂ × ℂ) :
    ExtHol (fun t => err S r z t v) 0 ∧
    fill (fun t => err S r z t v) 0 =
      (∑ b, weight r b * D (R b).G (z,0) v) + Dscale S z * v.1 -
      (L z (twist r) * v.2 + deriv (L z) (twist r) / ω * v.1) := by
  have hw := twist_off z hr
  obtain ⟨g,hg,g0,e⟩ := Kron.d_regular hw
  let A (t : ℂ) := (∑ b, weight r b * D (R b).G (z,t) v) + Dscale S z * v.1 -
      (Kron.reg z (twist r) t * v.2 + g t / ω * v.1)
  have ha : AnalyticAt ℂ A 0 := by
    refine AnalyticAt.sub (AnalyticAt.add ?_ analyticAt_const)
      (((Kron.reg_ana hw).mul analyticAt_const).add
        ((hg.div analyticAt_const tatePeriod_ne_zero).mul analyticAt_const))
    apply Finset.analyticAt_fun_sum
    intro b _
    exact analyticAt_const.mul
      ((D_ana ((R b).analytic z) ((R b).ne_zero z) v).comp (x := (0:ℂ))
        (f := fun t => ((z:ℂ),t)) (analyticAt_const.prod analyticAt_id))
  have eq : (fun t => err S r z t v) =ᶠ[𝓝[≠] 0] A := by
    filter_upwards [regular_sum S hr R z v,e,eventually_mem_nhdsWithin] with t he e ht
    unfold err A
    rw [he,Kron.regular ht hw,e]
    ring
  refine ⟨⟨_,ha,eq⟩,?_⟩
  rw [fill_of_eq ha.continuousAt eq]
  simp [A,Kron.reg_zero hw,g0]

include hr R

lemma err_zero (ht : t ∉ lat z) (v : ℂ × ℂ) : err S r z t v = 0 := by
  have h (u : ℂ × ℂ)
      (hz : ∀ t, t ∉ lat z → err S r z (t+z) u = ex (-twist r) * err S r z t u) {t : ℂ}
      (ht : t ∉ lat z) : err S r z t u = 0 :=
    vanish hr (fun t => err S r z t u) (fun _ h => err_analytic S hr h u)
      (regular_err S hr R z u).1 (fun _ _ => err_one S ..) hz ht
  have vert (b : ℂ) {t : ℂ} (ht : t ∉ lat z) : err S r z t (0,b) = 0 :=
    h (0,b) (fun t ht => by simpa using err_tau S hr ht (0,b)) ht
  refine h v (fun t ht => ?_) ht
  rw [← err_tau S hr ht v, show (v.1,v.2+v.1) = v + (0,v.1) by ext <;> simp,
    err_add, vert _ (off_add ht (tau_mem z)), add_zero]

/-- Weighted dlog identity off the lattice. -/
lemma sumD_formula (ht : t ∉ lat z) (v : ℂ × ℂ) :
    sumD S r z t v =
      kron z t (twist r) * v.2 + Kron.d z t (twist r) / ω * v.1 :=
  sub_eq_zero.mp (err_zero S hr R ht v)

/-- Regularized identity at zero, along the zero section. -/
lemma sum0_formula (z : ℍ) (v : ℂ) :
    ∑ b, weight r b * D (R b).G (z,0) (v,0) =
      ((- ℘[stdPair z] (twist r) - eta z) / ω - Dscale S z) * v := by
  have e := (regular_err S hr R z (v,0)).2
  have p : (fun t => err S r z t (v,0)) =ᶠ[𝓝[≠] 0] fun _ => 0 :=
    (punct_off (stdPair z) 0).mono (fun _ ht => err_zero S hr R ht _)
  rw [fill_of_eq continuousAt_const p, (hasDeriv_L (twist_off z hr)).deriv] at e
  dsimp only at e
  linear_combination -e

end Wheel
end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
