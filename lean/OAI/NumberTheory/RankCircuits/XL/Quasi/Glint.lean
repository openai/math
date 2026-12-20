module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Weights

/-!
# Covariance of theta's logarithmic derivative
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open UpperHalfPlane Filter Topology
local notation "ω" => tatePeriod
open scoped MatrixGroups

variable {τ : ℍ} {z : ℂ}

private lemma shift (f : ℂ → ℂ) (w c : ℂ) (hw : w ∈ lat τ)
    (h : ∀ z, z ∉ lat τ → f (z+w) = f z + c) (a : ℤ) (hz : z ∉ lat τ) :
    f (z + a*w) = f z + a*c := by
  have off (a : ℤ) : z + a*w ∉ lat τ :=
    off_add hz (by simpa using (lat τ).smul_mem a hw)
  induction a using Int.induction_on with
  | zero => simp
  | succ i ih =>
    simp only [Int.cast_add, Int.cast_one]
    rw [add_mul, one_mul, ← add_assoc, h _ (off i), ih]; ring
  | pred i ih =>
    have h := h _ (off (-(i:ℤ)-1))
    rw [show z + ((-(i:ℤ)-1:ℤ):ℂ)*w + w = z + ((-(i:ℤ):ℤ):ℂ)*w by push_cast; ring, ih] at h
    push_cast at *
    linear_combination -h

lemma L_add (hz : z ∉ lat τ) (a b : ℤ) :
    L τ (z + (a*(τ:ℂ) + b)) = L τ z - a*ω := by
  have u := shift (L τ) τ (-ω) (tau_mem τ) (fun z hz => by rw [L_tau hz]; ring) a hz
  have v := shift (L τ) 1 0 (one_lat τ) (fun z hz => by rw [L_one hz, add_zero]) b
    (off_add hz (by simpa using (lat τ).smul_mem a (tau_mem τ)))
  rw [u, mul_one] at v
  rw [← add_assoc, v]; ring

lemma denom_identity (γ : SL(2,ℤ)) (τ : ℍ) :
    denom γ τ * (γ 0 0 : ℂ) - (γ 1 0 : ℂ) * denom γ τ * ((γ • τ : ℍ):ℂ) = 1 := by
  rw [mul_assoc, MixedTate.Elliptic.denom_mul, denom_SL]
  have h := γ.property
  rw [Matrix.det_fin_two] at h
  have h := congrArg (Int.cast : ℤ → ℂ) h
  push_cast at h
  linear_combination h

lemma L_covary (γ : SL(2,ℤ)) (hz : z ∉ lat (γ • τ)) :
    L (γ • τ : ℍ) z = denom γ τ * L τ (denom γ τ * z) + ω * γ 1 0 * denom γ τ * z := by
  let v := γ • τ
  let d := denom γ τ
  let f x := L v x - d * L τ (d*x) - ω * γ 1 0 * d * x
  have off (x : ℂ) (hx : x ∉ lat v) : d*x ∉ lat τ := mt ((std_scale γ τ).mem x).mp hx
  have τp : Per f v := by
    intro y
    filter_upwards [punct_off (stdPair v) y] with x hx
    unfold f
    rw [L_tau hx, mul_add d, show d*(v:ℂ) = _ from MixedTate.Elliptic.denom_mul γ τ,
      L_add (off x hx)]
    unfold v d
    linear_combination ω * denom_identity γ τ
  have one : Per f 1 := by
    intro y
    filter_upwards [punct_off (stdPair v) y] with x hx
    unfold f
    rw [L_one hx, mul_add d, show d*1 = _ from (mul_one d).trans (denom_SL γ τ),
      L_add (off x hx)]
    ring
  have an (x : ℂ) (hx : x ∉ lat v) : AnalyticAt ℂ f x :=
    (((L_joint hx).slice).sub (analyticAt_const.mul
      ((L_joint (off x hx)).slice.comp (f := fun x => d*x) (by fun_prop)))).sub (by fun_prop)
  let g x := L0 v x - d * L0 τ (d*x) - ω * γ 1 0 * d * x
  have ag : AnalyticAt ℂ g 0 := by
    have : AnalyticAt ℂ (L0 τ) (d*0) := by simpa using (L0_joint τ).slice
    exact (((L0_joint v).slice).sub (analyticAt_const.mul
      (this.comp (f := fun x => d*x) (by fun_prop)))).sub (by fun_prop)
  have eq : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [punct_off (stdPair v) 0] with x hx
    have dn : d ≠ 0 := denom_ne_zero _ _
    unfold f g
    rw [L_regular hx, L_regular (off x hx), mul_add d, ← mul_div_assoc, mul_div_mul_left _ _ dn]
    ring
  have h := elliptic_const (stdPair v) τp one (ext_lattice (L := stdPair v) τp one ⟨g,ag,eq⟩
    (fun x hx => .analytic (an x hx))) z 0
  rw [fill_apply (an z hz).continuousAt, fill_of_eq ag.continuousAt eq] at h
  unfold f g v d at h
  rw [mul_zero, L0_zero, L0_zero] at h
  linear_combination h

variable {N : ℕ} {s : ZMod N}

def knot (s b : ZMod N) (τ : ℍ) : ℂ :=
  (s.val*(τ:ℂ) + b.val)/N

def flick (s b : ZMod N) (τ : ℍ) (z : ℂ) : ℂ :=
  -(L τ (knot s b τ + z/ω)/ω) - s.val/(N:ℂ)

def glint (s b : ZMod N) (τ : ℍ) : ℂ → ℂ :=
  flick s b (times N τ)

variable [NeZero N]

lemma knot_off (hs : s ≠ 0) (b) (τ : ℍ) : knot s b τ ∉ lat τ := by
  have h := tors_mem τ s.val b.val N (by exact_mod_cast NeZero.ne N)
  push_cast at h
  intro e
  apply hs
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd s.val N).mpr (h.mp e).1

lemma nearby_knot (hs : s ≠ 0) (b) (τ : ℍ) (d : ℂ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), knot s b τ + d*z/ω ∉ lat τ := by
  have h : Continuous (fun z => knot s b τ + d*z/ω) := by fun_prop
  exact (h.continuousAt (x:=0)).eventually (by simpa using off_lat (knot_off hs b τ))

lemma glint_analytic (hs : s ≠ 0) (b) (τ : ℍ) : AnalyticAt ℂ (glint s b τ) 0 := by
  unfold glint flick
  exact ((((L_joint (by simpa using knot_off hs b (times N τ))).slice.comp
    (f := fun z => knot s b (times N τ) + z/ω) (by fun_prop)).div_const).neg).sub
      analyticAt_const

private lemma carry (s b t : ZMod N) (a c : ℤ) (h : s*a + b*c = t) :
    ∃ m : ℤ, (s.val : ℂ)*a + b.val*c = t.val + (N : ℂ)*m := by
  obtain ⟨m,e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (s.val*a + b.val*c - t.val) N).mp (by simp [h])
  exact ⟨m, by exact_mod_cast show (s.val:ℤ)*a + b.val*c = t.val + (N:ℤ)*m by omega⟩

lemma flick_covary (γ : SL(2,ℤ)) (τ : ℍ) (hs : s ≠ 0) (b t k : ZMod N) (ht : t ≠ 0)
    (e : s * γ 0 0 + b * γ 1 0 = t) (g : s * γ 0 1 + b * γ 1 1 = k) :
    flick s b (γ • τ) =ᶠ[𝓝 0] fun z =>
      denom γ τ * flick t k τ (denom γ τ * z) - γ 1 0 * denom γ τ * z / ω := by
  obtain ⟨m,hm⟩ := carry _ _ _ _ _ e
  obtain ⟨n,hn⟩ := carry _ _ _ _ _ g
  let d := denom γ τ
  have nz : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have map : d * knot s b (γ • τ) = knot t k τ + (m*(τ:ℂ)+n) := by
    unfold knot d
    field_simp
    linear_combination s.val * MixedTate.Elliptic.denom_mul γ τ + b.val * denom_SL γ τ + (τ:ℂ)*hm + hn
  have anomaly :
      d * m + d * t.val / N - s.val / (N:ℂ) = γ 1 0 * d * knot s b (γ • τ) := by
    unfold knot d
    field_simp
    linear_combination -denom γ τ * hm + s.val * denom_identity γ τ
  filter_upwards [nearby_knot hs b (γ • τ) 1, nearby_knot ht k τ d] with z hz hz'
  rw [one_mul] at hz
  have v : denom γ τ * (knot s b (γ • τ) + z / ω) =
      knot t k τ + d*z/ω + (m*(τ:ℂ)+n) := by
    rw [mul_add, map]; unfold d; ring
  unfold flick
  rw [L_covary γ hz, v, L_add hz', add_div]
  rw [mul_assoc ω, mul_assoc ω, mul_div_cancel_left₀ _ tatePeriod_ne_zero]
  rw [mul_sub _ _ ((m:ℂ)*ω), ← mul_assoc _ (m:ℂ), sub_div, mul_div_cancel_right₀ _ tatePeriod_ne_zero]
  unfold d at *
  linear_combination anomaly

lemma glint_covary (γ : SL(2,ℤ)) (τ : ℍ) (c : ℤ) (hc : γ 1 0 = N*c)
    (hs : s ≠ 0) (b t k : ZMod N) (ht : t ≠ 0)
    (e : s * γ 0 0 + b * c = t) (g : b * γ 1 1 = k) :
    glint s b (γ • τ) =ᶠ[𝓝 0] fun z =>
      denom γ τ * glint t k τ (denom γ τ * z) - c * denom γ τ * z / ω := by
  let A : SL(2,ℤ) := ⟨!![γ 0 0, N * γ 0 1; c, γ 1 1], by
    have h := γ.property
    rw [Matrix.det_fin_two, hc] at h
    rw [Matrix.det_fin_two]
    change γ 0 0 * γ 1 1 - (N:ℤ)*γ 0 1*c = _
    linear_combination h⟩
  have de : denom A (times N τ) = denom γ τ := by
    rw [denom_SL, denom_SL, coe_times (NeZero.pos N), hc]
    change (c:ℂ) * _ + γ 1 1 = _
    push_cast; ring
  have z : times N (γ • τ) = A • times N τ := by
    apply UpperHalfPlane.ext
    apply mul_left_cancel₀ (denom_ne_zero A (times N τ))
    rw [MixedTate.Elliptic.denom_mul, de, coe_times (NeZero.pos N), mul_left_comm,
      MixedTate.Elliptic.denom_mul, coe_times (NeZero.pos N)]
    change _ = (γ 0 0 : ℂ) * _ + ((N * γ 0 1 : ℤ) : ℂ)
    push_cast; ring
  unfold glint
  rw [z, ← de]
  refine flick_covary A _ hs b t k ht e ?_
  change s * ((N * γ 0 1 : ℤ) : ZMod N) + b * γ 1 1 = k
  simp [g]

lemma jet_rescale {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) (i : ℕ) :
    iteratedDeriv i (fun z => f (c*z)) 0 = c^i * iteratedDeriv i f 0 := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    have e : deriv (fun z => f (c*z)) =ᶠ[𝓝 0] fun z => c * deriv f (c*z) := by
      have hc : Tendsto (c * ·) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (α := ℂ) (x := 𝓝 0)).const_mul c
      filter_upwards [hc.eventually hf.eventually_analyticAt] with z hz
      rw [mul_comm]
      simpa using! (hz.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id' z).const_mul c)).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', e.iteratedDeriv_eq,
      iteratedDeriv_const_mul_field, ih hf.deriv, pow_succ', mul_assoc]

open CongruenceSubgroup

def gleam (s b : ZMod N) (i : ℕ) (τ : ℍ) := iteratedDeriv i (glint s b τ) 0

omit [NeZero N] in
lemma top_ne (γ : SL(2,ℤ)) (h : γ ∈ Gamma0 N) (hs : s ≠ 0) :
    (γ 0 0 : ZMod N) * s ≠ 0 := by
  have d := congrArg (Int.cast : ℤ → ZMod N) γ.property
  rw [Matrix.det_fin_two] at d
  push_cast at d
  rw [Gamma0_mem.mp h, mul_zero, sub_zero, mul_comm] at d
  intro e
  exact hs (by rw [← one_mul s, ← d, mul_assoc, e, mul_zero])

lemma gleam_zero (γ : SL(2,ℤ)) (τ : ℍ) (h : γ ∈ Gamma0 N) (hs : s ≠ 0) :
    gleam s 0 0 (γ • τ) = denom γ τ * gleam ((γ 0 0 : ZMod N) * s) 0 0 τ := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (Gamma0_mem.mp h)
  simpa [gleam] using (glint_covary γ τ c hc hs 0 _ 0 (top_ne γ h hs)
    (by ring) (zero_mul _)).self_of_nhds

lemma gleam_diff (γ : SL(2,ℤ)) (τ : ℍ) (h : γ ∈ Gamma1 (N^2)) (hs : s ≠ 0)
    (b : ZMod N) (i : ℕ) :
    gleam s b i (γ • τ) - gleam s 0 i (γ • τ) =
      (denom γ τ)^(i+1) * (gleam s b i τ - gleam s 0 i τ) := by
  obtain ⟨a,d,e⟩ := (Gamma1_mem ..).mp h
  let x := ZMod.castHom (show N ∣ N^2 by exact dvd_pow_self _ (by decide)) (ZMod N)
  have a := congrArg x a
  have d := congrArg x d
  rw [map_intCast, map_one] at a d
  obtain ⟨r,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e
  have hc : γ 1 0 = N*(N*r) := by rw [hr]; push_cast; ring
  have cov (b) := glint_covary γ τ _ hc hs b s b hs (by simp [a]) (by rw [d, mul_one])
  let f τ := glint s b τ - glint s 0 τ
  have g (τ) : gleam s b i τ - gleam s 0 i τ = iteratedDeriv i (f τ) 0 :=
    (iteratedDeriv_sub ((glint_analytic hs b τ).contDiffAt)
      (glint_analytic hs 0 τ).contDiffAt).symm
  have e' : f (γ • τ) =ᶠ[𝓝 0] fun z => denom γ τ * f τ (denom γ τ * z) := by
    filter_upwards [cov b, cov 0] with z v w
    simp only [f, Pi.sub_apply, v, w]
    ring
  have an : AnalyticAt ℂ (f τ) 0 := (glint_analytic hs b τ).sub (glint_analytic hs 0 τ)
  rw [g, g, e'.iteratedDeriv_eq, iteratedDeriv_const_mul_field, jet_rescale an,
    pow_succ', mul_assoc]

end OAI.NumberTheory.RankCircuits.XL.Quasi
