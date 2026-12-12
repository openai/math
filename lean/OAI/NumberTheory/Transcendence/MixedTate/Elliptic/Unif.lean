module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CubicSmooth
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Fay
public import OAI.NumberTheory.Transcendence.Geo.An.Smooth
public import OAI.NumberTheory.Transcendence.Geo.An.CP
public import OAI.NumberTheory.Transcendence.Geo.An.TangentManifold
import OAI.NumberTheory.Transcendence.Exponential.ME.Ramanujan

/-!
# Uniformization of the cubic

We uniformize the family analytically, even prior to construction of the
algebraic group law. This will allow us to use the criterion for extension
of rational maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology PeriodPair UpperHalfPlane
open OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

local notation "ω" => tatePeriod

/-! ### Variation of the lattice -/

def weave (τ w : ℂ) : ℂ × ℂ :=
  ((stdPair (ofComplex τ)).g₂ / w^4, (stdPair (ofComplex τ)).g₃ / w^6)

lemma weave_apply (τ : ℍ) (w : ℂ) :
    weave τ w = ((stdPair τ).g₂ / w^4, (stdPair τ).g₃ / w^6) := by
  simp [weave]

def d₂ (τ : ℍ) : ℂ :=
  (6 * (stdPair τ).g₃ - 4 * eta τ * (stdPair τ).g₂) / ω

def d₃ (τ : ℍ) : ℂ :=
  ((stdPair τ).g₂^2 / 3 - 6 * eta τ * (stdPair τ).g₃) / ω

lemma deriv_g₂ (τ : ℍ) :
    HasDerivAt (fun t => (stdPair (ofComplex t)).g₂) (d₂ τ) τ := by
  simp_rw [std_g₂]
  convert! ((Exponential.ME.Modular.hasDerivAt_E4 τ).const_mul (ω^4)).div_const 12 using 1
  rw [d₂, std_g₂, std_g₃, eta_E2, ← tatePeriod]
  field_simp
  ring

lemma deriv_g₃ (τ : ℍ) :
    HasDerivAt (fun t => (stdPair (ofComplex t)).g₃) (d₃ τ) τ := by
  simp_rw [std_g₃]
  convert! ((Exponential.ME.Modular.hasDerivAt_E6 τ).const_mul (-(ω^6))).div_const 216 using 1
  rw [d₃, std_g₂, std_g₃, eta_E2, ← tatePeriod]
  field_simp
  ring

lemma determinant (τ : ℍ) :
    2 * (stdPair τ).g₂ * d₃ τ - 3 * (stdPair τ).g₃ * d₂ τ =
      2 / (3 * ω) * disc (stdPair τ).g₂ (stdPair τ).g₃ := by
  unfold d₂ d₃ disc
  ring

variable {τ : ℍ} {w : ℂ}

lemma weave_ana (τ : ℍ) (hw : w ≠ 0) :
    AnalyticAt ℂ (fun p => weave p.1 p.2) ((τ:ℂ),w) := by
  have hn : Set.range ((↑) : ℍ → ℂ) ∈ 𝓝 (τ:ℂ) :=
    (nearby_tau τ).mono fun _ ⟨_,he⟩ => ⟨_,he.symm⟩
  have h₂ : AnalyticAt ℂ (fun t => (stdPair (ofComplex t)).g₂) (τ:ℂ) :=
    DifferentiableOn.analyticAt
      (by rintro _ ⟨z,rfl⟩; exact (deriv_g₂ z).differentiableAt.differentiableWithinAt) hn
  have h₃ : AnalyticAt ℂ (fun t => (stdPair (ofComplex t)).g₃) (τ:ℂ) :=
    DifferentiableOn.analyticAt
      (by rintro _ ⟨z,rfl⟩; exact (deriv_g₃ z).differentiableAt.differentiableWithinAt) hn
  exact ((h₂.comp (f := Prod.fst) (x := ((τ:ℂ),w)) analyticAt_fst).div (analyticAt_snd.pow 4) (pow_ne_zero _ hw)).prod
    ((h₃.comp (f := Prod.fst) (x := ((τ:ℂ),w)) analyticAt_fst).div (analyticAt_snd.pow 6) (pow_ne_zero _ hw))

def weaveD (τ : ℍ) (w : ℂ) :=
  fderiv ℂ (fun p => weave p.1 p.2) ((τ:ℂ),w)

lemma weaveD_left (τ : ℍ) (hw : w ≠ 0) :
    weaveD τ w (1,0) = (d₂ τ / w^4, d₃ τ / w^6) :=
  ((weave_ana τ hw).differentiableAt.hasFDerivAt.comp_hasDerivAt (f := (·, w)) (τ:ℂ)
    ((hasDerivAt_id' (τ:ℂ)).prodMk (hasDerivAt_const _ w))).unique
    (((deriv_g₂ τ).div_const (w^4)).prodMk ((deriv_g₃ τ).div_const (w^6)))

lemma weaveD_right (τ : ℍ) (hw : w ≠ 0) :
    weaveD τ w (0,1) =
      (-4 * (stdPair τ).g₂ / w^5, -6 * (stdPair τ).g₃ / w^7) := by
  refine ((weave_ana τ hw).differentiableAt.hasFDerivAt.comp_hasDerivAt (f := ((τ:ℂ), ·)) w
    ((hasDerivAt_const _ (τ:ℂ)).prodMk (hasDerivAt_id' w))).unique ?_
  simp only [Function.comp_def, weave_apply]
  convert! (((hasDerivAt_const _ _).div (hasDerivAt_pow 4 w) (pow_ne_zero _ hw)).prodMk
    ((hasDerivAt_const _ _).div (hasDerivAt_pow 6 w) (pow_ne_zero _ hw))) using 1
  congr 1 <;> norm_num <;> field_simp

lemma weave_disc (τ : ℍ) (w : ℂ) :
    disc (weave τ w).1 (weave τ w).2 = disc (stdPair τ).g₂ (stdPair τ).g₃ / w^12 := by
  rw [weave_apply]
  exact disc_scale _

lemma weave_disc_ne (τ : ℍ) (hw : w ≠ 0) :
    disc (weave τ w).1 (weave τ w).2 ≠ 0 := by
  rw [weave_disc]; exact div_ne_zero (disc_ne _) (pow_ne_zero _ hw)

lemma weaveD_beta (τ : ℍ) (hw : w ≠ 0) (v) :
    2 * (weave τ w).1 * (weaveD τ w v).2 - 3 * (weave τ w).2 * (weaveD τ w v).1 =
      2 / (3 * ω) * disc (weave τ w).1 (weave τ w).2 * w^2 * v.1 := by
  rw [weave_disc, weave_apply]
  conv_lhs =>
    rw [show v = v.1 • ((1,0) : ℂ × ℂ) + v.2 • ((0,1) : ℂ × ℂ) by ext <;> simp,
      map_add,map_smul,map_smul,weaveD_left τ hw,weaveD_right τ hw]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  conv_rhs => rw [← mul_div_assoc, ← determinant]
  field_simp
  ring

lemma weaveD_injective (τ : ℍ) (hw : w ≠ 0) : Function.Injective (weaveD τ w) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h := weaveD_beta τ hw v
  rw [hv] at h
  simp [hw,weave_disc_ne τ hw] at h
  rw [show v = v.2 • ((0,1) : ℂ × ℂ) by ext <;> simp [h]] at hv ⊢
  rw [map_smul,weaveD_right τ hw] at hv
  rcases smul_eq_zero.mp hv with e | e
  · rw [e,zero_smul]
  · exfalso
    apply disc_ne (stdPair τ)
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    simp [hw] at h1 h2
    simp [disc,h1,h2]

lemma weave_iso (τ : ℍ) (hw : w ≠ 0) :
    HolIsoAt (fun p => weave p.1 p.2) ((τ:ℂ),w) :=
  .of_fderiv_bijective (holAt_of_analyticAt (weave_ana τ hw))
    ⟨weaveD_injective τ hw,
      (LinearMap.injective_iff_surjective (f := (weaveD τ w).toLinearMap)).mp (weaveD_injective τ hw)⟩

namespace Cubic

open PSpace

variable {S : Scheme.{0}} (C : Cubic S)

lemma pair_exists (b : S.pt ℂ) :
    ∃ T : PeriodPair, T.g₂ = b.eval C.p ∧ T.g₃ = b.eval C.q :=
  uniformizing_pair _ _ (C.disc_eval b).ne_zero

/-- Attached period lattice (choice of basis will not matter). -/
def pair (b : S.pt ℂ) : PeriodPair := (C.pair_exists b).choose

lemma pair₂ (b : S.pt ℂ) : (C.pair b).g₂ = b.eval C.p := (C.pair_exists b).choose_spec.1
lemma pair₃ (b : S.pt ℂ) : (C.pair b).g₃ = b.eval C.q := (C.pair_exists b).choose_spec.2

abbrev Pattern (b : S.pt ℂ) (τ : ℍ) (w : ℂ) := LatticeScale (stdPair τ) (C.pair b) w

variable {b : S.pt ℂ}

lemma pattern_iff :
    C.Pattern b τ w ↔ w ≠ 0 ∧ weave τ w = (b.eval C.p, b.eval C.q) := by
  rw [Pattern, weave_apply, ← pair₂, ← pair₃, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.ne,h.g₂.symm,h.g₃.symm⟩,fun h => .of_coeffs h.1 h.2.1.symm h.2.2.symm⟩

section Parameter

variable {A : Type} [TopologicalSpace A] [Plots A]
variable {b : A → S.pt ℂ} {a : A}

lemma local_pattern (hb : HolAt b a) :
    ∃ (z : A → ℍ) (s : A → ℂ), HolAt (fun t => (z t : ℂ)) a ∧ HolAt s a ∧
      ∀ᶠ t in 𝓝 a, C.Pattern (b t) (z t) (s t) := by
  let u t := ((b t).eval C.p, (b t).eval C.q)
  have hu : HolAt u a :=
    ((C.rp _ trivial).holAt_eval.comp hb).prodMk ((C.rq _ trivial).holAt_eval.comp hb)
  obtain ⟨τ,w,hw⟩ := exists_scale_std (C.pair (b a))
  obtain ⟨g,hg,l,r⟩ := (weave_iso τ hw.ne).exists_inverse
  have e : weave τ w = u a := ((C.pattern_iff).mp hw).2
  dsimp at hg r
  rw [e] at hg r
  have ha : g (u a) = ((τ:ℂ),w) := by rw [← e]; exact l.eq_of_nhds
  let v t := (g (u t)).1
  let z t := ofComplex (v t)
  let s t := (g (u t)).2
  have hv : HolAt v a := (hg.comp hu).fst
  have hs : HolAt s a := (hg.comp hu).snd
  have eq : v =ᶠ[𝓝 a] fun t => (z t : ℂ) := by
    have tt : Tendsto v (𝓝 a) (𝓝 (τ:ℂ)) := by
      rw [← show v a = (τ:ℂ) from congrArg Prod.fst ha]
      exact hv.continuousAt
    filter_upwards [tt.eventually (nearby_tau τ)] with t ht
    obtain ⟨_,ht⟩ := ht
    simp [z,ht]
  refine ⟨z,s,hv.congr eq,hs,?_⟩
  have hne : s a ≠ 0 := by simpa [s,ha] using hw.ne
  filter_upwards [eq,hu.continuousAt.eventually r,hs.continuousAt.eventually_ne hne] with t he hr hn
  exact C.pattern_iff.mpr ⟨hn,by rw [← he]; exact hr⟩

end Parameter

/-! ### The uniformization -/

variable {z v : ℂ}

lemma exists_e (b : S.pt ℂ) (z : ℂ) :
    ∃ a, C.space.π.pt a = b ∧
      (z ∈ (C.pair b).lattice → a = C.inf.pt b) ∧
      (z ∉ (C.pair b).lattice →
        Rep (C.emb.pt a) ![℘[C.pair b] z, ℘'[C.pair b] z, 1]) := by
  by_cases hz : z ∈ (C.pair b).lattice
  · exact ⟨C.inf.pt b,C.π_inf b,fun _ => rfl,fun h => (h hz).elim⟩
  obtain ⟨a,ha,he⟩ := C.exists_point b (i := 2) rfl (eqn_aff.mpr (by
    rw [C.ev_p,C.ev_q,← pair₂,← pair₃]
    exact (C.pair b).derivWeierstrassP_sq _ hz))
  exact ⟨a,ha,fun h => (hz h).elim,fun _ => he⟩

def e (b : S.pt ℂ) (z : ℂ) := (C.exists_e b z).choose

@[simp] lemma π_e (b : S.pt ℂ) (z : ℂ) : C.space.π.pt (C.e b z) = b :=
  (C.exists_e b z).choose_spec.1

lemma e_inf (hz : z ∈ (C.pair b).lattice) : C.e b z = C.inf.pt b :=
  (C.exists_e b z).choose_spec.2.1 hz

lemma e_zero (b : S.pt ℂ) : C.e b 0 = C.inf.pt b := C.e_inf (zero_mem _)

lemma rep_e (hz : z ∉ (C.pair b).lattice) :
    Rep (C.emb.pt (C.e b z)) ![℘[C.pair b] z, ℘'[C.pair b] z, 1] :=
  (C.exists_e b z).choose_spec.2.2 hz

lemma x_e (hz : z ∉ (C.pair b).lattice) :
    (C.e b z).eval C.x = ℘[C.pair b] z := (C.aff_local_iff.mp (C.rep_e hz)).2.1

lemma y_e (hz : z ∉ (C.pair b).lattice) :
    (C.e b z).eval C.y = ℘'[C.pair b] z := (C.aff_local_iff.mp (C.rep_e hz)).2.2

lemma aff_e :
    (C.e b z).support ∈ C.aff ↔ z ∉ (C.pair b).lattice := by
  refine ⟨fun h hz => ?_,fun hz => (C.aff_local_iff.mp (C.rep_e hz)).1⟩
  rw [C.e_inf hz] at h; exact C.inf_not_mem b h

lemma surj_e (a : C.space.X.pt ℂ) (h : C.space.π.pt a = b) :
    ∃ z, C.e b z = a := by
  subst b
  by_cases ha : a.support ∈ C.aff
  · have he := C.cubic_eval ha
    rw [← pair₂,← pair₃] at he
    obtain ⟨z,hz,hx,hy⟩ := cubic_surj _ he
    exact ⟨z,C.unique_point (C.π_e _ _) (C.rep_e hz)
      (by rw [hx,hy]; exact C.rep_aff_eval ha)⟩
  · exact ⟨0,(C.e_zero _).trans (C.inf_of_not_mem a ha).symm⟩

lemma e_eq : C.e b z = C.e b v ↔ z - v ∈ (C.pair b).lattice := by
  constructor
  · intro h
    have hm : z ∉ (C.pair b).lattice ↔ v ∉ (C.pair b).lattice :=
      by rw [← aff_e, ← aff_e,h]
    by_cases hz : z ∈ (C.pair b).lattice
    · exact sub_mem hz ((not_iff_not.mp hm).mp hz)
    · have hv := hm.mp hz
      exact cubic_inj hz hv (by rw [← C.x_e hz, ← C.x_e hv,h])
        (by rw [← C.y_e hz, ← C.y_e hv,h])
  · intro h
    by_cases hz : z ∈ (C.pair b).lattice
    · rw [C.e_inf hz,C.e_inf (by simpa using sub_mem hz h)]
    · have hv : v ∉ (C.pair b).lattice := fun hv => hz (by simpa using add_mem h hv)
      exact C.unique_point (by simp) (C.rep_e hz)
        (by rw [X_eq h,Y_eq h]; exact C.rep_e hv)

lemma rep_scaled (h : C.Pattern b τ w) (hz : z ∉ lat τ) :
    Rep (C.emb.pt (C.e b (w*z))) ![℘[stdPair τ] z / w^2, ℘'[stdPair τ] z / w^3, 1] := by
  rw [← h.X, ← h.Y]
  exact C.rep_e ((h.mem _).not.mpr hz)

lemma rep_zero (h : C.Pattern b τ w) (hz : z ∈ lat τ → z = 0) :
    Rep (C.emb.pt (C.e b (w*z)))
      ![w*z * (z^2 * (stdPair τ).weierstrassPExcept 0 z + 1),
        z^3 * (stdPair τ).derivWeierstrassPExcept 0 z - 2, (w*z)^3] := by
  by_cases hl : z ∈ lat τ
  · obtain rfl := hz hl
    rw [mul_zero,e_zero]
    convert CP.rep_smul (C.rep_inf b) (by norm_num : (-2:ℂ) ≠ 0) using 1
    funext i; fin_cases i <;> simp
  · have hn := ne_of_off hl
    have hw := h.ne
    convert CP.rep_smul (C.rep_scaled h hl) (pow_ne_zero 3 (mul_ne_zero hw hn)) using 1
    rw [expand_X,expand_Y]
    funext i
    fin_cases i <;> simp <;> field_simp

section Joint

variable {A : Type} [TopologicalSpace A] [Plots A] {a : A}
variable {τ : A → ℍ} {b : A → S.pt ℂ} {z w : A → ℂ}

private lemma joint_apply {f : ℍ → ℂ → ℂ}
    (hf : Joint (fun t => f (ofComplex t)) (τ a) (z a))
    (ht : HolAt (fun t => (τ t : ℂ)) a) (hz : HolAt z a) :
    HolAt (fun t => f (τ t) (z t)) a := by
  simpa [Function.comp_def] using (holAt_of_analyticAt hf.ana).comp (f := fun t => ((τ t : ℂ),z t)) (ht.prodMk hz)

lemma hol_vec {x y z : A → ℂ} (hx : HolAt x a) (hy : HolAt y a) (hz : HolAt z a) :
    HolAt (fun t => ![x t,y t,z t]) a := by
  refine regAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

private lemma joint_emb (h : ∀ᶠ t in 𝓝 a, C.Pattern (b t) (τ t) (w t))
    (ht : HolAt (fun t => (τ t : ℂ)) a) (hw : HolAt w a) (hz : HolAt z a)
    (hn : z a ∈ lat (τ a) → z a = 0) :
    HolAt (fun t => C.emb.pt (C.e (b t) (w t * z t))) a := by
  have hv := (ht.prodMk hz).continuousAt
  have hne := h.self_of_nhds.ne
  by_cases hl : z a ∈ lat (τ a)
  · have he := hn hl
    have hlat := nearby_lat (τ a)
    rw [← he] at hlat
    refine CP.regAt_of_rep (v := fun t => ![w t*z t *
      (z t^2 * (stdPair (τ t)).weierstrassPExcept 0 (z t) + 1),
      z t^3 * (stdPair (τ t)).derivWeierstrassPExcept 0 (z t) - 2, (w t*z t)^3])
      ?_ ?_
    · refine hol_vec ?_ ?_ ?_
      · exact (hw.mul hz).mul (((hz.pow 2).mul
          (joint_apply (f := fun z => (stdPair z).weierstrassPExcept 0) (by rw [he]; exact X0_joint _) ht hz)).add regAt_const)
      · exact ((hz.pow 3).mul (joint_apply (f := fun z => (stdPair z).derivWeierstrassPExcept 0) (by rw [he]; exact Y0_joint _) ht hz)).sub regAt_const
      · exact (hw.mul hz).pow 3
    · filter_upwards [h,hv.eventually hlat] with t hp hg
      obtain ⟨_,hg,hd⟩ := hg
      obtain rfl := UpperHalfPlane.ext hg
      exact C.rep_zero hp (fun g => (hd g).trans he)
  · refine CP.regAt_of_rep (v := fun t =>
      ![℘[stdPair (τ t)] (z t) / w t^2, ℘'[stdPair (τ t)] (z t) / w t^3, 1])
      ?_ ?_
    · refine hol_vec ?_ ?_ ?_
      · exact (joint_apply (f := fun z => ℘[stdPair z]) (X_joint hl) ht hz).div (hw.pow 2) (pow_ne_zero _ hne)
      · exact (joint_apply (f := fun z => ℘'[stdPair z]) (Y_joint hl) ht hz).div (hw.pow 3) (pow_ne_zero _ hne)
      · exact regAt_const
    · filter_upwards [h,hv.eventually (nearby_off hl)] with t hp hg
      obtain ⟨_,hg,hd⟩ := hg
      obtain rfl := UpperHalfPlane.ext hg
      exact C.rep_scaled hp hd

private lemma arbitrary_emb (h : ∀ᶠ t in 𝓝 a, C.Pattern (b t) (τ t) (w t))
    (ht : HolAt (fun t => (τ t : ℂ)) a) (hw : HolAt w a) (hz : HolAt z a) :
    HolAt (fun t => C.emb.pt (C.e (b t) (w t * z t))) a := by
  by_cases hl : z a ∈ lat (τ a)
  · obtain ⟨r,s,he⟩ := mem_lat.mp hl
    let v t := z t - (r*(τ t:ℂ)+s)
    have hv : HolAt v a := hz.sub ((regAt_const.mul ht).add regAt_const)
    have h0 : v a = 0 := sub_eq_zero.mpr he.symm
    refine (C.joint_emb h ht hw hv (fun _ => h0)).congr ?_
    filter_upwards [h] with t hp
    symm
    apply congrArg C.emb.pt
    rw [C.e_eq, ← mul_sub, hp.mem]
    simp only [v,sub_sub_cancel]
    exact mem_lat.mpr ⟨r,s,rfl⟩
  · exact C.joint_emb h ht hw hz (fun g => (hl g).elim)

lemma hol_e (hb : HolAt b a) (hz : HolAt z a) :
    HolAt (fun t => C.e (b t) (z t)) a := by
  apply (Limits.prod.lift C.space.π C.emb).regAt_pt_comp_iff.mp
  apply Scheme.pt.regAt_prod_iff.mpr
  simp only [← Scheme.pt.pt_comp, Limits.prod.lift_fst,Limits.prod.lift_snd,π_e]
  refine ⟨hb,?_⟩
  obtain ⟨τ,w,ht,hw,h⟩ := C.local_pattern hb
  refine (C.arbitrary_emb h ht hw (hz.div hw h.self_of_nhds.ne)).congr ?_
  filter_upwards [h] with t hp
  rw [mul_div_cancel₀ _ hp.ne]

end Joint

lemma e_hol (b : S.pt ℂ) (z : ℂ) : HolAt (C.e b) z :=
  C.hol_e regAt_const regAt_id

/-! ### Nonsingularity in the vertical direction -/

lemma deriv_x (hz : z ∉ (C.pair b).lattice) :
    HasDerivAt (fun v => (C.e b v).eval C.x) (℘'[C.pair b] z) z :=
  (deriv_X hz).congr_of_eventuallyEq ((off_lat hz).mono fun _ => C.x_e)

lemma deriv_y (hz : z ∉ (C.pair b).lattice) :
    HasDerivAt (fun v => (C.e b v).eval C.y)
      (6 * ℘[C.pair b] z ^ 2 - (C.pair b).g₂ / 2) z :=
  (deriv_Y hz).congr_of_eventuallyEq ((off_lat hz).mono fun _ => C.y_e)

lemma mul_eval_r {R : Type} [CommRing R] [IsLocalRing R]
    {a : C.space.X.pt R} {i : Fin 3} {v : Fin 3 → R}
    (ha : a.support ∈ C.U i) (hv : Rep (C.emb.pt a) v) (j) :
    v i * a.eval (C.r i j) = v j := by
  rw [← a.ev_eq_eval (C.reg_r _ _ _ ha), ← C.normVec_r (range_local.mpr ha)]
  exact hv.mul_normVec (inChart_iff.mpr ha) j

lemma deriv_t_zero (b : S.pt ℂ) :
    HasDerivAt (fun v => (C.e b v).eval C.t) (-1/2) 0 := by
  let T := C.pair b
  let f z := z^2 * T.weierstrassPExcept 0 z + 1
  let g z := z^3 * T.derivWeierstrassPExcept 0 z - 2
  have hf : AnalyticAt ℂ f 0 :=
    ((analyticAt_id.pow 2).mul (T.analyticAt_weierstrassPExcept 0)).add analyticAt_const
  have hg : AnalyticAt ℂ g 0 :=
    ((analyticAt_id.pow 3).mul (T.analyticAt_derivWeierstrassPExcept 0)).sub analyticAt_const
  have hn : g 0 ≠ 0 := by simp [g]
  have hd := (hasDerivAt_id' 0).mul (hf.div hg hn).differentiableAt.hasDerivAt
  have hm : (C.e b 0).support ∈ C.U 1 := by rw [e_zero]; exact (C.inf_chart b).1
  have hu : ∀ᶠ z in 𝓝 0, (C.e b z).support ∈ C.U 1 :=
    (Scheme.pt.continuous_support.continuousAt.comp (C.e_hol b 0).continuousAt)
      ((C.U 1).isOpen.mem_nhds hm)
  have he : (fun v => (C.e b v).eval C.t) =ᶠ[𝓝 0] fun v => v * (f v / g v) := by
    refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_
      (by rw [zero_mul,e_zero]; exact (C.inf_chart b).2.1)
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds, punct_off T 0,
      (hg.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds]
      with z hz hl hne
    have h0 : z ≠ 0 := fun e => hl (e ▸ T.lattice.zero_mem)
    have h : ℘'[T] z * (C.e b z).eval C.t = ℘[T] z :=
      C.mul_eval_r hz (C.rep_e hl) 0
    rw [expand_Y,expand_X] at h
    field_simp at h
    rw [← mul_div_assoc, eq_div_iff hne]
    unfold g f
    linear_combination h
  convert! hd.congr_of_eventuallyEq he using 1
  norm_num [f,g,div_eq_mul_inv]

lemma deriv_t (hz : z ∈ (C.pair b).lattice) :
    HasDerivAt (fun v => (C.e b v).eval C.t) (-1/2) z := by
  refine (HasDerivAt.comp_sub_const (f := fun v => (C.e b v).eval C.t) z z
    (by rw [sub_self]; exact C.deriv_t_zero b)).congr_of_eventuallyEq ?_
  exact .of_forall fun v => congrArg (fun a => a.eval C.t) (C.e_eq.mpr (by simpa))

lemma deriv_ne (b : S.pt ℂ) (z : ℂ) :
    ∃ r : C.space.X.Raw, C.space.X.RegAt (C.e b z).support r ∧
      deriv (fun v => (C.e b v).eval r) z ≠ 0 := by
  by_cases hz : z ∈ (C.pair b).lattice
  · refine ⟨C.t,C.reg_r _ _ _ (by rw [C.e_inf hz]; exact (C.inf_chart b).1),
      by rw [(C.deriv_t hz).deriv]; norm_num⟩
  have hm := C.aff_e.mpr hz
  by_cases h : ℘'[C.pair b] z = 0
  · refine ⟨C.y,C.reg_y _ hm,?_⟩
    rw [(C.deriv_y hz).deriv]
    exact nonsingular (disc_ne (C.pair b)) (by rw [← derivWeierstrassP_sq _ _ hz,h]; norm_num)
  · exact ⟨C.x,C.reg_x _ hm,by rw [(C.deriv_x hz).deriv]; exact h⟩

/-! ### The uniformization as chart -/

lemma iso_scalar {f : ℂ → ℂ} (hf : HolAt f z) (hd : deriv f z ≠ 0) : HolIsoAt f z := by
  refine .of_fderiv_bijective hf ?_
  have e u : fderiv ℂ f z u = u * deriv f z := by
    simp
  exact ⟨fun _ _ h => mul_right_cancel₀ hd (by rw [←e,←e,h]),
    fun v => ⟨v / deriv f z,by rw [e,div_mul_cancel₀ _ hd]⟩⟩

lemma iso_over {A Y : Type} [TopologicalSpace A] [Plots A] [TopologicalSpace Y] [Plots Y]
    [CManifold A]
    {f : A × ℂ → Y} {p : Y → A} {a : A}
    (hf : HolAt f (a,z)) (hp : HolAt p (f (a,z))) (he : ∀ q, p (f q) = q.1)
    (hy : HasDim (f (a,z)) (cdim a + 1))
    {u : Y → ℂ} (hu : HolAt u (f (a,z)))
    (hd : deriv (fun t => u (f (a,t))) z ≠ 0) : HolIsoAt f (a,z) := by
  have hx := (hasDim_cdim a).prod (pureDim_complex z)
  refine .of_immersion_of_hasDim hx hy (.of_injective_dHol_of_hasDim hx hf ?_)
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hz := dHol'_dHol' hp hf rfl (he _) v
  rw [dHol'_congr (.of_forall he) (e' := rfl), dHol'_rfl, hv, map_zero, dHol'_rfl] at hz
  change 0 = Tg.fst v at hz
  have h := Tg.prod_fst_snd v
  rw [← hz,Tg.prod,map_zero,zero_add] at h
  have hi : HolAt (fun t => (a,t)) z := regAt_const.prodMk regAt_id
  have h₂ : Tg.snd v = 0 := by
    have hinj := (iso_scalar (f := fun t => u (f (a,t))) ((hu.comp hf).comp hi) hd).bijective_dHol.1
    have hc : HolAt (fun t => u (f t)) (a,z) := hu.comp hf
    rw [dHol_comp hc hi,dHol_comp hu hf] at hinj
    apply hinj
    rw [map_zero, LinearMap.comp_apply,h,LinearMap.comp_apply,hv,map_zero]
  rwa [h₂,map_zero,eq_comm] at h

variable {T : Scheme.{0}} (π : S ⟶ T) {s : T.pt ℂ}

def anE (q : π.An s × ℂ) : (C.space.π ≫ π).An s :=
  ⟨C.e q.1.val q.2,by rw [Scheme.pt.pt_comp,π_e,q.1.property]⟩

lemma iso_anE [IsLocallyNoetherian S] [Smooth π] (q : π.An s × ℂ) :
    HolIsoAt (C.anE π) q := by
  rcases q with ⟨a,z⟩
  obtain ⟨r,hr,hd⟩ := C.deriv_ne a.val z
  refine iso_over (p := C.space.π.an (π' := π) rfl) (u := fun b => b.val.eval r) ?_
    (C.space.π.regAt_an rfl _) (fun t => Subtype.ext (C.π_e _ _)) ?_
    (Scheme.Hom.regAt_eval hr) hd
  · exact regAt_subtype.mpr (C.hol_e (regAt_subtype_val.comp regAt_fst) regAt_snd)
  · have h := (C.space.π ≫ π).hasDim_an (C.anE π (a,z))
    rw [Scheme.Hom.rdim_comp,rdim,add_comm,← Scheme.pt.support_pt,
      show C.space.π.pt (C.anE π (a,z)).val = a.val from C.π_e _ _,
      ← π.cdim_an a] at h
    exact h

lemma surj_anE (s : T.pt ℂ) : Function.Surjective (C.anE π (s := s)) := by
  intro y
  obtain ⟨z,h⟩ := C.surj_e y.val rfl
  exact ⟨(C.space.π.an rfl y,z),Subtype.ext h⟩

lemma local_log [IsLocallyNoetherian S] [Smooth π] (y : (C.space.π ≫ π).An s) :
    ∃ f, HolAt f y ∧
      ∀ᶠ t in 𝓝 y, C.e (C.space.π.pt t.val) (f t) = t.val := by
  obtain ⟨q,rfl⟩ := C.surj_anE π s y
  obtain ⟨g,hg,_,r⟩ := (C.iso_anE π q).exists_inverse
  refine ⟨_,hg.snd,?_⟩
  filter_upwards [r] with t ht
  have e : C.e (g t).1.val (g t).2 = t.val := congrArg Subtype.val ht
  rw [← e,π_e]

end Cubic
end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
