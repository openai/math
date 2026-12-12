module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Lattice
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Group
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CM
public import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Classification and CM periods

Over the algebraic numbers. Cubic varieties as models. We also
identify the analytic uniformization of the cubics in terms of
exponentiating an algebraic tangent vector; apply to normalization
of CM periods.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory UpperHalfPlane PeriodPair Module
open OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open AGp

namespace Cubic

variable {S : Scheme.{0}} {k : Type} [Field k]

lemma tangent_curve (X : SFT S) {b : S.pt ℂ} {g : ℂ → X.pt b} (h : HolAt g 0)
    {x : X.pt b} (hx : g 0 = x) :
    ∃ v : X.π.Tangent x.val, ∀ f : X.X.Raw, X.X.RegAt x.val.support f →
      HasDerivAt (fun z => (g z).val.eval f) (v.raw f) 0 := by
  subst x
  refine ⟨X.π.tgToTangent (g 0) (holVelocity g 0),fun f hf => ?_⟩
  have hu : HolAt (fun t : X.pt b => t.val.eval f) (g 0) :=
    (Scheme.pt.regAt_eval hf).comp regAt_subtype_val
  rw [Scheme.Hom.tgToTangent_raw _ _ hf, holVelocity_eval h hu]
  exact (hu.comp h).analyticAt.differentiableAt.hasDerivAt

namespace Law

variable [IsLocallyNoetherian S] {C : Cubic S} (d : C.Law)

def coord (b : S.pt k) : d.group.Lie b ≃ₗ[k] k :=
  (Lie.tanEquiv d.group b).trans ((LinearEquiv.ofBijective _
    (C.chart_inf b).bijective_tangentEval).trans (LinearEquiv.funUnique Unit k k))

lemma coord_apply (b : S.pt k) (v : d.group.Lie b) :
    d.coord b v = v.tan.raw C.t := rfl

/-- Tangent vector normalized by dt. -/
def v (b : S.pt k) : d.group.Lie b := (d.coord b).symm (-1 / 2)

lemma coord_v (b : S.pt k) : (d.v b).tan.raw C.t = -1 / 2 :=
  LinearEquiv.apply_symm_apply (d.coord b) _

lemma v_ne [CharZero k] (b : S.pt k) : d.v b ≠ 0 :=
  (d.coord b).symm.map_ne_zero_iff.mpr (by norm_num)

lemma isLine (b : S.pt ℂ) : IsLine (d.unif b) (d.v b) := by
  obtain ⟨t,ht⟩ := tangent_curve C.space (g := C.epi b)
    ((C.e_hol b 0).subtype_mk _) (C.epi_zero b)
  have he := (ht C.t (C.reg_r 1 0 _ (C.inf_chart b).1)).unique (C.deriv_t_zero b)
  have : d.v b = ⟨t⟩ := by
    apply (d.coord b).injective
    rw [d.coord_apply,d.coord_v]
    exact he.symm
  rw [this]
  exact ⟨(isEmbedding_val.continuous_iff.mpr
    (continuous_subtype_val.comp (C.continuous_epi b))).continuousAt,ht⟩

variable [ExpTheory]

lemma exp_v (b : S.pt ℂ) (z : ℂ) : d.group.exp b (z • d.v b) = d.unif b z :=
  (ExpTheory.line (d.isLine b) z).symm

lemma std {b : S.pt ℂ} {τ : ℍ} {w : ℂ} (hw : C.Pattern b τ w) :
    ∃ p : Std d.group b τ, p.e 1 = w • d.v b := by
  let e := (LinearEquiv.smulOfNeZero ℂ ℂ (-1/2) (by norm_num)).trans (d.coord b).symm
  have he (z : ℂ) : e z = z • d.v b := by
    rw [v, ← map_smul, smul_eq_mul,mul_comm]; rfl
  have period (z : ℂ) : e z ∈ d.group.lattice b ↔ z ∈ (C.pair b).lattice := by
    rw [he,AGp.mem_lattice,d.exp_v,d.unif_ker]
  refine ⟨Std.of_pair _ e period hw,?_⟩
  change e (w * 1) = _
  rw [mul_one,he]

end Law

variable (C : Cubic (Sp k))

lemma extend_v (d : C.Law) (b : (Sp k).pt ℂ) :
    d.group.extend b (d.v _) = d.v b := by
  apply (d.coord b).injective
  rw [d.coord_apply,d.coord_apply, d.coord_v, extend_raw,d.coord_v]
  simp [map_ofNat]

def p₀ : k := (Sp.pt (.id k)).eval C.p
def q₀ : k := (Sp.pt (.id k)).eval C.q
def inv : k := invariant C.p₀ C.q₀

lemma eval_as_map {K : Type} [Field K] (b : (Sp k).pt K) (r : (Sp k).Raw) :
    b.eval r = b.toRingHom ((Sp.pt (.id k)).eval r) := by
  rw [← Scheme.pt.eval_map]
  simp

lemma pairJ_eq_map (b : (Sp k).pt ℂ) :
    pairJ (C.pair b) = b.toRingHom C.inv := by
  rw [pairJ,C.pair₂,C.pair₃,eval_as_map b C.p,eval_as_map b C.q]
  simp [inv,invariant,Elliptic.disc,map_ofNat,p₀,q₀]

lemma std_iff [ExpTheory] (d : C.Law) (b : (Sp k).pt ℂ) (τ : ℍ) :
    j τ = b.toRingHom C.inv ↔ Nonempty (Std d.group b τ) := by
  rw [← C.pairJ_eq_map]
  constructor
  · intro h
    obtain ⟨_,hw⟩ := exists_scale_of_j h
    exact ⟨(d.std hw).choose⟩
  · rintro ⟨p⟩
    obtain ⟨τ',h⟩ := surj_j (pairJ (C.pair b))
    obtain ⟨_,hw⟩ := exists_scale_of_j h
    exact (p.same_j (d.std hw).choose).trans h

lemma hasLaw_sp [ExtendContinuous] (b : (Sp k).pt ℂ) : Nonempty C.Law :=
  C.hasLaw (𝟙 _) b.toRingHom

lemma dim (d : C.Law) : d.group.dim = 1 :=
  (d.coord _).finrank_eq.trans (finrank_self _)

lemma connected {C : Cubic S} (b : S.pt ℂ) : ConnectedSpace (C.space.pt b) :=
  (C.epi_surj b).connectedSpace (C.continuous_epi b)

section
variable [CharZero k]

def ofCoeffs (p q : k) (h : Elliptic.disc p q ≠ 0) : Cubic (Sp k) where
  p := Sp.raw p
  q := Sp.raw q
  rp _ _ := Sp.regAt_raw ..
  rq _ _ := Sp.regAt_raw ..
  six x := by
    have h : IsUnit (6 : (Sp k).Raw) := by
      rw [← map_ofNat Sp.raw 6]
      exact (isUnit_iff_ne_zero.mpr (by norm_num)).map _
    exact Pi.isUnit_iff.mp h x
  disc x := by
    have hu := h.isUnit.map Sp.raw
    rw [Elliptic.disc,map_sub,map_pow,map_mul,map_ofNat,map_pow] at hu
    exact Pi.isUnit_iff.mp hu x

lemma ofCoeffs_spec (p q : k) (h) :
    (ofCoeffs p q h).p₀ = p ∧ (ofCoeffs p q h).q₀ = q := by
  simp [p₀,q₀,ofCoeffs,Sp.eval_raw]

lemma exists_inv [IsAlgClosed k] (c : k) : ∃ D : Cubic (Sp k), D.inv = c := by
  obtain ⟨p,q,h,e⟩ := invariant_surj c
  exact ⟨ofCoeffs p q h,by rw [inv,(ofCoeffs_spec ..).1,(ofCoeffs_spec ..).2,e]⟩
end

/-- Local input on geometric connectedness. -/
class GeoConn : Prop where
  conn {S : Scheme} {k : Type} [Field k] (π : S ⟶ Sp k) [IsSFT π] (s : (Sp k).pt ℂ)
    (C : Cubic S) : GeometricallyConnected C.space.π

variable [GeoConn]

lemma av_gen {C : Cubic S} (d : C.Law)
    (π : S ⟶ Sp k) [IsSFT π] (s : (Sp k).pt ℂ) : d.group.AbVar := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  exact ⟨⟨inferInstanceAs (Smooth C.space.π),GeoConn.conn π s C⟩,
    inferInstanceAs (IsProjective C.space.π)⟩

lemma av (d : C.Law) (b : (Sp k).pt ℂ) : d.group.AbVar := av_gen d (𝟙 _) b

lemma curve (C : Cubic (Sp qbar)) (d : C.Law) : EllipticCurve d.group :=
  ⟨C.av d fiber,C.dim d⟩

lemma jInvariant_eq [ExpTheory] (C : Cubic (Sp qbar)) (d : C.Law) :
    jInvariant d.group = C.inv := by
  obtain ⟨τ,hτ⟩ := surj_j C.inv
  have h : j τ = fiber.toRingHom C.inv := by rw [Sp.toRingHom_pt]; exact hτ
  exact ((C.curve d).std_j.mpr ((C.std_iff _ _ _).mp h)).symm.trans hτ

end Cubic

open Cubic

variable [ExpTheory] [GeoConn] [ExtendContinuous]

namespace EllipticCurve

lemma exists_curve {c : ℂ} (hc : c ∈ qbar) :
    ∃ A, EllipticCurve A ∧ jInvariant A = c := by
  obtain ⟨C,h⟩ := Cubic.exists_inv (⟨c,hc⟩ : qbar)
  obtain ⟨d⟩ := C.hasLaw_sp fiber
  exact ⟨_,C.curve d,by rw [C.jInvariant_eq,h]⟩

variable [HomTheory] {A : AGp (Sp qbar)}

lemma alg (ha : EllipticCurve A) : jInvariant A ∈ qbar := by
  obtain ⟨τ,hτ⟩ := surj_j (jInvariant A)
  obtain ⟨p⟩ := ha.std_j.mp hτ
  obtain ⟨C,h⟩ := Cubic.exists_inv (jInvariant A)
  let b₀ := Sp.pt (.id ℂ)
  obtain ⟨d⟩ := C.hasLaw_sp b₀
  let u := Sp.map (algebraMap qbar ℂ)
  have base (b : (Sp ℂ).pt ℂ) (e : u.pt b = fiber) :
      Nonempty (Std (A.baseChange u) b τ) :=
    ⟨p.transfer _ ((A.cart u).symm_d_mem_lattice e)⟩
  obtain ⟨p₀⟩ := base b₀ (by rw [Sp.map_pt,Sp.toRingHom_pt]; rfl)
  obtain ⟨p₁⟩ := (C.std_iff d b₀ τ).mp (by rw [Sp.toRingHom_pt,hτ,h]; rfl)
  obtain ⟨i,_⟩ := p₀.exists_iso (ha.1.baseChange u) (C.av d b₀) p₁
  apply (Fields.fixed_iff_mem _ _).mp
  intro σ
  obtain ⟨pσ⟩ := base (Sp.pt (σ : ℂ →+* ℂ)) (by
    rw [Sp.map_pt,Sp.toRingHom_pt]
    exact congrArg Sp.pt (RingHom.ext fun _ => σ.commutes _))
  have he := (C.std_iff _ _ _).mpr ⟨pσ.transferIso i⟩
  rw [hτ,Sp.toRingHom_pt,h] at he
  exact he.symm

end EllipticCurve

theorem EllipticClassification.assemblyStep [HomTheory] : EllipticClassification where
  period := EllipticCurve.period
  agrees := EllipticCurve.agrees
  alg := EllipticCurve.alg
  exists_curve := EllipticCurve.exists_curve
  iso := EllipticCurve.iso
  independent h := independent_iff h

variable {A : AGp (Sp qbar)} {τ : ℍ}

lemma EllipticCurve.model [HomTheory] (ha : EllipticCurve A) (hτ : j τ = jInvariant A) :
    ∃ (C : Cubic (Sp qbar)) (d : C.Law) (_i : d.group ≅ A) (w : ℂ), C.Pattern fiber τ w := by
  obtain ⟨C,h⟩ := Cubic.exists_inv (⟨_,ha.alg⟩ : qbar)
  obtain ⟨d⟩ := C.hasLaw_sp fiber
  obtain ⟨i⟩ := ((C.curve d).iso ha).mp (by rw [C.jInvariant_eq,h])
  obtain ⟨w,hw⟩ := exists_scale_of_j (L := C.pair fiber) (τ := τ)
    (by rw [C.pairJ_eq_map,hτ,Sp.toRingHom_pt,h]; rfl)
  exact ⟨C,d,i,w,hw⟩

open ModularForm

omit [ExpTheory] [GeoConn] [ExtendContinuous] in
lemma normalized_eq {C : Cubic (Sp qbar)} {w : ℂ} (h : C.Pattern fiber τ w) (p : ℂ) :
    E₄ τ / (p / tatePeriod)^4 = 12 * C.p₀ * (w / p)^4 ∧
    E₆ τ / (p / tatePeriod)^6 = -216 * C.q₀ * (w / p)^6 := by
  have hw := h.ne
  constructor
  · have he : (C.p₀ : ℂ) = (stdPair τ).g₂ / w ^ 4 := by
      rw [← h.g₂,C.pair₂,eval_as_map fiber,Sp.toRingHom_pt]; rfl
    rw [he,std_g₂,div_pow,div_div_eq_mul_div,div_pow, ← mul_div_assoc]
    congr 1; field_simp
  · have he : (C.q₀ : ℂ) = (stdPair τ).g₃ / w ^ 6 := by
      rw [← h.g₃,C.pair₃,eval_as_map fiber,Sp.toRingHom_pt]; rfl
    rw [he,std_g₃,div_pow,div_div_eq_mul_div,div_pow, ← mul_div_assoc]
    congr 1; field_simp

omit [GeoConn] [ExtendContinuous] in
lemma cm_w_div {C : Cubic (Sp qbar)} {w : ℂ} (h : C.Pattern fiber τ w)
    (halg : (τ : ℂ) ∈ qbar) (d : C.Law)
    {v : d.group.ratLie} (hv : v ≠ 0) {p : ℂ}
    (hl : p • d.group.extend fiber v ∈ d.group.lattice fiber) :
    w / p ∈ qbar := by
  obtain ⟨s,e⟩ := d.std h
  obtain ⟨m,n,he⟩ := (s.per_iff _).mp hl
  let c := d.coord _ v
  have hc : (c : ℂ) ≠ 0 := fun e => (d.coord _).map_ne_zero_iff.mpr hv (Subtype.ext e)
  have eq := congrArg (d.coord fiber) he
  rw [e,map_smul,map_smul,map_smul,d.coord_apply,extend_raw,Sp.toRingHom_pt,d.coord_apply,d.coord_v] at eq
  have hw := h.ne
  have : p / w = ((m + n * (τ : ℂ)) * (-1/2)) / c := by
    rw [div_eq_div_iff hw hc]
    calc
      _ = (m + n * (τ : ℂ)) * (w * (-1/2)) := eq
      _ = _ := by ring
  rw [← inv_div,this]
  exact qbar.inv_mem (qbar.div_mem
    (mul_mem (add_mem (intCast_mem ..) (mul_mem (intCast_mem ..) halg))
      (qbar.div_mem (neg_mem (one_mem _)) (ofNat_mem ..))) c.property)

theorem CMNormalization.assemblyStep [HomTheory] : CMNormalization where
  normalize {A} ha hcm v hv p _ hl := by
    obtain ⟨τ,hτ⟩ := ha.period
    have hd := (cm_iff ha hτ).mp hcm
    have halg : (τ : ℂ) ∈ qbar :=
      mem_algebraicClosure_iff.mpr
        ⟨_,Polynomial.ne_zero_of_natDegree_gt (show 0 < _ by rw [hd]; decide),minpoly.aeval ..⟩
    obtain ⟨C,d,i,w,h⟩ := ha.model ((ha.agrees τ).mpr hτ)
    have h' : i.inv.d _ v ≠ 0 := (dEquiv i.symm _).map_ne_zero_iff.mpr hv
    have hw : w / p ∈ qbar := cm_w_div h halg d h' (by
      rw [← d_extend,← map_smul]; exact d_lattice _ _ hl)
    refine ⟨τ,hd,?_⟩
    rw [(normalized_eq h p).1,(normalized_eq h p).2]
    exact ⟨mul_mem (mul_mem (ofNat_mem ..) C.p₀.prop) (pow_mem hw _),
      mul_mem (mul_mem (neg_mem (ofNat_mem ..)) C.q₀.prop) (pow_mem hw _)⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-! ### Jet formulas for non-CM parameters -/

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open AGp Filter Topology

variable {τ : ℍ}

lemma NoFractionalRelations.int_mul
    (h : NoFractionalRelations (fun _ : Unit => τ))
    {z : ℂ} (hz : z ∈ lat τ) (hτ : z * (τ : ℂ) ∈ lat τ) :
    ∃ d : ℤ, z = d := by
  obtain ⟨c,d,rfl⟩ := mem_lat.mp hz
  obtain ⟨a,b,e⟩ := mem_lat.mp hτ
  refine ⟨d,?_⟩
  suffices c = 0 by simp [this]
  by_contra hc
  have := (h () () a b c d (.inl (by exact_mod_cast hc)) (by simpa)).2.2.1
  exact hc (by exact_mod_cast this)

lemma NoFractionalRelations.scale_eq
    (h : NoFractionalRelations (fun _ : Unit => τ))
    {z : ℂ} (hz : LatticeScale (stdPair τ) (stdPair τ) z) :
    z ^ 2 = 1 := by
  have step {a : ℂ} (s : LatticeScale (stdPair τ) (stdPair τ) a) : ∃ d : ℤ, a = d :=
    h.int_mul (by simpa using (s.mem 1).mpr (one_lat τ)) ((s.mem _).mpr (tau_mem τ))
  obtain ⟨d,hd⟩ := step hz
  obtain ⟨e,he⟩ := step hz.inv
  have hu : IsUnit d := isUnit_iff_exists_inv.mpr ⟨e,by
    have : (d : ℂ) * e = 1 := by rw [← hd,← he,mul_inv_cancel₀ hz.ne]
    exact_mod_cast this⟩
  rcases Int.isUnit_iff.mp hu with g|g <;> simp [hd,g]

local notation "ω" => tatePeriod
local notation:max "P" t:max => (g₂ (stdPair t))
local notation:max "Q" t:max => (g₃ (stdPair t))

lemma NoFractionalRelations.nonvanishing
    (h : NoFractionalRelations (fun _ : Unit => τ)) : P τ ≠ 0 ∧ Q τ ≠ 0 := by
  constructor <;> intro zero
  · obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (show 0 < 2 by decide)
    let z := (x - 1) / 2
    have e : z^2 + z + 1 = 0 := by unfold z; linear_combination hx/4
    have z3 : z^3 = 1 := by linear_combination (z-1)*e
    have hz : z ≠ 0 := by intro g; simp [g] at z3
    have z2 := h.scale_eq (z := z) (.of_coeffs hz (by simp [zero])
      (by rw [show 6 = 3*2 by rfl,pow_mul,z3,one_pow,div_one]))
    rw [pow_succ,z2,one_mul] at z3
    rw [z3] at e
    norm_num at e
  · have e := h.scale_eq (z := Complex.I) (.of_coeffs Complex.I_ne_zero
      (by rw [show 4 = 2*2 by rfl,pow_mul,Complex.I_sq]; simp) (by simp [zero]))
    rw [Complex.I_sq] at e
    norm_num at e

lemma dsdisc (τ : ℍ) :
    HasDerivAt (fun t => disc (P (ofComplex t)) (Q (ofComplex t)))
      (-12 * eta τ * disc (P τ) (Q τ) / ω) τ := by
  convert! ((deriv_g₂ τ).pow 3).sub (((deriv_g₃ τ).pow 2).const_mul 27) using 1
  norm_num
  unfold disc d₂ d₃
  ring

lemma dsj (hp : P τ ≠ 0) :
    HasDerivAt (j ∘ ofComplex) (j τ * 18 * Q τ / P τ / ω) τ := by
  simp_rw [Function.comp_def,j_pairJ]
  convert! (((deriv_g₂ τ).pow 3).const_mul 1728).div (dsdisc τ)
    (by simpa using disc_ne (stdPair τ)) using 1
  norm_num
  unfold pairJ invariant d₂
  have := disc_ne (stdPair τ)
  field_simp
  ring

lemma j'_formula (hp : P τ ≠ 0) : j' τ = j τ * 18 * Q τ / P τ / ω :=
  (dsj hp).deriv

lemma dsj' (hp : P τ ≠ 0) (hq : Q τ ≠ 0) :
    HasDerivAt (j' ∘ ofComplex)
      (j' τ * ((12 * Q τ / P τ + P τ ^ 2 / (3 * Q τ) - 2 * eta τ) / ω)) τ := by
  rw [j'_formula hp]
  have hh : P (ofComplex τ) ≠ 0 := by simpa
  convert! (((((dsj hp).mul_const 18).mul (deriv_g₃ τ)).div (deriv_g₂ τ) hh).div_const ω).congr_of_eventuallyEq
    (f₁ := j' ∘ ofComplex)
    (((deriv_g₂ τ).continuousAt.eventually_ne hh).mono fun _ h => j'_formula h) using 1
  norm_num
  unfold d₂ d₃
  field_simp
  ring

lemma j''_formula (hp : P τ ≠ 0) (hq : Q τ ≠ 0) :
    j'' τ = j' τ * ((12 * Q τ / P τ + P τ ^ 2 / (3 * Q τ) - 2 * eta τ) / ω) :=
  (dsj' hp hq).deriv

lemma j_ne (hp : P τ ≠ 0) : j τ ≠ 0 := by
  rw [j_pairJ,pairJ,invariant]
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hp)) (disc_ne _)

lemma j'_ne (hp : P τ ≠ 0) (hq : Q τ ≠ 0) : j' τ ≠ 0 := by
  rw [j'_formula hp]
  exact div_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (j_ne hp) (by norm_num)) hq) hp)
    tatePeriod_ne_zero

lemma noncm_nonvanishing [ExpTheory] [HomTheory]
    {A : AGp (Sp qbar)} (ha : EllipticCurve A) (hn : NonCM A)
    (he : j τ = jInvariant A) : P τ ≠ 0 ∧ Q τ ≠ 0 :=
  ((independent_iff (fun _ => ha) (fun _ : Unit => τ) (fun _ => he)).mp
    ⟨fun _ => ha,fun _ => hn,fun _ _ h => (h rfl).elim⟩).nonvanishing

lemma deriv_normal {w : ℂ} {C : Cubic (Sp qbar)}
    (h : C.Pattern fiber τ w)
    (hp : P τ ≠ 0) (hq : Q τ ≠ 0) :
    ∃ a ∈ qbar, ∃ b ∈ qbar, a ≠ 0 ∧
      j' τ = a * w ^ 2 / ω ∧
      j'' τ = j' τ * ((b * w ^ 2 - 2 * (eta τ / w) * w) / ω) := by
  have hj : j τ ∈ qbar := by
    rw [j_pairJ,(pairJ_eq.mpr ⟨_,h⟩),C.pairJ_eq_map,Sp.toRingHom_pt]
    exact C.inv.prop
  have hp' : P τ / w^4 ∈ qbar := by
    rw [← h.g₂,C.pair₂,Cubic.eval_as_map fiber,Sp.toRingHom_pt]; exact C.p₀.prop
  have hq' : Q τ / w^6 ∈ qbar := by
    rw [← h.g₃,C.pair₃,Cubic.eval_as_map fiber,Sp.toRingHom_pt]; exact C.q₀.prop
  have hw := h.ne
  refine ⟨j τ * 18 * (Q τ / w^6) / (P τ / w^4),?_,
    12 * (Q τ / w^6) / (P τ / w^4) + (P τ / w^4)^2 / (3 * (Q τ / w^6)),?_ ,?_,?_,?_⟩
  · exact div_mem (mul_mem (mul_mem hj (ofNat_mem ..)) hq') hp'
  · exact add_mem (div_mem (mul_mem (ofNat_mem ..) hq') hp')
      (div_mem (pow_mem hp' _) (mul_mem (ofNat_mem ..) hq'))
  · simp [hq,hp,hw,j_ne hp]
  · rw [j'_formula hp]; field_simp
  · rw [j''_formula hp hq]; field_simp

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
