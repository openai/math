module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupLie
public import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTopology
import OAI.NumberTheory.Transcendence.MumfordTate.G.EtStable

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms

open Groups MixedTate.Modular.Weight Matrix Arith.Local Filter
open scoped ComplexConjugate


variable {J : Joint} {f g : Form}
open Topology

def toBot : GQ →* GK ⊥ :=
  (MonoidHom.id _).codRestrict _ (by simp)

lemma continuous_toBot : Continuous toBot :=
  continuous_id.subtype_mk _

def goodF (P : Nat.Primes → GQ → Prop) : Prop := ForFrob fun p σ => P p σ.val

namespace goodF
variable {P Q : Nat.Primes → GQ → Prop}

lemma and (h : goodF P) (k : goodF Q) : goodF (fun p σ => P p σ ∧ Q p σ) := by
  unfold goodF ForFrob at *
  filter_upwards [h,k] with p u v i σ hf using ⟨u i σ hf, v i σ hf⟩

lemma mono (h : goodF P) (k : ∀ p σ, P p σ → Q p σ) : goodF Q := by
  unfold goodF ForFrob at *
  filter_upwards [h] with p u i σ hf using k _ _ (u i σ hf)

lemma of_prime {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) :
    goodF (fun p _ => P p) := h.mono (fun _ hp _ _ _ => hp)

lemma prime {P : Nat.Primes → Prop} (h : goodF (fun p _ => P p)) :
    ∀ᶠ p in cofinite, P p := by
  unfold goodF ForFrob at h
  filter_upwards [h] with p hp
  let i : qbar →+* PadicAlgCl p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨σ,hσ⟩ := exists_geoFrobK ⊥ i
  exact hp i σ hσ

lemma all [FrobeniusDensity] {P : GQ → Prop}
    (h : goodF (fun _ σ => P σ)) (cl : IsClosed {σ | P σ}) (σ : GQ) : P σ := by
  refine closure_minimal ?_ (cl.preimage continuous_subtype_val)
    (FrobeniusDensity.dense ⊥ _ h (toBot σ))
  rintro _ ⟨_,hp,i,_,hf⟩
  exact hp i _ hf

end goodF

namespace Joint
variable (J) (ℓ : Nat.Primes)

def gal : GQ →* J.G := (J.rho ℓ).comp toBot

lemma continuous_gal : @Continuous _ _ _ (zariski _) (J.gal ℓ) :=
  letI := zariski J.G
  letI := zariski (GL J.idx ℂ)
  zInducing_subtype_val.isInducing.continuous_iff.mpr
    ((J.cmp.etale.continuous_rho ℓ).comp continuous_toBot)

lemma extend {P : J.G → Prop} (cl : ZClosed {x | P x})
    (h : ∀ σ, P (J.gal ℓ σ)) (x : J.G) : P x := by
  obtain ⟨y,hy,e⟩ := J.cmp.etale.etGroup_subset
    (J.X.zClosed_group.image_val cl)
    (fun σ => ⟨_, h σ.val, rfl⟩)
    (show x.val ∈ J.X.etGroup ℓ from (J.cmp.etGroup_eq ℓ).ge x.property)
  exact (Subtype.ext e : y = x) ▸ hy

lemma extend_frob [FrobeniusDensity] {P : J.G → Prop}
    (cl : ZClosed {x | P x}) (h : goodF (fun _ σ => P (J.gal ℓ σ))) :
    ∀ x, P x :=
  letI := zariski J.G
  J.extend ℓ cl (h.all (cl.isClosed.preimage (J.continuous_gal ℓ)))

lemma closed_locally {r : GQ → ℂ} (lc : IsLocallyConstant r)
    {P : ℂ → J.G → Prop} (cl : ∀ z, ZClosed {x | P z x}) :
    IsClosed {σ | P (r σ) (J.gal ℓ σ)} := by
  let := zariski J.G
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ h
  refine ⟨_, ?_, (lc {r σ}).inter
    (((cl (r σ)).isClosed.preimage (J.continuous_gal ℓ)).isOpen_compl), rfl, h⟩
  rintro τ ⟨e,hτ⟩ h'
  apply hτ
  change P (r σ) _
  rwa [← (e : r τ = r σ)]

end Joint

variable {N : ℕ} {K : IntermediateField ℚ qbar}

def gc (χ : DirichletCharacter ℂ N) : GQ →* ℂ where
  toFun σ := χ (modCyc N σ)
  map_one' := by rw [map_one,Units.val_one,map_one]
  map_mul' _ _ := by rw [map_mul,Units.val_mul,map_mul]

lemma gc_lc (χ : DirichletCharacter ℂ N) : IsLocallyConstant (gc χ) :=
  (isLocallyConstant_modCyc N).comp (fun a => χ a.val)

lemma gc_cyc (χ : DirichletCharacter ℂ N) {σ} (h : σ ∈ cycHat.ker) :
    gc χ σ = 1 := by
  change χ _ = _
  rw [MonoidHom.mem_ker.mp (ker_cycHat_le_modCyc N h),Units.val_one,map_one]

section
variable [NeZero N] {χ : DirichletCharacter ℂ N}

lemma gc_one : (∀ σ, gc χ σ = 1) ↔ χ = 1 := by
  rw [MulChar.ext_iff, (modCyc_surjective N).forall]
  simp [gc]

lemma cutsOut : CutsOut χ K ↔ K.fixingSubgroup = (gc χ).ker := by
  constructor
  · intro h
    ext σ
    exact (h σ _ (fun _ => modCyc_spec σ)).symm
  · intro e σ a h
    have r := isPrimitiveRoot_tateRoot N
    rw [← (modCyc_eq_iff r σ a).mpr (h _ r.pow_eq_one), e]; rfl

lemma gc_good (χ : DirichletCharacter ℂ N) :
    goodF (fun p σ => gc χ σ = (χ p.val)⁻¹) := by
  unfold goodF ForFrob
  filter_upwards [good N] with p hp i σ h
  rw [← resCard_bot i, ← h.modCyc_inv hp]
  change _ = (gc χ _)⁻¹
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul,mul_inv_cancel,map_one])
end

lemma finite_pow (φ : GQ →* ℂ) (op : IsOpen (φ.ker : Set GQ)) :
    ∃ n : ℕ, 0 < n ∧ ∀ σ, φ σ ^ n = 1 := by
  have := φ.ker.quotient_finite_of_isOpen op
  exact ⟨φ.ker.index, Nat.card_pos, fun σ => by rw [← map_pow]; exact φ.ker.pow_index_mem σ⟩

lemma kw [KWTwo] (φ : GQ →* ℂ) (op : IsOpen (φ.ker : Set GQ))
    (sq : ∀ σ ∈ cycHat.ker, φ σ ^ 2 = 1) :
    ∃ (N : ℕ) (_ : NeZero N) (χ : DirichletCharacter ℂ N), gc χ = φ := by
  obtain ⟨n,hn,h⟩ := finite_pow φ op
  obtain ⟨k,m,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  let ψ : GQ →* ℂ := φ^m
  obtain ⟨r,_,hr⟩ := KWTwo.kernel ψ.ker
    (Subgroup.isOpen_mono (fun σ hσ => MonoidHom.mem_ker.mpr (by
      rw [show ψ σ = _ from MonoidHom.pow_apply .., MonoidHom.mem_ker.mp hσ, one_pow])) op)
    (fun x y => MonoidHom.mem_ker.mpr (by
      rw [mul_assoc, map_mul, map_mul, map_mul, mul_mul_mul_comm,
        ← map_mul, ← map_mul, mul_inv_cancel, mul_inv_cancel, map_one, mul_one]))
    k (fun σ => MonoidHom.mem_ker.mpr (by
      rw [show ψ _ = _ from MonoidHom.pow_apply .., map_pow, ← pow_mul, h]))
  have sub : cycHat.ker ≤ φ.ker := by
    intro σ hσ
    have e := MonoidHom.mem_ker.mp (hr (ker_cycHat_le_modCyc r hσ))
    obtain ⟨l,hl⟩ := odd
    rw [show ψ _ = _ from MonoidHom.pow_apply .., hl, pow_succ, pow_mul, sq _ hσ,
      one_pow, one_mul] at e
    exact e
  obtain ⟨N,nz,k⟩ := (ker_cycHat_le_iff op).mp sub
  have : NeZero N := ⟨nz⟩
  let t := (modCyc N).liftOfSurjective (modCyc_surjective N)
    ⟨φ.toHomUnits, fun _ h => Units.ext (k h)⟩
  refine ⟨N,this,MulChar.ofUnitHom t, DFunLike.ext _ _ fun σ => ?_⟩
  change MulChar.ofUnitHom t _ = _
  rw [MulChar.ofUnitHom_coe]
  simp [t]

namespace Pack
variable (R : Pack J f) (S : Pack J g)

lemma gal_good (ℓ : Nat.Primes) :
    goodF (fun p σ =>
      (R.a (J.gal ℓ σ)).trace = conj (f.a p) ∧
      (R.a (J.gal ℓ σ)).det = (f.eps p.val)⁻¹ * (p.val : ℂ)^f.w) := R.frob ℓ

lemma trace_good (ℓ : Nat.Primes) :
    goodF (fun p σ => (R.a (J.gal ℓ σ)).trace = conj (f.a p)) :=
  goodF.mono (R.gal_good ℓ) (fun _ _ => And.left)

lemma det_good (ℓ : Nat.Primes) :
    goodF (fun p σ => (R.a (J.gal ℓ σ)).det = gc f.eps σ * (p.val : ℂ)^f.w) :=
  goodF.mono (goodF.and (R.gal_good ℓ) (gc_good _))
    (fun _ _ h => by rw [h.2]; exact h.1.2)

variable [FrobeniusDensity]

lemma trace_external {P : G2} (E : External J f P) :
    ∀ x, (R.a x).trace = (E.a x).trace := by
  obtain ⟨ℓ,h⟩ := E.frob
  have k : goodF (fun p σ => (E.a (J.gal ℓ σ)).trace = conj (f.a p)) := h
  exact J.extend_frob ℓ (R.reg_trace.zClosed_eq E.reg_trace)
    (((R.trace_good ℓ).and k).mono fun _ _ h => h.1.trans h.2.symm)

/-- Trace identity with twisting character. -/
def Trace (ℓ : Nat.Primes) (φ : GQ →* ℂ) : Prop :=
  ∀ σ, (S.a (J.gal ℓ σ)).trace = φ σ * (R.a (J.gal ℓ σ)).trace

lemma twist_iff [NeZero N] (ℓ : Nat.Primes) (χ : DirichletCharacter ℂ N) :
    TwistBy f g χ ↔ R.Trace S ℓ (gc χ) := by
  have k := ((R.trace_good ℓ).and (S.trace_good ℓ)).and (gc_good χ)
  constructor
  · intro h
    apply goodF.all
    · refine (k.and (goodF.of_prime h.conj_a)).mono ?_
      rintro p σ ⟨⟨⟨r,s⟩,c⟩,e⟩
      rwa [r,s,c]
    · exact J.closed_locally ℓ (gc_lc χ)
        (P := fun z x => (S.a x).trace = z * (R.a x).trace) fun _ =>
        S.reg_trace.zClosed_eq (regular_const.mul R.reg_trace)
  · intro h
    apply twistBy_of_conj_a
    refine goodF.prime (k.mono ?_)
    rintro p σ ⟨⟨r,s⟩,c⟩
    rw [← r,← s,← c,h σ]

def twoPrime : Nat.Primes := ⟨2,Nat.prime_two⟩

lemma e_eq (t : Twist f g) : R.e = S.e := by
  obtain ⟨N,nz,χ,h⟩ := t
  obtain ⟨n,hn,ex⟩ := finite_pow (gc χ) (gc_lc χ {1})
  have tr := (R.twist_iff S twoPrime χ).mp h
  exact R.powered S hn <| J.extend twoPrime
    ((R.reg_trace.pow n).zClosed_eq (S.reg_trace.pow n)) (fun σ => by rw [tr σ, mul_pow, ex, one_mul])

namespace Trace
variable {R S} {ℓ : Nat.Primes} {φ : GQ →* ℂ}

omit [FrobeniusDensity] in
lemma det (h : R.Trace S ℓ φ) (σ : GQ) :
    (S.a (J.gal ℓ σ)).det = φ σ ^ 2 * (R.a (J.gal ℓ σ)).det := by
  have det (a : Mat) : a.det = (a.trace^2 - (a^2).trace)/2 := by
    simp [sq,trace_fin_two,mul_apply,Fin.sum_univ_two,det_fin_two]; ring
  rw [det,det,h σ,← map_pow,← map_pow,h (σ^2),map_pow,map_pow,map_pow,mul_pow]
  ring

omit [FrobeniusDensity] in
lemma ratio_good (h : R.Trace S ℓ φ) (w : f.w = g.w) :
    goodF (fun _ σ => gc g.eps σ = φ σ ^ 2 * gc f.eps σ) :=
  ((R.det_good ℓ).and (S.det_good ℓ)).mono (fun p σ e =>
    mul_right_cancel₀ (pow_ne_zero f.w (Nat.cast_ne_zero.mpr p.prop.ne_zero))
      (by rw [mul_assoc, ← e.1, w, ← e.2, h.det]))

end Trace

lemma twists [NeZero N] (χ : DirichletCharacter ℂ N)
    (t : TwistBy f g χ) :
    -- include both R and S
    (R.e = S.e) ∧ f.n = g.n ∧
    ∀ᶠ p : Nat.Primes in cofinite, g.eps p.val = χ p.val ^ 2 * f.eps p.val := by
  have e := R.e_eq S t.twist
  have w := R.eq_w S e
  have h := ((R.twist_iff S twoPrime χ).mp t).ratio_good w
  refine ⟨e,Nat.succ.inj w,goodF.prime
    ((h.and ((gc_good χ).and ((gc_good f.eps).and (gc_good g.eps)))).mono ?_)⟩
  rintro p σ ⟨k,a,b,c⟩
  rwa [a,b,c,inv_pow,← mul_inv,_root_.inv_inj] at k

lemma twist_of_eq [KWTwo] (T : TateRep J) (hr : ¬ R.Mono) (e : R.e = S.e) :
    Twist f g := by
  obtain ⟨φ,reg,tr⟩ := R.character S T hr e
  let ψ := φ.comp (J.gal twoPrime)
  have h : R.Trace S twoPrime ψ := fun σ => tr _
  let r (σ : GQ) := gc g.eps σ / gc f.eps σ
  have lc : IsLocallyConstant r := (gc_lc g.eps).div (gc_lc f.eps)
  have sq : ∀ σ, ψ σ ^ 2 = r σ := by
    apply goodF.all
    · exact (h.ratio_good (R.eq_w S e)).mono fun _ σ a =>
        (div_eq_of_eq_mul ((gc f.eps).toHomUnits σ).ne_zero a).symm
    · exact J.closed_locally twoPrime lc (P := fun z x => φ x ^ 2 = z)
        (fun _ => (reg.pow 2).zClosed_eq regular_const)
  have op : IsOpen (ψ.ker : Set GQ) := by
    let := zariski J.G
    have cl : IsClosed {σ | ψ σ = -1} :=
      (reg.zClosed_eq regular_const).isClosed.preimage (J.continuous_gal _)
    convert! (lc {1}).inter cl.isOpen_compl using 1
    ext σ
    change ψ σ = 1 ↔ r σ = 1 ∧ ψ σ ≠ -1
    rw [← sq,sq_eq_one_iff]
    exact ⟨fun e => ⟨.inl e,e ▸ (by norm_num : (1:ℂ) ≠ -1)⟩, fun h => h.1.resolve_right h.2⟩
  obtain ⟨N,nz,χ,hχ⟩ := kw ψ op fun σ hσ => by
    rw [sq]
    dsimp only [r]
    rw [gc_cyc _ hσ,gc_cyc _ hσ,div_one]
  exact ((R.twist_iff S twoPrime χ).mpr (hχ.symm ▸ h)).twist

end Pack

namespace Pack.Trace
variable {R : Pack J f} {ℓ : Nat.Primes} {φ : GQ →* ℂ}

lemma self_sq (h : R.Trace R ℓ φ) (σ : GQ) : φ σ ^ 2 = 1 :=
  mul_right_cancel₀ (R.det_ne _) ((h.det σ).symm.trans (one_mul _).symm)

lemma anti (h : R.Trace R ℓ φ) {σ : GQ} (ne : φ σ ≠ 1) :
    Anti (R.a (J.gal ℓ σ)) := by
  let y := J.gal ℓ σ
  have tr (τ : GQ) (t : (R.a (J.gal ℓ τ)).trace ≠ 0) : φ τ = 1 :=
    mul_right_cancel₀ t ((h τ).symm.trans (one_mul _).symm)
  have prod : ∀ x, (R.a x).trace * (R.a (x*y)).trace = 0 := by
    refine J.extend ℓ
      ((R.reg_trace.mul (R.reg_trace.comp' (regular_id.mul regular_const))).zClosed_eq regular_const)
      (fun τ => ?_)
    dsimp only [y]
    rw [← map_mul]
    by_contra nz
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
    have e := tr _ b
    rw [map_mul,tr _ a,one_mul] at e
    exact ne e
  refine R.anti_of_two _ (not_not.mp (mt (tr σ) ne)) ?_
  rw [← map_mul]
  exact (mul_eq_zero.mp (prod _)).resolve_left R.trace_ht_ne

lemma self (h : R.Trace R ℓ φ) (non : ∃ σ, φ σ ≠ 1) :
    R.Mono ∧ ∀ σ, R.sign (J.gal ℓ σ) = φ σ := by
  have d (σ : GQ) (e : φ σ = 1) : Diag (R.a (J.gal ℓ σ)) := by
    obtain ⟨τ,n⟩ := non
    have n' : φ (τ⁻¹ * σ) ≠ 1 := fun z => n (by
      rw [← mul_one (φ τ), ← z, ← map_mul,mul_inv_cancel_left,e,z])
    rw [← mul_inv_cancel_left τ σ,map_mul,map_mul]
    exact (h.anti n).mul (h.anti n')
  constructor
  · exact J.extend ℓ (R.closed_diag.union R.closed_anti) fun σ =>
      (em (φ σ = 1)).imp (d σ) h.anti
  intro σ
  by_cases e : φ σ = 1
  · rw [R.diag_iff.mp (d σ e),e]
  rw [R.sign_anti (h.anti e),(sq_eq_one_iff.mp (h.self_sq σ)).resolve_left e]

end Pack.Trace

namespace Pack

variable (R : Pack J f)

def sgn (σ : GQ) : ℂ := R.sign (J.gal twoPrime σ)

namespace Mono
variable {R}

def char (m : R.Mono) : GQ →* ℂ where
  toFun := R.sgn
  map_one' := by rw [sgn,map_one,R.sign_one]
  map_mul' _ _ := by unfold sgn; rw [map_mul,m.sign_mul]

def fld (m : R.Mono) := IntermediateField.fixedField m.char.ker

lemma char_j (m : R.Mono) (σ : GalC) : m.char (galCRes σ) = R.sign (J.j σ) :=
  (m.sign_j _ _).symm

lemma char_kappa (m : R.Mono) : m.char (galCRes kappa) ≠ 1 := by
  rw [m.char_j,R.sign_c]; norm_num

lemma char_ker (m : R.Mono) : IsOpen (m.char.ker : Set GQ) := by
  let := zariski J.G
  have e : (m.char.ker : Set GQ) = J.gal twoPrime ⁻¹' {x | Diag (R.a x)} :=
    Set.ext (fun _ => R.diag_iff.symm)
  rw [e]
  exact m.open_diag.isOpen.preimage (J.continuous_gal _)

lemma fixed (m : R.Mono) : m.fld.fixingSubgroup = m.char.ker :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨_,m.char.ker.isClosed_of_isOpen m.char_ker⟩

lemma char_sq (m : R.Mono) (σ) : m.char σ ^ 2 = 1 := R.sign_sq _

lemma imaginary (m : R.Mono) : Imaginary m.fld := by
  constructor
  · rw [m.fld.finrank_eq_fixingSubgroup_index,m.fixed,Subgroup.index_eq_two_iff]
    refine ⟨galCRes kappa, fun σ => ?_⟩
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,map_mul,m.char_j,R.sign_c]
    rcases sq_eq_one_iff.mp (m.char_sq σ) with e|e <;> rw [e] <;> norm_num
  · have h := (show galCRes kappa ∉ m.fld.fixingSubgroup by rw [m.fixed]; exact m.char_kappa)
    rw [IntermediateField.mem_fixingSubgroup_iff] at h
    push Not at h
    obtain ⟨z,zK,ne⟩ := h
    exact ⟨z,zK,fun e => ne (Subtype.ext ((galCRes_coe ..).trans e))⟩

lemma trace (m : R.Mono) : R.Trace R twoPrime m.char := by
  intro σ
  rcases m (J.gal twoPrime σ) with d|a
  · rw [show m.char σ = 1 from R.diag_iff.mp d, one_mul]
  · rw [a.trace,mul_zero]

lemma cmBy [FrobeniusDensity] [KWTwo] (m : R.Mono) : CMBy f m.fld := by
  obtain ⟨N,nz,χ,e⟩ := kw m.char m.char_ker (fun _ _ => m.char_sq _)
  refine ⟨N,nz,χ,?_,(R.twist_iff R twoPrime χ).mpr (by rw [e]; exact m.trace),
    cutsOut.mpr (by rw [e,m.fixed])⟩
  rw [Ne,← gc_one,e]
  exact not_forall.mpr ⟨_,m.char_kappa⟩

lemma fld_eq {S : Pack J g} (m : R.Mono) (n : S.Mono)
    (h : R.sign = S.sign) : m.fld = n.fld := by
  unfold fld
  rw [show m.char = n.char from DFunLike.ext _ _ (fun _ => congrFun h _)]

lemma jump_eq {S : Pack J g} (m : R.Mono) (n : S.Mono)
    (h : m.fld = n.fld) (σ : GalC) : R.sign (J.j σ) = S.sign (J.j σ) := by
  rw [← m.char_j,← n.char_j]
  have e : m.char (galCRes σ) = 1 ↔ n.char (galCRes σ) = 1 := by
    rw [← MonoidHom.mem_ker,← MonoidHom.mem_ker,← m.fixed,← n.fixed,h]
  by_cases a : m.char (galCRes σ) = 1
  · rw [a,e.mp a]
  · rw [(sq_eq_one_iff.mp (m.char_sq _)).resolve_left a,
      (sq_eq_one_iff.mp (n.char_sq _)).resolve_left (mt e.mpr a)]

end Mono

variable [FrobeniusDensity]

lemma self_twist [NeZero N] (χ : DirichletCharacter ℂ N) (t : TwistBy f f χ) (ne : χ ≠ 1) :
    χ ^ 2 = 1 ∧ ∃ m : R.Mono, CutsOut χ m.fld := by
  have h := (R.twist_iff R twoPrime χ).mp t
  obtain ⟨m,s⟩ := h.self (not_forall.mp (mt gc_one.mp ne))
  refine ⟨gc_one.mp (fun σ => ?_), m, cutsOut.mpr ?_⟩
  · exact (χ.pow_apply' (by decide : 2 ≠ 0) _).trans (h.self_sq σ)
  · rw [m.fixed, show m.char = gc χ from DFunLike.ext _ _ s]

lemma of_cmBy (h : CMBy f K) : ∃ m : R.Mono, K = m.fld := by
  obtain ⟨N,nz,χ,ne,t,k⟩ := h
  obtain ⟨-,m,k'⟩ := R.self_twist χ t ne
  refine ⟨m, ?_⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup K, cutsOut.mp k,
    ← cutsOut.mp k', InfiniteGalois.fixedField_fixingSubgroup]

include R in
lemma imaginary (h : CMBy f K) : Imaginary K := by
  obtain ⟨m,rfl⟩ := R.of_cmBy h
  exact m.imaginary

include R in
lemma unique : {K | CMBy f K}.Subsingleton := by
  intro _ h _ k
  obtain ⟨_,rfl⟩ := R.of_cmBy h
  obtain ⟨_,rfl⟩ := R.of_cmBy k
  rfl

lemma cm_iff [KWTwo] : CM f ↔ R.Mono :=
  ⟨fun ⟨_,h⟩ => (R.of_cmBy h).choose, fun m => m.cmBy.cm⟩

end Pack

/-! ### Exact rank -/

namespace Rank

variable {ι : Type}
variable {F : ι → Form} {P : ι → G2}

def full (T : TateRep J) (E : ∀ i, External J (F i) (P i)) :
    J.Lie →ₗ[ℂ] ℂ × (ι → Mat) :=
  T.lam.prod (LinearMap.pi fun i => (E i).L)

/-- One representative per field. -/
def FieldReps (F : ι → Form) (r : fields F → ι) : Prop :=
  ∀ k, CMBy (F (r k)) k.val

/-- One representative per non-CM class. -/
def ClassReps (F : ι → Form) (r : classes F → ι) : Prop :=
  ∀ c, ¬CM (F (r c)) ∧ c.val = twistClass (F (r c))

lemma reps (F : ι → Form) : (∃ r, FieldReps F r) ∧ (∃ r, ClassReps F r) :=
  by
    have m (k : fields F) : ∃ i, CMBy (F i) k.val := k.property
    have n (c : classes F) : ∃ i, ¬CM (F i) ∧ c.val = twistClass (F i) := c.property
    exact ⟨Classical.skolem.mp m, Classical.skolem.mp n⟩

def select {I : Type} (R : ∀ i, Pack J (F i)) (r : I → ι) (k : I) : Single J :=
  ⟨_,R (r k)⟩

variable [FrobeniusDensity]
variable (T : TateRep J) (R : ∀ i, Pack J (F i)) (E : ∀ i, External J (F i) (P i))

lemma full_zero (X : J.Lie) :
    full T E X = 0 ↔ T.lam X = 0 ∧ ∀ i, (R i).L X = 0 := by
  change (T.lam X, fun i => (E i).L X) = (0,0) ↔ _
  simp only [Prod.mk.injEq,funext_iff,Pi.zero_apply,
    fun i => (R i).ker_eq _ ((R i).trace_external (E i)) X]

variable {r : fields F → ι} {s : classes F → ι}

lemma FieldReps.forM (h : FieldReps F r) : ForM (select R r) where
  mono k := ((R _).of_cmBy (h k)).choose
  inj := by
    intro k l e
    obtain ⟨m,a⟩ := (R _).of_cmBy (h k)
    obtain ⟨n,b⟩ := (R _).of_cmBy (h l)
    exact Subtype.ext (a.trans ((m.fld_eq n e).trans b.symm))

lemma FieldReps.zero (h : FieldReps F r) (X : J.Lie) (l : T.lam X = 0)
    (u : ∀ k, (R (r k)).L X = 0)
    {i} (cm : CM (F i)) : (R i).L X = 0 := by
  obtain ⟨K,km⟩ := cm
  let k : fields F := ⟨K, i, km⟩
  obtain ⟨m,a⟩ := (R i).of_cmBy km
  obtain ⟨n,b⟩ := (R _).of_cmBy (h k)
  have e := m.match_e n (m.jump_eq n (a.symm.trans b)) T X
  rw [((R _).L_zero T l |>.mp (u k)).1,mul_zero] at e
  exact ((R i).L_zero T l).mpr
    ⟨(mul_eq_zero.mp e).resolve_left (F _).w_ne,m.b_zero X,m.d_zero X⟩

variable [KWTwo]

lemma ClassReps.non (h : ClassReps F s) (c) : ¬ (R (s c)).Mono :=
  mt (R _).cm_iff.mpr (h c).1

include T in
lemma ClassReps.forN (h : ClassReps F s) : ForN (select R s) where
  non := h.non R
  inj := by
    intro i j e
    refine Subtype.ext ((h i).2.trans (Eq.trans ?_ (h j).2.symm))
    exact twistClass_eq.mpr ((R (s i)).twist_of_eq (R (s j)) T (h.non R i) e)

include T in
lemma ClassReps.zero (h : ClassReps F s) (X : J.Lie)
    (u : ∀ c, (R (s c)).L X = 0)
    {i} (nc : ¬CM (F i)) : (R i).L X = 0 := by
  let c : classes F := ⟨twistClass (F i), i, nc, rfl⟩
  have e := (R (s c)).e_eq (R i) (twistClass_eq.mp (h c).2.symm)
  exact (R (s c)).L_zero_of_eq (R i) T (h.non R c) e (u c)

lemma record_ker (m : FieldReps F r) (n : ClassReps F s) :
    (full T E).ker = (record T (select R r) (select R s)).ker := by
  ext X
  rw [LinearMap.mem_ker, LinearMap.mem_ker, full_zero T R,
    record_zero _ _ (m.forM R)]
  constructor
  · exact fun ⟨l,u⟩ => ⟨l,fun _ => u _,fun _ => u _⟩
  · rintro ⟨l,a,b⟩
    exact ⟨l, fun i => (em (CM (F i))).elim (m.zero T R X l a) (n.zero T R X b)⟩

include R in
lemma full_rank [Finite ι] :
    Module.finrank ℂ (full T E).range = 1 + 3 * Nat.card (classes F) + Nat.card (fields F) := by
  obtain ⟨⟨r,m⟩,⟨s,n⟩⟩ := reps F
  have := (finite_classes F).to_subtype
  have := (finite_fields (fun i => (R i).unique)).to_subtype
  rw [← (full T E).quotKerEquivRange.finrank_eq, record_ker T R E m n,
    (record ..).quotKerEquivRange.finrank_eq]
  exact record_rank T (m.forM R) (n.forN T R)

end Rank

/-- Velocity identities to finish. -/
structure VelocityBridge : Prop where
  degree {J : Joint} (T : TateRep J)
    {ι : Type} [Finite ι] {F : ι → Form} {P : ι → G2}
    (E : ∀ i, External J (F i) (P i)) :
    degree P = Module.finrank ℂ (Rank.full T E).range
  det {J : Joint} (T : TateRep J) {f : Form} {P : G2} (E : External J f P) :
    (∀ X, (E.L X).trace = -(f.w * T.lam X)) → tpi ^ f.w * P.val.det ∈ qbar

theorem VelocityBridge.analysis [KWTwo] [FrobeniusDensity]
    (v : VelocityBridge) : JointAnalysis := by
  intro J T ι _ F P R E
  constructor
  · rw [v.degree T E, Rank.full_rank T R]; push_cast; rfl
  · intro i
    apply v.det T (E i)
    intro X
    rw [← (R i).trace_L T X, ← (R i).L_trace, ← (E i).L_trace]
    exact (X.eval_congr ((R i).trace_external (E i))).symm
  · intro i j M _ χ t
    exact ((R i).twists (R j) χ t).2
  · intro i M _ χ t ne
    obtain ⟨sq,m,k⟩ := (R i).self_twist χ t ne
    exact ⟨sq, m.fld, k⟩
  · exact fun i => (R i).imaginary
  · exact fun i => (R i).unique

end OAI.NumberTheory.Transcendence.MumfordTate.CForms
