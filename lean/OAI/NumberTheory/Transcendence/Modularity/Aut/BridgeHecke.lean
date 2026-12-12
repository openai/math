module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalAdOp
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeWhittaker
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeExtend
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp


@[expose] public section
noncomputable section

open Nat (Primes)
open UpperHalfPlane CongruenceSubgroup ModularForm Module
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.Modularity
open MixedTate.Modular

namespace GLAd

open GLQr

variable (N : ℕ) [NeZero N]

theorem br_at_center (u : ZHatˣ) (g : K0 N) (e : g.val = z (Ifd.incl u)) :
    br N g = Units.map (ZHat.mod N).toMonoidHom u := by
  -- Same argument as br_centerIncl; here with actual g value in hypotheses.
  let x : K := Subgroup.inclusion (K0_le N) g
  have hx : integral x 1 1 = u.val := by
    funext q; apply Subtype.ext
    rw [coe_integral_apply, show x.val = _ from e]
    simp
  ext; rw [br_val,red_apply]
  exact congrArg (ZHat.mod N) hx

theorem br_at_sl (γ : SL(2,ℤ)) (g : K0 N) (e : g.val = ad (sl γ)) :
    (br N g).val = γ 1 1 := by
  rw [br_val, show (⟨_,K0_le N g.prop⟩ : K) = adSl γ from
    Subtype.ext (e.trans (val_adSl γ).symm),red_adSl_entry]

theorem br_center_lift (b : (ZMod N)ˣ) :
    ∃ u : ZHatˣ, ∃ g : K0 N, g.val = z (Ifd.incl u) ∧ br N g = b := by
  obtain ⟨u,rfl⟩ := surjective_units_mod N b
  exact ⟨u,⟨_, (z_mem_K0 ..).mpr (Ifd.incl_mem u)⟩,rfl,br_at_center N u _ rfl⟩

theorem sl_cancel (g : K0 N) :
    ∃ γ ∈ Gamma0 N, ad (sl γ) * g.val ∈ K1 N ∧ (br N g)⁻¹.val = γ 1 1 := by
  let u := (br N g)⁻¹
  obtain ⟨γ,hγ,e⟩ := diamond_lift u.val u.isUnit
  refine ⟨γ,hγ,?_,e.symm⟩
  let k : K0 N := ⟨_, (ad_sl_mem_K0 ..).mpr hγ⟩
  have h : br N k = (br N g)⁻¹ := Units.ext ((br_at_sl N γ k rfl).trans e)
  apply (mem_K1_br N (k*g)).mpr
  rw [map_mul,h,inv_mul_cancel]

variable {π : Rep ℂ GLAd} {v : π} {N}

omit [NeZero N] in
theorem ρ_level (hv : v ∈ π.Fixed (K1 N)) (g g' : GLAd) (h : g'⁻¹ * g ∈ K1 N) :
    π.ρ g v = π.ρ g' v := by
  rw [← mul_inv_cancel_left g' g,map_mul,End.mul_apply,π.mem_Fixed.mp hv _ h]

theorem ρ_br (hv : v ∈ π.Fixed (K1 N)) (g g' : K0 N) (h : br N g = br N g') :
    π.ρ g.val v = π.ρ g'.val v :=
  ρ_level hv _ _ ((mem_K1_br N (g'⁻¹*g)).mpr (by rw [map_mul,map_inv,h,inv_mul_cancel]))

omit [NeZero N] in
theorem z_level (hv : v ∈ π.Fixed (K1 N)) (x : Ifd) :
    π.ρ (z x) v ∈ π.Fixed (K1 N) := by
  refine π.mem_Fixed.mpr fun g hg => ?_
  rw [← End.mul_apply,← map_mul,← z_comm,map_mul,End.mul_apply,π.mem_Fixed.mp hv _ hg]

theorem K0_level (hv : v ∈ π.Fixed (K1 N)) (g : K0 N) :
    π.ρ g.val v ∈ π.Fixed (K1 N) := by
  obtain ⟨u,g',e,e'⟩ := br_center_lift N (br N g)
  rw [ρ_br hv _ _ e'.symm,e]
  exact z_level hv _

theorem character_exists (hv : v ∈ π.Fixed (K1 N)) (hne : v ≠ 0)
    (h : ∀ x, ∃ c : ℂ, π.ρ (z x) v = c • v) :
    ∃ ε : DirichletCharacter ℂ N, ∀ g : K0 N, π.ρ g.val v = ε (br N g)⁻¹.val • v := by
  have ex (b : (ZMod N)ˣ) : ∃ c : ℂ, ∀ g : K0 N, br N g = b⁻¹ → π.ρ g.val v = c • v := by
    obtain ⟨u,g',e,e'⟩ := br_center_lift N b⁻¹
    obtain ⟨c,hc⟩ := h (Ifd.incl u)
    exact ⟨c, fun g hg => by rw [ρ_br hv _ _ (hg.trans e'.symm),e,hc]⟩
  choose c hc using ex
  let χ : (ZMod N)ˣ →* ℂ :=
    { toFun := c
      map_one' := smul_left_injective ℂ hne (by
        beta_reduce
        rw [← hc _ 1 (by simp),Subgroup.coe_one,map_one,one_smul]; rfl)
      map_mul' := fun a b => smul_left_injective ℂ hne (by
        obtain ⟨g,hg⟩ := surjective_br N a⁻¹
        obtain ⟨g',hg'⟩ := surjective_br N b⁻¹
        beta_reduce
        rw [← hc _ (g'*g) (by rw [map_mul,hg,hg',mul_inv_rev]),
          Subgroup.coe_mul,map_mul,End.mul_apply,hc _ _ hg,map_smul,hc _ _ hg',smul_smul]) }
  refine ⟨MulChar.ofUnitHom χ.toHomUnits, fun g => ?_⟩
  rw [MulChar.ofUnitHom_coe]
  exact hc (br N g)⁻¹ g (by simp)

end GLAd

namespace A
open GLAd GLQr

section
variable {m N : ℕ} [NeZero N] {v : rep (m+2)}

-- Convenient definitional level shorthand.
abbrev fix (k N : ℕ) := (rep k).Fixed (K1 N)

theorem character_iff (hv : v ∈ fix _ N) (ε : DirichletCharacter ℂ N) :
    Weight.HasCharacter m (v.val 1) ε ↔
      ∀ g : K0 N, (rep _).ρ g.val v = ε (br N g)⁻¹.val • v := by
  constructor
  · intro h g
    obtain ⟨γ,hγ,e,e'⟩ := sl_cancel N g
    apply fixed_ext (K0_level hv g) ((fix _ N).smul_mem _ hv)
    rw [val_ρ,one_mul,e']
    change v.val g.val = ε _ • v.val 1
    rw [← h γ hγ,show Weight.wt m = ((m+2:ℕ):ℤ) from rfl,val_sl,mul_one]
    exact val_fixed v hv (by rwa [map_inv,map_inv,inv_inv])
  · intro h γ hγ
    let k : K0 N := ⟨_,(ad_sl_mem_K0 ..).mpr hγ⟩
    have hg := h k⁻¹
    rw [map_inv,inv_inv,br_at_sl N γ k rfl,Subgroup.coe_inv] at hg
    rw [show Weight.wt m = ((m+2:ℕ):ℤ) from rfl,val_sl,mul_one,map_inv,map_inv]
    change v.val k.val⁻¹ = (ε (γ 1 1) • v).val 1
    rw [← hg,val_ρ,one_mul]

theorem center_action (hv : v ∈ fix _ N)
    {ε : DirichletCharacter ℂ N} (he : Weight.HasCharacter m (v.val 1) ε) (x : Ifd) :
    (rep _).ρ (z x) v =
      ((Ifd.abs x)⁻¹.val : ℂ)^m • ε (ZHat.mod N (Ifd.unit x)⁻¹.val) • v := by
  let u := Ifd.unit x
  let g : K0 N := ⟨_,(z_mem_K0 ..).mpr (Ifd.incl_mem u)⟩
  have hz := (character_iff hv _).mp he g
  rw [br_at_center N u g rfl,← map_inv] at hz
  have e : z x = g.val * z (Ifd.rat (Ifd.abs x)⁻¹) := by
    change _ = z (Ifd.incl (Ifd.unit x)) * _
    rw [Ifd.incl_unit,← map_mul,map_inv,mul_inv_cancel_right]
  rw [e,map_mul,End.mul_apply,center,map_smul,hz,
    show ((m+2:ℕ):ℤ)-2 = m from by omega,zpow_natCast]
  rfl

theorem S_eq (hv : v ∈ fix _ N)
    {ε : DirichletCharacter ℂ N} (he : Weight.HasCharacter m (v.val 1) ε)
    (q : Primes) (h : ¬ q.val ∣ N) :
    opS (rep _) q v = ((q:ℂ)^m * ε q.val) • v := by
  rw [opS_def,← z_single,center_action hv he,Ifd.abs_single,GLq.ordq_πq,
    Ifd.mod_unit_prime_inv h]
  simp [smul_smul]

end

section Coeff

variable {k N : ℕ}

/-- Fourier coefficient at identity, rational frequency. -/
def c (r : ℚ) : rep k →ₗ[ℂ] ℂ := Q r ∘ₗ ev k 1

theorem c_def (r : ℚ) (v : rep k) : c r v = Q r (v.val 1) := rfl
theorem c_zero (v : rep k) : c 0 v = 0 := Q_zero_global ((form v).isGlobal 1)

theorem c_of (v : rep k) (f : CuspForm (Gamma1 N) (k:ℤ)) (h : v.val 1 = f) (t : ℕ) :
    c t v = coeff f t := by rw [c_def,h]; exact Q_gamma1 f t

theorem c_W (r : ℚˣ) (hr : 0 < r.val) (v : rep k) :
    c r.val v = r.val * W k ((rep k).ρ (a (Ifd.rat r)) v) := by
  rw [c_def,Q_unit _ _ _ hr,mul_one]

theorem c_a (v : rep k) (r : ℚ) (hr : 0 ≤ r) (x : ℚˣ) (hx : 0 < x.val) :
    c r ((rep k).ρ (a (Ifd.rat x)) v) = (x.val:ℂ)⁻¹ * c (x.val*r) v := by
  obtain rfl|hr := eq_or_lt_of_le hr
  · rw [mul_zero,c_zero,c_zero,mul_zero]
  obtain ⟨u,rfl⟩ := isUnit_iff_ne_zero.mpr hr.ne'
  rw [c_W _ hr,mul_comm x.val,← Units.val_mul,c_W _ (mul_pos hr hx),
    ← End.mul_apply,map_mul,map_mul,map_mul,Units.val_mul,Rat.cast_mul]
  have : (x.val:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  field_simp

theorem c_n (v : rep k) (t : ℕ) (x : Af) (hx : x ∈ Af.O) :
    c t ((rep k).ρ (n x) v) = c t v := by
  obtain rfl|ht := Nat.eq_zero_or_pos t
  · rw [Nat.cast_zero,c_zero,c_zero]
  let r := Units.mk0 (t:ℚ) (by positivity)
  have hr : 0 < r.val := by change 0 < (t:ℚ); exact_mod_cast ht
  have eo : Ifd.val (Ifd.rat r) ∈ Af.O := by
    rw [Ifd.val_rat_eq]
    change Af.rat (t:ℚ) ∈ Af.O
    rw [map_natCast]; exact natCast_mem Af.O t
  change c r.val _ = c r.val _
  rw [c_W _ hr,c_W _ hr,← End.mul_apply,← map_mul,a_n,map_mul,End.mul_apply,
    W_n _ Af.ψ Af.lc_ψ.continuous (fun y => by rw [Af.ψ_rat];simp),
    (Af.ψ_one _).mpr (Af.O.mul_mem eo hx),one_mul]

variable {v : rep k}

theorem c_U (hv : v ∈ fix k N) (q : Primes) (t : ℕ) :
    c t (opU (rep k) q v) = c (q.val * t : ℕ) v := by
  rw [opU_def,LinearMap.sum_apply,map_sum]
  have hq : 0 < (GLq.prime q).val := by rw [GLq.prime_val]; exact_mod_cast q.prop.pos
  rw [Finset.sum_congr (g := fun _ => (q:ℂ)⁻¹ * c (q.val * t : ℕ) v) rfl]
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_inv_cancel_left₀ (by exact_mod_cast q.prop.ne_zero)]
  · intro j _
    rw [map_mul,← n_single,map_mul,End.mul_apply,c_n,ρ_level hv _ _ (a_prime N q),
      c_a _ _ (by positivity) _ hq, GLq.prime_val,Rat.cast_natCast,Nat.cast_mul]
    exact (Af.single_mem_O ..).mpr (GLq.norm_nat ..)

theorem c_T' (hv : v ∈ fix k N) (q : Primes) (t : ℕ) :
    c t (opT (rep k) q v) = c (q.val * t : ℕ) v +
      (q:ℂ) * c (t/q : ℚ) (opS (rep k) q v) := by
  let u := GLq.πq q
  have d_eq : GLq.d q u = (GLq.a q u)⁻¹ * GLq.z q u := by rw [← G2.a_d,inv_mul_cancel_left]
  have h : (a (Ifd.rat (GLq.prime q)⁻¹))⁻¹ * (single q (GLq.a q u))⁻¹ ∈ K1 N := by
    have h' := (K1 N).inv_mem (a_prime N q)
    rwa [← a_single,← map_inv,← map_inv,← map_mul, mul_comm,map_mul,mul_inv_rev,a_single] at h'
  rw [opT_def,LinearMap.add_apply,map_add,c_U hv,d_eq,map_mul,map_inv,map_mul,End.mul_apply,
    ← opS_def,ρ_level (opS_mem q hv) _ _ h,c_a _ _ (by positivity)]
  · rw [Units.val_inv_eq_inv_val,GLq.prime_val,Rat.cast_inv,Rat.cast_natCast,inv_inv,
      ← div_eq_inv_mul]
  · rw [Units.val_inv_eq_inv_val,GLq.prime_val,inv_pos]; exact_mod_cast q.prop.pos

variable [NeZero N]

theorem c_support (hv : v ∈ fix k N) {r : ℚ} (h : c r v ≠ 0) :
    ∃ t : ℕ, r = t := by
  obtain ⟨t,rfl⟩ := (width_gamma1 (((form v).isGlobal 1).bundle (one_inv v hv))).support h
  exact ⟨t, by simp⟩

theorem c_T (hv : v ∈ fix k N) (q : Primes) (t : ℕ) :
    c t (opT (rep k) q v) = c (q.val * t : ℕ) v +
      (q:ℂ) * (if q.val ∣ t then c (t/q.val : ℕ) (opS (rep k) q v) else 0) := by
  have hq : (q:ℚ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  rw [c_T' hv]
  congr 2
  split
  · next h => rw [Nat.cast_div h hq]
  · next h =>
    by_contra e
    obtain ⟨n,hn⟩ := c_support (opS_mem q hv) e
    rw [div_eq_iff hq,mul_comm] at hn
    exact h ⟨n,by exact_mod_cast hn⟩

theorem c_ext {w : rep k} (hv : v ∈ fix k N) (hw : w ∈ fix k N)
    (he : ∀ t : ℕ, c t v = c t w) : v = w := by
  apply fixed_ext hv hw
  apply (regular v _).ext (regular w _)
  intro r
  by_cases h : ∃ t : ℕ, r = t
  · obtain ⟨t,rfl⟩ := h; exact he t
  exact (not_ne_iff.mp (mt (c_support hv) h)).trans
    (not_ne_iff.mp (mt (c_support hw) h)).symm

end Coeff

/-- T away from the level, U at level primes. -/
def op (k N : ℕ) (q : Primes) : End ℂ (rep k) :=
  if q.val ∣ N then opU (rep k) q else opT (rep k) q

theorem op_mem (k N : ℕ) (q : Primes) : op k N q ∈ localAlg (rep k) q := by
  rw [op]; split
  · exact local_opU ..
  · exact local_opT ..

theorem op_level [GLq.Hecke] {k N : ℕ} [NeZero N] (q : Primes)
    {v : rep k} (hv : v ∈ fix k N) : op k N q v ∈ fix k N := by
  rw [op]; split
  · next h =>
    have hp : 0 < N.factorization q := by
      change 1 ≤ _
      rwa [← q.prop.pow_dvd_iff_le_factorization (NeZero.ne _),pow_one]
    exact (level_opU _ q hp).global (fun _ => (single_mem_K1 ..).mpr)
      (fun g hg => (mem_K1 ..).mp hg q) hv
  · next h =>
    exact opT_mem (K1_le N) (fun g hg => Kp_le_K1 N (single_mem_Kp_of_ndvd h g hg)) hv

theorem c_op {m N : ℕ} [NeZero N] {v : rep (m+2)} (hv : v ∈ fix _ N)
    {ε : DirichletCharacter ℂ N} (he : Weight.HasCharacter m (v.val 1) ε)
    (q : Primes) (t : ℕ) :
    c t (op _ N q v) = c (q.val * t : ℕ) v +
      (q:ℂ)^(m+1) * ε q.val * (if q.val ∣ t then c (t/q.val : ℕ) v else 0) := by
  rw [op]; split
  · next h =>
    rw [c_U hv,MulChar.map_nonunit,mul_zero,zero_mul,add_zero]
    rwa [ZMod.isUnit_iff_coprime,q.prop.coprime_iff_not_dvd,not_not]
  · next h =>
    rw [c_T hv,S_eq hv he q h,map_smul,smul_eq_mul,pow_succ']
    split
    · simp only [mul_assoc]
    · rw [mul_zero,mul_zero]

variable {m : ℕ} (f : NF m)

theorem vec_spec : f.vec ∈ fix _ f.level ∧ f.vec.val 1 = f :=
  Classical.epsilon_spec (classical_exists (k := m+2) f.form)

theorem vec_fixed : f.vec ∈ fix _ f.level := (vec_spec f).1

theorem vec_one : f.vec.val 1 = f := (vec_spec f).2

theorem c_vec (t : ℕ) : c t f.vec = f.a t := c_of _ f.form (vec_one f) _

theorem W_vec : W _ f.vec = 1 := by
  change c 1 f.vec = _
  rw [← Nat.cast_one,c_vec,f.a_one]

theorem vec_char : Weight.HasCharacter m (f.vec.val 1) f.eps := by rw [vec_one]; exact f.diamond

theorem vec_K0 (g : K0 f.level) :
    ∃ γ ∈ Gamma0 f.level, ad (sl γ) * g.val ∈ K1 f.level ∧
      (rep _).ρ g.val f.vec = f.eps (γ 1 1) • f.vec := by
  obtain ⟨γ,hγ,h,h'⟩ := sl_cancel _ g
  exact ⟨γ,hγ,h,by rw [(character_iff (vec_fixed f) _).mp (vec_char f), h']⟩

theorem vec_S (q : Primes) (h : f.Good q) :
    opS (rep _) q f.vec = f.S q • f.vec :=
  S_eq (vec_fixed f) (vec_char f) q h

variable [GLq.Hecke]

theorem op_vec (q : Primes) : op _ f.level q f.vec = f.a q • f.vec := by
  apply c_ext (op_level q (vec_fixed f)) ((fix _ _).smul_mem _ (vec_fixed f))
  intro t
  rw [c_op (vec_fixed f) (vec_char f),map_smul,smul_eq_mul,c_vec,c_vec,c_vec]
  exact (f.prime_coeff q.prop t).symm

theorem vec_T (q : Primes) (h : f.Good q) :
    opT (rep _) q f.vec = f.T q • f.vec := by
  have e := op_vec f q
  rw [op,ite_eq_right h] at e
  exact e

theorem vec_U (q : Primes) (h : ¬ f.Good q) :
    opU (rep _) q f.vec = f.a q • f.vec := by
  have e := op_vec f q
  rwa [op,ite_eq_left (not_not.mp h)] at e

end A
end OAI.NumberTheory.Transcendence.Modularity
