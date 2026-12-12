module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GFinite
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.SL

/-!
# Integral matrices and reduction

* `GLAd.integral`: K is isomorphic to GL₂ over ZHat.
* Reduction mod N is surjective with kernel Kp. The tester `mod_eq`
  expresses the CRT components without explicit CRT casts.
* `GLQr.ad_mem_Kp` etc. identify rational intersections with the
  usual subgroups in the modular group, using `SL₂` reduction.
* Compatibility with degeneracy.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Modularity

noncomputable section

open Matrix Matrix.GeneralLinearGroup
open Filter Topology
open scoped MatrixGroups

namespace GLAd

def comp (q : Nat.Primes) : K →* GLq.K q :=
  ((R.eval _ q).comp K.subtype).codRestrict _ (fun x => by
    rw [MonoidHom.comp_apply, R.eval_apply]
    exact (mem_K _).mp x.property q)

@[simp] theorem val_comp (q x) : (comp q x).val = x.val q := by
  exact R.eval_apply ..

private def intHom : K →* GL (Fin 2) ZHat := MonoidHom.toHomUnits {
  toFun x := Matrix.of fun i j q => GLq.integral q (comp q x) i j
  map_one' := by
    ext i j q
    rw [Matrix.of_apply,map_one,map_one]
    simp [Matrix.one_apply]
    split <;> rfl
  map_mul' x y := by
    ext i j q
    rw [Matrix.of_apply,map_mul,map_mul]
    simp [mul_apply,Fin.sum_univ_two] }

@[simp] private theorem intHom_apply (x i j q) :
    intHom x i j q = GLq.integral q (comp q x) i j := by rfl

private theorem coe_intHom (x i j) (q : Nat.Primes) : (intHom x i j q : ℚ_[q]) = x.val q i j := by
  rw [intHom_apply,GLq.coe_integral_apply,val_comp]

def integral : K ≃* GL (Fin 2) ZHat := MulEquiv.ofBijective intHom (by
  constructor
  · intro x y h
    apply Subtype.ext; apply RestrictedProduct.ext; intro q
    ext i j
    rw [← coe_intHom,← coe_intHom,h]
  · intro A
    let y (q : Nat.Primes) : GLq.K q :=
      (GLq.integral q).symm (GeneralLinearGroup.map (ZHat.proj q) A)
    let x : GLAd := ⟨fun q => (y q).val,.of_forall fun q => (y q).property⟩
    let b : K := ⟨x,(mem_K _).mpr fun q => (y q).property⟩
    refine ⟨b, ?_⟩
    ext i j q : 3
    have e : comp q b = y q := Subtype.ext (val_comp ..)
    rw [intHom_apply,e]; dsimp only [y]; rw [MulEquiv.apply_symm_apply,GeneralLinearGroup.map_apply]
    rfl)

theorem integral_apply (x i j q) :
    integral x i j q = GLq.integral q (comp q x) i j := by rfl

@[simp] theorem coe_integral_apply (x i j) (q : Nat.Primes) :
    (integral x i j q : ℚ_[q]) = x.val q i j := coe_intHom ..

@[simp] theorem integral_symm_apply (A q i j) :
    (integral.symm A).val q i j = A i j q := by
  rw [← coe_integral_apply, MulEquiv.apply_symm_apply]

@[fun_prop] theorem continuous_comp (q) : Continuous (comp q) :=
  ((R.continuous_eval _ q).comp continuous_subtype_val).subtype_mk _

@[fun_prop] theorem continuous_integral : Continuous integral := by
  rw [Units.continuous_iff]
  have h : Continuous (fun x => (integral x).val) := by
    refine continuous_matrix fun i j => continuous_pi fun q => ?_
    simp only [integral_apply]
    fun_prop
  exact ⟨h, by simp only [← map_inv]; exact h.comp continuous_inv⟩

@[fun_prop] theorem continuous_integral_symm : Continuous integral.symm := by
  apply (continuous_integral.isClosedEmbedding integral.injective).isInducing.continuous_iff.mpr
  simp only [Function.comp_def,MulEquiv.apply_symm_apply]; exact continuous_id

variable (N : ℕ) [NeZero N]

def red : K →* GL (Fin 2) (ZMod N) :=
  (GeneralLinearGroup.map (ZHat.mod N)).comp integral.toMonoidHom

theorem red_apply (x i j) :
    red N x i j = ZHat.mod N (integral x i j) := by rfl

@[fun_prop] theorem continuous_red : Continuous (red N) :=
  (ZHat.continuous_mod N).generalLinearGroup_map.comp continuous_integral

theorem mod_eq (x y : ZHat) :
    ZHat.mod N x = ZHat.mod N y ↔
    ∀ q : Nat.Primes, ‖(x q : ℚ_[q]) - y q‖ ≤ GLq.r q ^ N.factorization q := by
  rw [ZHat.mod_eq,ZHat.dvd_iff]
  refine forall_congr' fun q => ?_
  rw [Pi.natCast_apply,Pi.sub_apply, ← PadicInt.coe_sub,
    ← GLq.norm_nat_eq _ (NeZero.ne N)]
  have hn : (N : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  constructor
  · rintro ⟨u,hu⟩
    rw [hu,PadicInt.coe_mul,PadicInt.coe_natCast,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) u.property
  · intro h
    refine ⟨⟨_,show ‖((x q - y q : ℤ_[q]) : ℚ_[q]) / N‖ ≤ 1 by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hn)).mpr h⟩,
      Subtype.ext ?_⟩
    erw [PadicInt.coe_mul,PadicInt.coe_natCast]
    exact (mul_div_cancel₀ _ hn).symm

theorem red_entry_eq (x y : K) (i j) :
    red N x i j = red N y i j ↔ ∀ q,
      GLq.red q (N.factorization q) (comp q x) i j =
      GLq.red q (N.factorization q) (comp q y) i j := by
  simp only [red_apply,mod_eq,coe_integral_apply,GLq.red_entry_eq,val_comp]

theorem red_eq (x y : K) :
    red N x = red N y ↔ ∀ q,
      GLq.red q (N.factorization q) (comp q x) =
      GLq.red q (N.factorization q) (comp q y) := by
  simp only [Units.ext_iff, ← Matrix.ext_iff, red_entry_eq]
  exact ⟨fun h q i j => h i j q,fun h i j q => h q i j⟩

theorem mem_Kp_red (x : K) : x.val ∈ Kp N ↔ red N x = 1 := by
  rw [mem_Kp,← map_one (red N),red_eq]
  exact forall_congr' fun q => by rw [map_one,map_one,← GLq.mem_Kp_red,val_comp]

theorem mem_K0_red (x : K) : x.val ∈ K0 N ↔ red N x 1 0 = 0 := by
  have h := red_entry_eq N x 1 1 0
  simp only [map_one,Units.val_one,one_apply_ne (by decide : (1:Fin 2) ≠ 0)] at h
  simp only [mem_K0,h,← GLq.mem_K0_red,val_comp]

theorem mem_K1_red (x : K) :
    x.val ∈ K1 N ↔ red N x 1 0 = 0 ∧ red N x 1 1 = 1 := by
  have h := and_congr (red_entry_eq N x 1 1 0) (red_entry_eq N x 1 1 1)
  simp only [map_one,Units.val_one,one_apply_ne (by decide : (1:Fin 2) ≠ 0),
    one_apply_eq, ← forall_and] at h
  simp only [mem_K1,h,← GLq.mem_K1_red,val_comp]

/-- Bottom-right residue. -/
def br : K0 N →* (ZMod N)ˣ :=
  (G2.br _).comp (((red N).comp (Subgroup.inclusion (K0_le N))).codRestrict _
    (fun x => (G2.mem_B ..).mpr ((mem_K0_red N (Subgroup.inclusion (K0_le N) x)).mp x.property)))

theorem br_val (x) :
    (br N x).val = red N ⟨x.val,K0_le _ x.property⟩ 1 1 :=
  G2.val_br _ _

theorem mem_K1_br (x : K0 N) : x.val ∈ K1 N ↔ br N x = 1 := by
  rw [Units.ext_iff,br_val,Units.val_one]
  exact (mem_K1_red N (Subgroup.inclusion (K0_le N) x)).trans
    (and_iff_right ((mem_K0_red ..).mp x.property))

def centerIncl : ZHatˣ →* K0 N :=
  (z.comp Ifd.incl).codRestrict _ (fun x => (z_mem_K0 ..).mpr (Ifd.incl_mem x))

theorem br_centerIncl (x) :
    br N (centerIncl N x) = Units.map (ZHat.mod N).toMonoidHom x := by
  let g : K := Subgroup.inclusion (K0_le N) (centerIncl N x)
  have hg : integral g 1 1 = x.val := by
    funext q; apply Subtype.ext
    rw [coe_integral_apply]
    change z _ q 1 1 = _
    simp
  ext
  rw [br_val,red_apply]
  exact congrArg _ hg

theorem surjective_units_mod :
    Function.Surjective (Units.map (ZHat.mod N).toMonoidHom) := by
  classical
  intro u
  obtain ⟨x,hx⟩ := ZHat.surjective_mod N u.val
  obtain ⟨y,hy⟩ := ZHat.surjective_mod N u⁻¹.val
  obtain ⟨t,ht⟩ := (ZHat.mod_eq N 1 (x*y)).mp (by rw [map_one,map_mul,hx,hy,Units.mul_inv])
  let z : ZHat := fun q => if IsUnit (x q) then x q else 1
  have hz : IsUnit z := Pi.isUnit_iff.mpr fun q => by
    dsimp only [z]
    split
    · assumption
    · exact isUnit_one
  refine ⟨hz.unit,Units.ext (show ZHat.mod N z = u.val from ?_)⟩
  rw [← hx,ZHat.mod_eq,ZHat.dvd_iff]
  intro q
  rw [Pi.sub_apply]
  dsimp only [z]
  split
  · rw [sub_self]; exact dvd_zero _
  · rename_i h
    have e : ((N : ZHat) * t + x*y) q = 1 := by rw [← ht,sub_add_cancel]; rfl
    rw [Pi.add_apply,Pi.mul_apply,Pi.mul_apply] at e
    have := IsLocalRing.isUnit_or_isUnit_of_add_one e
    rw [IsUnit.mul_iff,IsUnit.mul_iff] at this
    exact (this.resolve_right (fun h' => h h'.1)).1.dvd

theorem surjective_br : Function.Surjective (br N) :=
  fun x => by
    obtain ⟨y,rfl⟩ := surjective_units_mod N x
    exact ⟨_,br_centerIncl N y⟩

end GLAd

namespace GLQr

open GLAd CongruenceSubgroup

def adSl : SL(2,ℤ) →* K := (ad.comp sl).codRestrict K ad_sl_mem

theorem val_adSl (x) : (adSl x).val = ad (sl x) := by rfl

variable (N : ℕ) [NeZero N]

theorem red_adSl_entry (x i j) : red N (adSl x) i j = x i j := by
  rw [red_apply,← map_intCast (ZHat.mod N)]
  apply congrArg
  funext q
  apply Subtype.ext
  rw [coe_integral_apply,val_adSl,sl_ad_entry,Pi.intCast_apply,PadicInt.coe_intCast]

theorem red_adSl (x) :
    red N (adSl x) = SpecialLinearGroup.toGL
      (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) x) :=
  Units.ext <| Matrix.ext fun i j => red_adSl_entry N x i j

theorem ad_sl_mem_Kp (x) : ad (sl x) ∈ Kp N ↔ x ∈ Gamma N := by
  rw [← val_adSl,mem_Kp_red,red_adSl,Gamma_mem',
    map_eq_one_iff _ SpecialLinearGroup.toGL_injective]

theorem ad_sl_mem_K0 (x) : ad (sl x) ∈ K0 N ↔ x ∈ Gamma0 N := by
  rw [← val_adSl,mem_K0_red,red_adSl_entry,Gamma0_mem]

theorem ad_sl_mem_K1 (x) : ad (sl x) ∈ K1 N ↔ x ∈ Gamma1 N := by
  rw [← val_adSl,mem_K1_red,red_adSl_entry,red_adSl_entry,Gamma1_mem]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨?_,h2,h1⟩
    have h := x.property; rw [det_fin_two] at h
    simpa [h1,h2] using congrArg (Int.cast : ℤ → ZMod N) h
  · exact fun h => ⟨h.2.2,h.2.1⟩

theorem ad_mem_Kp (g) : ad g ∈ Kp N ↔ ∃ x ∈ Gamma N, sl x = g := by
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := (ad_mem_K g).mp (Kp_le N h)
    exact ⟨x,(ad_sl_mem_Kp ..).mp h,rfl⟩
  · rintro ⟨x,h,rfl⟩; exact (ad_sl_mem_Kp ..).mpr h

theorem ad_mem_K0 (g) : ad g ∈ K0 N ↔ ∃ x ∈ Gamma0 N, sl x = g := by
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := (ad_mem_K g).mp (K0_le N h)
    exact ⟨x,(ad_sl_mem_K0 ..).mp h,rfl⟩
  · rintro ⟨x,h,rfl⟩; exact (ad_sl_mem_K0 ..).mpr h

theorem ad_mem_K1 (g) : ad g ∈ K1 N ↔ ∃ x ∈ Gamma1 N, sl x = g := by
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := (ad_mem_K g).mp (K1_le N h)
    exact ⟨x,(ad_sl_mem_K1 ..).mp h,rfl⟩
  · rintro ⟨x,h,rfl⟩; exact (ad_sl_mem_K1 ..).mpr h

theorem ex_red_adSl (y : GL (Fin 2) (ZMod N)) (hy : y.det = 1) :
    ∃ x, red N (adSl x) = y := by
  have : y ∈ Set.range SpecialLinearGroup.toGL := by
    change y ∈ SpecialLinearGroup.toGL.range
    rw [SpecialLinearGroup.range_toGL_eq_ker_det]
    exact hy
  obtain ⟨g,rfl⟩ := this
  obtain ⟨x,rfl⟩ := MixedTate.Elliptic.SL2_surjective_mod N g
  exact ⟨_,red_adSl N x⟩

end GLQr

namespace GLAd

variable (N : ℕ) [NeZero N]

theorem det_red (x) :
    (red N x).det = Units.map (ZHat.mod N).toMonoidHom (integral x).det :=
  GeneralLinearGroup.map_det _ _

theorem det_eq (x : K) : det x = Ifd.incl (integral x).det := by
  apply RestrictedProduct.ext; intro q
  apply Units.ext
  rw [det_apply,Ifd.val_incl_apply,val_det_apply,val_det_apply]
  simp [det_fin_two]

theorem surjective_red : Function.Surjective (red N) := by
  intro g
  obtain ⟨u,hu⟩ := surjective_units_mod N g.det
  let y := integral.symm (G2.a _ u)
  have d : (red N y).det = g.det := by simpa [det_red,y]
  obtain ⟨z,hz⟩ := GLQr.ex_red_adSl N (g * (red N y)⁻¹)
    (by rw [map_mul,map_inv,d,mul_inv_cancel])
  exact ⟨GLQr.adSl z * y,by rw [map_mul,hz,inv_mul_cancel_right]⟩

end GLAd

namespace GLq

theorem degeneracy (q : Nat.Primes) (m n j : ℕ) (h : m + j ≤ n)
    (u : ℚ_[q]ˣ) (hu : ‖u.val‖ = r q ^ j)
    (g : GLq q) (hg : g ∈ K1 q n) :
    (d q u)⁻¹ * g * d q u ∈ K1 q m := by
  have e : ((d q u)⁻¹ * g * d q u).val =
      !![g 0 0, g 0 1 * u.val; u.val⁻¹ * g 1 0,g 1 1] := by
    rw [← map_inv,Units.val_mul,Units.val_mul,G2.val_d,G2.val_d]
    conv_lhs => rw [eta_fin_two g.val]
    simp
    rw [mul_comm _ (g 1 1),mul_assoc,inv_mul_cancel₀ u.ne_zero,mul_one]
  rw [mem_K1,mem_K] at hg ⊢
  have h10 : ‖u.val⁻¹ * g 1 0‖ ≤ r q ^ m := by
    rw [norm_mul,norm_inv,hu,inv_mul_le_iff₀ (pow_pos (r_pos q) _),mul_comm,
      ← pow_add]
    exact hg.2.1.trans (r_antitone q h)
  have h01 : ‖g 0 1 * u.val‖ ≤ 1 := by
    rw [norm_mul,hu]
    exact (mul_le_of_le_one_left (pow_nonneg (r_pos q).le _) (hg.1.1 ..)).trans (r_pow_le ..)
  rw [map_mul,map_mul,map_inv,mul_comm _ g.det,mul_assoc g.det,inv_mul_cancel,mul_one,e]
  exact ⟨⟨(by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hg.1.1 0 0
    · exact h01
    · exact h10.trans (r_pow_le ..)
    · exact hg.1.1 1 1),hg.1.2⟩,h10,hg.2.2.trans (r_antitone q (by omega))⟩

end GLq

namespace GLAd

/-- Compatibility of K1 levels with degeneracy maps. -/
theorem degeneracy {M D N : ℕ} [NeZero N] (h : M * D ∣ N) {u : ℚˣ}
    (hu : u.val = D) (g : GLAd) (hg : g ∈ K1 N) :
    (d (Ifd.rat u))⁻¹ * g * d (Ifd.rat u) ∈ K1 M := by
  rw [mem_K1] at hg ⊢
  intro q
  have hmd := ne_zero_of_dvd_ne_zero (NeZero.ne N) h
  have ⟨hm,hd⟩ := mul_ne_zero_iff.mp hmd
  have he := ((Nat.factorization_le_iff_dvd hmd (NeZero.ne N)).mpr h) q.val
  rw [Nat.factorization_mul hm hd,Finsupp.add_apply] at he
  rw [RestrictedProduct.mul_apply,RestrictedProduct.mul_apply,
    RestrictedProduct.inv_apply,d_apply]
  apply GLq.degeneracy _ _ _ _ he _ _ _ (hg q)
  rw [Ifd.val_rat,hu,Rat.cast_natCast,GLq.norm_nat_eq _ hd]
