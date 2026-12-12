module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CScaled
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CAngle

/-!
# Adelic calculations: index, principal levels and components
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Matrix hiding mul_inv_rev
variable {g : GLAd} {m n : Lvl} {γ : GLQr}

@[simp] lemma localMat_integral (k : GLAd.K) (q) :
    localMat q (GLAd.integral k).val = (k.val q).val := by
  ext; rw [localMat_apply, GLAd.coe_integral_apply]

lemma WholeAd.mat_K (k : GLAd.K) (hk : WholeAd k.val) :
    hk.mat = (GLAd.integral k).val := by apply localMat_ext; simp

lemma map_integral (m : ℕ) [NeZero m] (k : GLAd.K) :
    (GLAd.integral k).val.map (ZHat.mod m) = (GLAd.red m k).val :=
  Matrix.ext fun _ _ => (GLAd.red_apply ..).symm

lemma Col.mod_integral (m : ℕ) [NeZero m] (k : GLAd.K) (x) :
    mod m ((GLAd.integral k).val *ᵥ x) = (GLAd.red m k).val *ᵥ mod m x := by
  rw [mod_mulVec, map_integral]

lemma Scaled.left_K (k : GLAd.K) (hk : Scaled m n k.val) :
    hk.left = (n.val / m.val) • (GLAd.integral k).val := by
  rw [hk.left_of_whole (wholeAd_K k.property), WholeAd.mat_K k]

lemma Scaled.right_K (k : GLAd.K) (hk : Scaled m n k.val) :
    hk.right = (GLAd.integral k)⁻¹.val := by
  rw [← map_inv]; exact WholeAd.mat_K k⁻¹ _

lemma angle_K (m : ℕ) [NeZero m] (k : GLAd.K) :
    angle m k.val = (GLAd.red m k).det := by
  rw [GLAd.det_red]
  apply Units.ext
  rw [val_angle, GLAd.det_eq, Ifd.unit_incl]
  rfl

lemma angle_Kp (hg : g ∈ K m) : angle m.val g = 1 := by
  let k : GLAd.K := ⟨g,GLAd.Kp_le _ hg⟩
  change angle _ k.val = _
  rw [angle_K,(GLAd.mem_Kp_red m.val k).mp hg,map_one]

lemma angle_surjective_K (m : ℕ) [NeZero m] (u : (ZMod m)ˣ) :
    ∃ k : GLAd.K, angle m k.val = u := by
  obtain ⟨k,hk⟩ := GLAd.surjective_red m (G2.a _ u)
  exact ⟨k, by rw [angle_K, hk, G2.det_a]⟩

lemma angle_surjective (m : ℕ) [NeZero m] : Function.Surjective (angle m) := by
  intro u; obtain ⟨k,rfl⟩ := angle_surjective_K _ u; exact ⟨_,rfl⟩

lemma ad_decomp (g : GLAd) : ∃ (γ : GLQr) (k : GLAd.K), g = GLQr.ad γ * k.val := by
  obtain ⟨γ,_,h⟩ := GLAd.exists_upper g
  exact ⟨γ⁻¹,⟨_,h⟩,by simp⟩

open scoped MatrixGroups

lemma angle_eq_K (m : Lvl) (a b : GLAd.K)
    (e : angle m.val a.val = angle m.val b.val) :
    ∃ x : SL(2,ℤ), ∃ t ∈ K m, b.val = GLQr.ad (GLQr.sl x) * a.val * t := by
  rw [angle_K, angle_K] at e
  obtain ⟨x,hx⟩ := GLQr.ex_red_adSl m.val
    (GLAd.red m.val b * (GLAd.red m.val a)⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel])
  have hk := (GLAd.mem_Kp_red m.val ((GLQr.adSl x * a)⁻¹ * b)).mpr (by simp [hx])
  exact ⟨x,_,hk,by rw [← GLQr.val_adSl]; simp [mul_assoc]⟩

lemma angle_eq_iff (m : Lvl) (g h : GLAd) :
    angle m.val g = angle m.val h ↔
      ∃ γ : GLQr, ∃ t ∈ K m, h = GLQr.ad γ * g * t := by
  constructor
  · obtain ⟨x,a,rfl⟩ := ad_decomp g
    obtain ⟨y,b,rfl⟩ := ad_decomp h
    simp only [map_mul, angle_ad, one_mul]
    intro e
    obtain ⟨z,t,ht,e'⟩ := angle_eq_K m a b e
    exact ⟨y * GLQr.sl z * x⁻¹,t,ht,by simp [e', mul_assoc]⟩
  · rintro ⟨γ,t,ht,rfl⟩; simp [angle_Kp ht]

/-- Integral realization of a rational matrix. -/
def Realizes (γ : GLQr) (A : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  A.map (Int.castRingHom ℚ) = γ.val.val

lemma Realizes.entry {A} (h : Realizes γ A) (i j) : γ.val i j = A i j :=
  congrArg (fun x => x i j) h.symm

lemma whole_ad : WholeAd (GLQr.ad γ) ↔ ∃ A, Realizes γ A := by
  constructor
  · intro h
    have he (i j) : Af.rat (γ.val i j) ∈ Af.O := by
      apply (Af.mem_O _).mpr
      intro q
      rw [Af.rat_apply, ← GLQr.ad_entry]
      exact (GLq.entry_le_sm ..).trans (h q)
    choose A hA using fun i j => (Af.rat_mem_O _).mp (he i j)
    exact ⟨Matrix.of A, Matrix.ext fun i j => hA i j⟩
  · rintro ⟨A,h⟩ q
    rw [GLq.sm_le_iff]
    intro i j
    rw [GLQr.ad_entry,h.entry,Rat.cast_intCast]
    exact Padic.norm_int_le_one _

namespace Realizes
variable {A : Matrix (Fin 2) (Fin 2) ℤ}

lemma sl (x : SL(2,ℤ)) : Realizes (GLQr.sl x) x.val :=
  Matrix.ext fun i j => (GLQr.sl_entry x i j).symm

lemma whole (h : Realizes γ A) : WholeAd (GLQr.ad γ) := whole_ad.mpr ⟨_,h⟩

lemma mat (h : Realizes γ A) :
    h.whole.mat = A.map (Int.castRingHom ZHat) := by
  apply localMat_ext; intro q
  rw [WholeAd.localMat_mat, localMat_fromInt]
  ext; simp [h.entry]

lemma mat_mulVec (h : Realizes γ A) (x) :
    h.whole.mat *ᵥ Col.fromInt x = Col.fromInt (A *ᵥ x) := by
  rw [h.mat, Col.fromInt_mulVec]

lemma det (h : Realizes γ A) :
    (A.det : ℚ) = γ.val.det.val := by simp [det_fin_two,h.entry]

lemma pos (h : Realizes γ A) : 0 < A.det := by
  have : 0 < (A.det : ℚ) := by rw [h.det]; exact γ.property
  exact_mod_cast this

end Realizes

lemma whole_mul_K_iff (g : GLAd) (k : GLAd.K) :
    WholeAd (g * k.val) ↔ WholeAd g :=
  ⟨fun h => by simpa using h.mul (wholeAd_K (inv_mem k.property)),
   fun h => h.mul (wholeAd_K k.property)⟩

lemma whole_K_mul_iff (k : GLAd.K) (g : GLAd) :
    WholeAd (k.val * g) ↔ WholeAd g :=
  ⟨fun h => by simpa using (wholeAd_K (inv_mem k.property)).mul h,
   fun h => (wholeAd_K k.property).mul h⟩

lemma whole_index (hg : WholeAd g) :
    ((colSpan hg.mat).index : ℚ) = (GLAd.detAbs g)⁻¹.val := by
  obtain ⟨γ,k,rfl⟩ := ad_decomp g
  obtain ⟨A,h⟩ := whole_ad.mp ((whole_mul_K_iff _ k).mp hg)
  have e : (colSpan hg.mat).index = (colSpan h.whole.mat).index :=
    index_colSpan_congr 1 (GLAd.integral k) (by
      rw [WholeAd.mat_mul h.whole (wholeAd_K k.property), WholeAd.mat_K k, Units.val_one, one_mul])
  rw [e,h.mat, index_colSpan_ZHat _ h.pos.ne', ← Int.cast_natCast, Int.natAbs_of_nonneg h.pos.le, h.det,
    map_mul, GLAd.detAbs_K k.property, mul_one, GLAd.detAbs_ad, inv_inv]

lemma Scaled.index_right (hg : Scaled m n g) :
    ((colSpan hg.right).index : ℚ) = (GLAd.detAbs g).val := by
  rw [right, whole_index, map_inv, inv_inv]

lemma ad_z (c : ℚˣ) (γ : GLQr) (e : γ.val = G2.z ℚ c) :
    GLQr.ad γ = central c := by rw [GLQr.ad_eq,e,GLAd.rat_z,central_eq]

lemma exists_central (c : ℚˣ) : ∃ γ : GLQr, γ.val = G2.z ℚ c := by
  refine ⟨⟨_,?_⟩,rfl⟩
  change 0 < (G2.z ℚ c).det.val
  rw [G2.det_z,Units.val_pow_eq_pow_val]
  exact sq_pos_of_ne_zero c.ne_zero

@[simp] lemma angle_central (m : ℕ) [NeZero m] (c) :
    angle m (central c) = 1 := by
  obtain ⟨γ,e⟩ := exists_central c
  rw [← ad_z c γ e,angle_ad]

end OAI.NumberTheory.Transcendence.Modularity.LLC
