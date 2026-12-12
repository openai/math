module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CDom
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CCol


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC
open Matrix hiding mul_inv_rev
open Filter

variable {m n l : Lvl} {q : Nat.Primes} {g h : GLAd}

lemma central_local (c) (g : GLAd) (q) :
    ((central c * g) q).val = (c.val : ℚ_[q]) • (g q).val := by
  rw [RestrictedProduct.mul_apply, central_apply, GLq.val_z_mul, Ifd.val_rat]

lemma central_local_one (c) (q) :
    (central c q).val = (c.val : ℚ_[q]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[q]) := by
  simpa using central_local c 1 q

lemma central_mem_K (c) (q) :
    central c q ∈ GLq.K q ↔ ‖(c.val : ℚ_[q])‖ = 1 := by
  rw [central_apply, GLq.z_mem_K, Ifd.val_rat]

lemma central_nat_mem_K (q : Nat.Primes) (c : ℚˣ) (N : ℕ) (e : c.val = N) :
    central c q ∈ GLq.K q ↔ ¬ q.val ∣ N := by
  rw [central_mem_K,e,Rat.cast_natCast, Padic.norm_natCast_eq_one_iff, q.prop.coprime_iff_not_dvd]

lemma mem_K_of_degree (hg : WholeAd g⁻¹) (q : Nat.Primes) (N : ℕ)
    (e : (GLAd.detAbs g).val = N) : g q ∈ GLq.K q ↔ ¬ q.val ∣ N := by
  have e' : ‖(N : ℚ_[q])‖ = ‖(g q).det.val‖⁻¹ := by
    rw [← Rat.cast_natCast, ← e, GLAd.detAbs_eq, Ifd.norm_abs, GLAd.det_apply]
  rw [← q.prop.coprime_iff_not_dvd, ← Padic.norm_natCast_eq_one_iff, e', inv_eq_one]
  constructor
  · exact fun hq => ((GLq.mem_K ..).mp hq).2
  · intro hq
    have hi : (g q)⁻¹ ∈ GLq.K q := by
      rw [GLq.mem_K, map_inv, ← GLq.sm_le_iff]
      exact ⟨hg q, by rw [Units.val_inv_eq_inv_val, norm_inv, hq, inv_one]⟩
    exact inv_mem_iff.mp hi

/-- Integral multiplier for a given g. -/
lemma exists_wholeAd (g : GLAd) :
    ∃ (N : ℕ) (c : ℚˣ), 0 < N ∧ c.val = N ∧ WholeAd (central c * g) ∧
      ∀ q, GLq.sm q (g q) ≤ 1 → ¬ q.val ∣ N := by
  choose d hd using fun q => exists_pow_lt_of_lt_one
    (inv_pos.mpr (GLq.sm_pos q (g q))) (GLq.r_lt q)
  have hs : {q | ¬ GLq.sm q (g q) ≤ 1}.Finite := by
    exact mem_of_superset g.2 (fun q hq => (GLq.sm_of_mem_K q hq).le)
  let N := ∏ q ∈ hs.toFinset, q.val ^ d q
  have hp : 0 < N := Finset.prod_pos fun q _ => pow_pos q.prop.pos _
  let c := Units.mk0 (N : ℚ) (Nat.cast_ne_zero.mpr hp.ne')
  refine ⟨N,c,hp,rfl,fun q => ?_, ?_⟩
  · rw [sm_central_mul, show c.val = N from rfl, Rat.cast_natCast]
    by_cases hq : GLq.sm q (g q) ≤ 1
    · exact (mul_le_of_le_one_left (GLq.sm_pos q (g q)).le (GLq.norm_nat ..)).trans hq
    rw [← le_inv_mul_iff₀' (GLq.sm_pos q (g q)), mul_one, GLq.norm_nat_eq q hp.ne']
    refine le_trans (GLq.r_antitone q ((q.prop.pow_dvd_iff_le_factorization hp.ne').mp ?_)) (hd q).le
    exact Finset.dvd_prod_of_mem _ (hs.mem_toFinset.mpr hq)
  · intro q hq
    rw [← q.prop.coprime_iff_not_dvd]
    refine Nat.Coprime.prod_right fun p hp' => Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_primes q.prop p.prop]
    rintro he
    have : q = p := Subtype.ext he
    subst q
    exact hs.mem_toFinset.mp hp' hq

lemma exists_wholeAd_inv (g : GLAd) :
    ∃ (N : ℕ) (c : ℚˣ), 0 < N ∧ c.val = N ∧ WholeAd (central c⁻¹ * g)⁻¹ ∧
      ∀ q, g q ∈ GLq.K q → ¬ q.val ∣ N := by
  obtain ⟨N,c,hN,e,h,hq⟩ := exists_wholeAd g⁻¹
  refine ⟨N,c,hN,e,?_,fun q hK => hq q (GLq.sm_of_mem_K q (inv_mem hK)).le⟩
  rwa [mul_inv_rev,map_inv,inv_inv,← central_comm]

lemma exists_scaled (m : Lvl) (hg : WholeAd g⁻¹) :
    ∃ n : Lvl, Scaled m n g ∧ ∀ q, g q ∈ GLq.K q → n.depth q = m.depth q := by
  obtain ⟨N,c,hN,e,h,hq⟩ := exists_wholeAd g
  have eN : (m.mul N hN).val / m.val = N := Nat.mul_div_cancel_left N m.pos
  refine ⟨m.mul N hN,⟨m.le_mul ..,?_, hg⟩, fun q hK => ?_⟩
  · rwa [show m.ratio _ = c from Units.ext <| by rw [Lvl.ratio_cast (m.le_mul ..), eN, e]]
  · symm
    rw [Lvl.depth_eq_iff_of_le (m.le_mul ..), eN]
    exact hq q (GLq.sm_of_mem_K q hK).le

lemma Scaled.mono_left (hg : Scaled m n g) (hl : l ≤ m) : Scaled l n g := by
  simpa using hg.mul (Scaled.one hl)

lemma Scaled.mono_right (hg : Scaled m n g) (hl : n ≤ l) : Scaled m l g := by
  simpa using (Scaled.one hl).mul hg

lemma dom_exists_scaled_K (hg : Dom m n g) :
    ∃ c, Scaled m n (central c * g) ∧
      ∀ q, g q ∈ GLq.K q → central c q ∈ GLq.K q := by
  obtain ⟨c,_,hs,e⟩ := hg.exists_scaled
  exact ⟨c,hs,fun q hq => by rw [central_mem_K, e]; exact GLq.sm_of_mem_K q (inv_mem hq)⟩

def atQ (q : Nat.Primes) : ZHat →+* ℚ_[q] :=
  PadicInt.Coe.ringHom.comp (ZHat.proj q)

lemma atQ_apply (q : Nat.Primes) (x) : atQ q x = x q := rfl

abbrev ColMat := Matrix (Fin 2) (Fin 2) ZHat

def localMat (q : Nat.Primes) : ColMat →+* Matrix (Fin 2) (Fin 2) ℚ_[q] :=
  (atQ q).mapMatrix

lemma localMat_apply (q : Nat.Primes) (A) (i j) : localMat q A i j = A i j q := rfl

lemma localMat_ext {A B : ColMat} (h : ∀ q, localMat q A = localMat q B) : A = B := by
  ext i j q
  apply Subtype.ext
  exact congrArg (fun m => m i j) (h q)

def Col.atQ (q : Nat.Primes) : Col →+ Fin 2 → ℚ_[q] where
  toFun x i := x i q
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

lemma Col.atQ_apply (q : Nat.Primes) (x) (i) : atQ q x i = x i q := rfl

lemma Col.atQ_ext {x y : Col} (h : ∀ q, atQ q x = atQ q y) : x = y := by
  ext i q
  apply Subtype.ext
  exact congrFun (h q) i

lemma Col.atQ_mulVec (q : Nat.Primes) (A : ColMat) (x) :
    atQ q (A *ᵥ x) = localMat q A *ᵥ atQ q x :=
  funext ((LLC.atQ q).map_mulVec A x)

lemma Col.atQ_fromInt (q : Nat.Primes) (x) (i) : atQ q (fromInt x) i = x i := by
  simp [atQ_apply]

lemma localMat_fromInt (q : Nat.Primes) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    localMat q (A.map (Int.castRingHom ZHat)) = A.map (Int.castRingHom ℚ_[q]) := by
  ext; simp [localMat_apply]

lemma mulVec_single_eq (A : ColMat) (x y : Fin 2 → ℤ_[q])
    (h : localMat q A *ᵥ (fun i => (x i : ℚ_[q])) = fun i => (y i : ℚ_[q])) :
    A *ᵥ Col.single q x = Col.single q y := by
  rw [Col.mulVec_single]
  congr 1
  funext i
  apply Subtype.ext
  change PadicInt.Coe.ringHom ((A.map (ZHat.proj q) *ᵥ x) i) = _
  rw [RingHom.map_mulVec]
  exact congrFun h i

namespace WholeAd

def mat (hg : WholeAd g) : ColMat :=
  .of fun i j q => ⟨g q i j, (GLq.entry_le_sm ..).trans (hg q)⟩

lemma coe_mat (hg : WholeAd g) (i j) (q : Nat.Primes) :
    (hg.mat i j q : ℚ_[q]) = g q i j := rfl

@[simp] lemma localMat_mat (hg : WholeAd g) (q) : localMat q hg.mat = (g q).val :=
  Matrix.ext fun _ _ => rfl

lemma injective (hg : WholeAd g) : Function.Injective hg.mat.mulVec := by
  intro x y h
  refine Col.atQ_ext fun q => ?_
  apply mulVec_injective_of_isUnit (g q).isUnit
  rw [← hg.localMat_mat, ← Col.atQ_mulVec, ← Col.atQ_mulVec,h]

lemma one : WholeAd 1 := wholeAd_K (one_mem _)

lemma mat_congr (hg : WholeAd g) (hh : WholeAd h) (e : g = h) : hg.mat = hh.mat := by
  subst g; rfl

@[simp] lemma mat_one : one.mat = 1 := by apply localMat_ext; simp

lemma mat_mul (hg : WholeAd g) (hh : WholeAd h) :
    (hg.mul hh).mat = hg.mat * hh.mat := by apply localMat_ext; simp

lemma mat_central (c : ℚˣ) (z : ℤ) (e : c.val = z) (h : WholeAd (central c)) :
    h.mat = z := by
  apply localMat_ext
  intro q
  rw [localMat_mat,map_intCast,central_local_one,e,Rat.cast_intCast,
    Int.cast_smul_eq_zsmul,zsmul_one]

lemma mat_central_nat (c : ℚˣ) (N : ℕ) (e : c.val = N) (h : WholeAd (central c)) :
    h.mat = N := by
  rw [mat_central c (N : ℤ) (by simp [e]),Int.cast_natCast]

end WholeAd

namespace Scaled

variable (hg : Scaled m n g)

/-- Change of target into source markings along the scaled arrow. -/
def left : ColMat := hg.whole_left.mat

/-- Opposite change of columns. -/
def right : ColMat := hg.whole_right.mat

lemma left_congr (hh : Scaled m n h) (e : g = h) : hg.left = hh.left := by subst h; rfl

lemma right_congr {u v} (hh : Scaled u v h) (e : g = h) : hg.right = hh.right := by
  subst h; rfl

lemma injective_left : Function.Injective hg.left.mulVec := hg.whole_left.injective

lemma injective_right : Function.Injective hg.right.mulVec := hg.whole_right.injective

lemma localMat_left (q) :
    localMat q hg.left = ((n.val / m.val : ℕ) : ℚ_[q]) • (g q).val := by
  rw [left, WholeAd.localMat_mat,central_local,Lvl.ratio_cast hg.le,Rat.cast_natCast]

lemma localMat_right (q) :
    localMat q hg.right = (g q)⁻¹.val := by
  rw [right, WholeAd.localMat_mat, RestrictedProduct.inv_apply]

lemma left_right :
    hg.left * hg.right = ↑(n.val / m.val : ℕ) := by
  apply localMat_ext; intro q
  rw [map_mul, localMat_left, localMat_right, smul_mul_assoc, Units.mul_inv,
    map_natCast, Nat.cast_smul_eq_nsmul, nsmul_one]

lemma right_left :
    hg.right * hg.left = ↑(n.val / m.val : ℕ) := by
  apply localMat_ext; intro q
  rw [map_mul, localMat_left, localMat_right, mul_smul_comm, Units.inv_mul,
    map_natCast, Nat.cast_smul_eq_nsmul, nsmul_one]

lemma left_mul (hh : Scaled l m h) : (hg.mul hh).left = hg.left * hh.left := by
  unfold left
  rw [← WholeAd.mat_mul]
  refine WholeAd.mat_congr _ _ ?_
  rw [← Lvl.ratio_mul l m n, map_mul, mul_assoc, ← mul_assoc (central (l.ratio m)),
    central_comm (l.ratio m), mul_assoc g, ← mul_assoc]

lemma right_mul (hh : Scaled l m h) : (hg.mul hh).right = hh.right * hg.right := by
  unfold right
  rw [← WholeAd.mat_mul]

lemma right_left_mulVec (x : Col) :
    hg.right *ᵥ hg.left *ᵥ x = (n.val / m.val) • x := by
  rw [mulVec_mulVec,right_left, ← nsmul_one,smul_mulVec,one_mulVec]

lemma left_right_mulVec (x : Col) :
    hg.left *ᵥ hg.right *ᵥ x = (n.val / m.val) • x := by
  rw [mulVec_mulVec,left_right, ← nsmul_one,smul_mulVec,one_mulVec]

lemma mod_left_eq_zero (y : Col) :
    Col.mod n (hg.left *ᵥ y) = 0 ↔ ∃ x, y = m.val • (hg.right *ᵥ x) := by
  rw [Col.mod_eq_zero]
  refine exists_congr fun x => ?_
  rw [← hg.injective_left.eq_iff (a := y),mulVec_smul,left_right_mulVec,
    smul_smul,Nat.mul_div_cancel' hg.le]

lemma left_mulVec_mod (y : Col) :
    Col.mod n (hg.left *ᵥ (m.val • y)) = 0 ↔ y ∈ colSpan hg.right := by
  rw [mod_left_eq_zero, mem_colSpan]
  exact exists_congr fun x => (nsmul_right_inj m.ne).trans eq_comm

lemma ratio_whole (h : m ≤ n) : WholeAd (central (m.ratio n)) := by
  simpa using (Scaled.one h).whole_left

lemma left_of_whole (h : WholeAd g) :
    hg.left = (n.val / m.val) • h.mat := by
  have hr := ratio_whole hg.le
  rw [left, WholeAd.mat_mul hr h,
    WholeAd.mat_central_nat _ _ (Lvl.ratio_cast hg.le),nsmul_eq_mul]

@[simp] lemma left_one (h : m ≤ n) :
    (Scaled.one h).left = ↑(n.val / m.val : ℕ) := by
  rw [left_of_whole _ WholeAd.one, WholeAd.mat_one, nsmul_one]

@[simp] lemma right_one (h : m ≤ n) :
    (Scaled.one h).right = 1 := by
  rw [right, WholeAd.mat_congr _ WholeAd.one (inv_one ..), WholeAd.mat_one]

/-- Matrix `ng` as a kernel column operator. -/
def ker : ColMat := m.val • hg.left

lemma ker_mulVec (x : Col) : hg.ker *ᵥ x = hg.left *ᵥ (m.val • x) := by
  rw [ker, smul_mulVec, mulVec_smul]

lemma mod_ker_mulVec (x : Col) : Col.mod n (hg.ker *ᵥ x) = 0 ↔ x ∈ colSpan hg.right := by
  rw [ker_mulVec, left_mulVec_mod]

lemma localMat_ker (q) :
    localMat q hg.ker = (n.val : ℚ_[q]) • (g q).val := by
  rw [ker, map_nsmul, localMat_left, ← Nat.cast_smul_eq_nsmul ℚ_[q], smul_smul,
    ← Nat.cast_mul, Nat.mul_div_cancel' hg.le]

lemma ker_congr {l} (hh : Scaled l n h) (e : g = h) : hg.ker = hh.ker := by
  apply localMat_ext; simp [localMat_ker,e]

lemma ker_mul (hh : Scaled l m h) : (hg.mul hh).ker = hg.left * hh.ker := by
  rw [ker, left_mul, ker, mul_smul_comm]

lemma ker_right : hg.ker * hg.right = n.val := by
  rw [ker, smul_mul_assoc,left_right,nsmul_eq_mul,← Nat.cast_mul,Nat.mul_div_cancel' hg.le]

lemma right_ker : hg.right * hg.ker = n.val := by
  rw [ker, mul_smul_comm,right_left,nsmul_eq_mul,← Nat.cast_mul,Nat.mul_div_cancel' hg.le]

lemma ker_mul_right (hh : Scaled l m h) :
    (hg.mul hh).ker * hh.right = hg.ker := by
  rw [ker_mul hg hh,mul_assoc, ker_right,ker,← nsmul_one, mul_smul_comm, mul_one]

lemma ker_of_whole (h : WholeAd g) :
    hg.ker = n.val • h.mat := by
  rw [ker,left_of_whole _ h,smul_smul, Nat.mul_div_cancel' hg.le]

@[simp] lemma ker_one (h : m ≤ n) :
    (Scaled.one h).ker = n.val := by
  rw [ker_of_whole _ WholeAd.one, WholeAd.mat_one,nsmul_one]

lemma coe_integral_mulVec (k : GLq.K q) (x : Fin 2 → ℤ_[q]) :
    k.val.val *ᵥ (fun i => (x i : ℚ_[q])) =
      fun i => (((GLq.integral q k).val *ᵥ x) i : ℚ_[q]) := by
  rw [show k.val.val = (GLq.integral q k).val.map PadicInt.Coe.ringHom from
    Matrix.ext (fun i j => (GLq.coe_integral_apply q k i j).symm)]
  exact (funext (PadicInt.Coe.ringHom.map_mulVec _ x)).symm

lemma left_mulVec_single (hgq : g q ∈ GLq.K q) (x : Fin 2 → ℤ_[q]) :
    hg.left *ᵥ Col.single q x =
      (n.val / m.val) • Col.single q ((GLq.integral q ⟨g q,hgq⟩).val *ᵥ x) := by
  rw [← map_nsmul]
  apply mulVec_single_eq
  rw [localMat_left, smul_mulVec,Nat.cast_smul_eq_nsmul,
    coe_integral_mulVec ⟨g q,hgq⟩ x]
  funext i
  simp

lemma right_mulVec_single (hgq : g q ∈ GLq.K q) (x : Fin 2 → ℤ_[q]) :
    hg.right *ᵥ Col.single q x =
      Col.single q ((GLq.integral q ⟨g q,hgq⟩)⁻¹.val *ᵥ x) := by
  apply mulVec_single_eq
  rw [localMat_right, ← map_inv]
  exact coe_integral_mulVec (⟨g q,hgq⟩ : GLq.K q)⁻¹ _

lemma ker_mulVec_single (hgq : g q ∈ GLq.K q) (x : Fin 2 → ℤ_[q]) :
    hg.ker *ᵥ Col.single q x =
      n.val • Col.single q ((GLq.integral q ⟨g q,hgq⟩).val *ᵥ x) := by
  rw [ker,smul_mulVec,left_mulVec_single hg hgq,smul_smul,Nat.mul_div_cancel' hg.le]

end Scaled

end OAI.NumberTheory.Transcendence.Modularity.LLC
