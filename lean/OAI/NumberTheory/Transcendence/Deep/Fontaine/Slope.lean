module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.BC

/-!
# A slope estimate in crystalline periods by propagation of zeros

We need integrality in type (0,0) in the realization argument. Instead of
proving general admissibility or the fundamental sequence, we show: elements
of Bcris whose positive Frobenius iterates all lie in Fil⁰ have bounded
constant terms along that orbit. The proof shifts to a divided power
expansion in ξ−p to handle all positive untwists at once. A repeated
division captures exactly the powers of p needed.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

open Arith.Local

variable {p : ℕ} [Fact p.Prime]

section
variable {R : Type*} [CommRing R]

namespace Ainf

/-- Iterated Frobenius. -/
def fr (n : ℕ) : Ainf p R →+* Ainf p R :=
  φ.toRingHom ^ n

lemma fr₀ (x : Ainf p R) : fr 0 x = x := by rw [fr, RingHom.coe_pow]; rfl
lemma fr_succ (n) (x : Ainf p R) : fr (n+1) x = fr n (φ x) := by
  rw [fr, fr, RingHom.coe_pow, RingHom.coe_pow]; rfl

lemma θ_fr_ξ (n : ℕ) (e : Cyclo p R) :
    θ (fr (n+1) (ξ e)) = p := by
  have h : θ (fr (n+1) (ε e 1)) = 1 := by
    induction n with
    | zero =>
      rw [fr_succ,fr₀,φ_ε,ε_next,θ_ε,e.start,map_one]
    | succ n ih => rw [fr_succ,φ_ε,map_pow,map_pow,ih,one_pow]
  simp_rw [ξ_def,map_sum,map_pow,h,one_pow]; simp

end Ainf

variable [FontaineBase p R]
namespace PD

lemma fr_of (n) (x : Ainf p R) :
    (φ ^ n) (of ⊤ ⊤ x) = of ⊤ ⊤ (Ainf.fr n x) := by
  induction n generalizing x with
  | zero => rw [RingHom.coe_pow,Ainf.fr₀]; rfl
  | succ n ih =>
    rw [RingHom.coe_pow,Function.iterate_succ_apply,Ainf.fr_succ,φ_of,
      ← RingHom.coe_pow,ih]

/-- Simultaneous jet approximation along all positive Frobenius powers. -/
lemma approx_fr (k : ℕ) (x : AC p R) :
    ∃ a : Ainf p R, ∀ n : ℕ,
      k.factorial * (φ ^ (n+1)) x - of ⊤ ⊤ (Ainf.fr (n+1) a) ∈
        fil p R ⊤ ⊤ (k+1) := by
  let e := FontaineBase.root p R
  let w := Ainf.ξ e - p
  have hw : (p : Ainf p R) ∣ w - Ainf.ξ e := by simp [w]
  let h := model ⊤ ⊤ e
  let d := DivSeq.ofDP _ h.powers.dp (h.congr_memJ hw)
  have db : d.base = of ⊤ ⊤ := by rfl
  obtain ⟨a,ha⟩ := (h.congr_generator hw d db).approx_base (k+1) x
  refine ⟨a,fun n => ?_⟩
  have t := h.map_fil (φ^(n+1)) 1 ?_ ha
  · rw [map_sub, db, map_mul, map_natCast, fr_of,mul_one] at t
    exact (mem_fil e _ _).mpr t
  rw [db,fr_of,← mem_fil e,of_mem_top e le_top,pow_one,← Ainf.θ_zero]
  rw [show w = Ainf.ξ e - p from rfl, map_sub,map_natCast,map_sub,map_natCast,Ainf.θ_fr_ξ,sub_self]

end PD
end

local notation "O" => integers ℂ_[p]

namespace BD

lemma cancel_fil {x y : BD p} (hx : x ∈ fil p 0) (h : θ p x ≠ 0)
    {i : ℤ} (hy : x * y ∈ fil p i) :
    y ∈ fil p i := by
  obtain ⟨x, rfl⟩ := (fil_zero x).mp hx
  rw [θ_inc,← BDPlus.isUnit] at h
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv'.mp h
  have := mul_fil (inc_fil_zero z) hy
  rwa [← mul_assoc, ← map_mul,hz,map_one,one_mul,zero_add] at this

def of : Ainf p O →+* BD p := (inc p).toRingHom.comp BPos.of

lemma of_def (a : Ainf p O) : of a = inc p (BPos.of a) := by rfl

lemma of_zero (a : Ainf p O) : of a ∈ fil p 0 := inc_fil_zero _

lemma of_BT (a : Ainf p O) :
    of a = BT.toBD p (BT.of ⊤ a) := by rw [BT.toBD_def,BT.pos_of,of_def]

lemma of_fil (e : Cyclo p O) (k : ℕ) (a) :
    of a ∈ fil p k ↔ Ainf.ξ e ^ k ∣ a := by
  rw [of_BT,BT.toBD_fil,BT.of_fil e le_top]

lemma θ_of_le (a : Ainf p O) :
    ‖θ p (of a)‖ ≤ 1 := by
  rw [of_def,θ_inc,BDPlus.θ_of]
  exact (fun x : O => show ‖(x : ℂ_[p])‖ ≤ 1 from x.property) _

lemma θ_natCast (n : ℕ) : θ p (n : BD p) = n := by
  rw [← map_natCast (inc p), θ_inc, map_natCast]

lemma symbol_0 (e : Cyclo p O) (x) :
    symbol e 0 x = θ p x := by simp [symbol_def]

lemma θ_fr (e : Cyclo p O) (k n : ℕ) :
    θ p (of (Ainf.fr (n+1) (Ainf.ξ e ^ k))) = p^k := by
  rw [← Nat.cast_pow, ← θ_natCast (p:=p), ← map_natCast of, ← sub_eq_zero,
    ← map_sub, ← map_sub]
  apply θ_smaller
  rw [← Int.natCast_one,of_fil e,pow_one,← Ainf.θ_zero,
    map_sub,map_natCast,map_pow,map_pow,Ainf.θ_fr_ξ,Nat.cast_pow,sub_self]

/-- Progressive division. -/
lemma symbol_decay (e : Cyclo p O) (k : ℕ) (a : Ainf p O)
    (ha : ∀ n : ℕ, of (Ainf.fr (n+1) a) ∈ fil p k) (n : ℕ) :
    ‖symbol e k (of (Ainf.fr (n+1) a))‖ ≤
      (‖(p : ℂ_[p])‖ ^ k)^n * ‖symbol e k (of (Ainf.ξ e ^ k))‖ := by
  have hp := (Fact.out : p.Prime).pos
  induction n generalizing a with
  | zero =>
    obtain ⟨b,hb⟩ := (of_fil e _ _).mp (ha 0)
    have h := symbol_mul e ((of_fil e k _).mpr dvd_rfl) (of_zero b)
    rw [add_zero, symbol_0] at h
    rw [hb,map_mul,h,norm_mul,pow_zero,one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (θ_of_le b)
  | succ n ih =>
    obtain ⟨b,hb⟩ := (of_fil e _ _).mp (ha 0)
    rw [Ainf.fr_succ,Ainf.fr₀] at hb
    have hb' (m : ℕ) : of (Ainf.fr (m+1) b) ∈ fil p k := by
      have h := ha (m+1)
      rw [Ainf.fr_succ,hb,map_mul,map_mul] at h
      exact cancel_fil (of_zero _) (by rw [θ_fr]; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne')) h
    have h := symbol_mul e (of_zero (Ainf.fr (n+1) (Ainf.ξ e ^ k))) (hb' n)
    rw [zero_add,symbol_0,θ_fr] at h
    rw [Ainf.fr_succ,hb,map_mul,map_mul,h,norm_mul,norm_pow,pow_succ',mul_assoc]
    gcongr
    exact ih b hb'

end BD

namespace BC

lemma clearAC (e : Cyclo p O) (x : BC p) :
    ∃ (k d : ℕ) (y : AC p O), p^d * (t e ^ k * x) = inc (BT.inc y) := by
  obtain ⟨k,z,hz⟩ := clear e x
  obtain ⟨d,y,hy⟩ := BT.clear z
  exact ⟨k,d,y,by rw [hz,← hy,map_mul,map_pow,map_natCast]⟩

lemma fr_AC (n : ℕ) (y : AC p O) :
    (φ^n) (inc (BT.inc y)) = inc (BT.inc ((PD.φ^n) y)) := by
  induction n with
  | zero => rw [pow_zero,AlgHom.one_apply,RingHom.coe_pow]; rfl
  | succ n ih =>
    rw [pow_succ',AlgHom.mul_apply,ih,φ_inc,BT.φ_inc,
      RingHom.coe_pow,RingHom.coe_pow,Function.iterate_succ_apply']

lemma fr_t (n : ℕ) (e : Cyclo p O) :
    (φ^n) (t e) = p^n * t e := by
  induction n with
  | zero => rw [pow_zero,AlgHom.one_apply,pow_zero,one_mul]
  | succ n ih =>
    rw [pow_succ',AlgHom.mul_apply,ih,map_mul,map_pow,map_natCast,
      φ_t,pow_succ,mul_assoc]

lemma approx_t_fr (e : Cyclo p O) (x : BC p) :
    ∃ (k c : ℕ) (a : Ainf p O), 0 < c ∧ ∀ n : ℕ,
      (( (p^k)^n * c : ℕ) : BD p) *
        (BD.t e ^ k * ((φ^(n+1)) x : BD p)) -
        BD.of (Ainf.fr (n+1) a) ∈ BD.fil p ((k:ℤ)+1) := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨k,d,y,hy⟩ := clearAC e x
  obtain ⟨a,ha⟩ := PD.approx_fr k y
  have hf := k.factorial_pos
  refine ⟨k,p^k * k.factorial * p^d,a,by positivity,fun n => ?_⟩
  have hx := congrArg (φ^(n+1)) hy
  rw [map_mul,map_pow,map_natCast,map_mul,map_pow,fr_t,
    fr_AC,mul_pow,pow_succ,mul_pow,pow_right_comm _ n k] at hx
  have hx' := congrArg (Subtype.val) hx
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, coe_t,
    show ((p : BC p) : BD p) = p from map_natCast (BC p).val _,coe_inc] at hx'
  have h := (BT.toBD_fil _ _).mpr ((BT.inc_fil _ _).mpr (ha n))
  rw [map_sub,map_mul,BT.inc_of,map_sub,map_mul,map_natCast,map_natCast,
    ← BD.of_BT,Nat.cast_add,Nat.cast_one,← hx'] at h
  push_cast
  convert h using 2
  ac_rfl

open BD

/-- Bounded constant terms along Frobenius if the orbit remains in Fil⁰. -/
theorem slope (x : BC p)
    (hx : ∀ n : ℕ, ((φ^n) x : BD p) ∈ fil p 0) :
    ∃ C : ℝ, ∀ n : ℕ, ‖θ p ((φ^n) x : BD p)‖ ≤ C := by
  let e := FontaineBase.root p O
  obtain ⟨k,c,a,hc,ha⟩ := approx_t_fr e x
  have ha' (n : ℕ) := fil_anti p (Int.le_add_one le_rfl) (ha n)
  have h (n : ℕ) : of (Ainf.fr (n+1) a) ∈ fil p k := by
    have ht := mul_fil (t_pow_fil e k) (hx (n+1))
    rw [add_zero] at ht
    simpa only [nsmul_eq_mul,sub_sub_cancel] using sub_mem
      (nsmul_mem ht ((p^k)^n * c)) (ha' n)
  refine ⟨max ‖θ p (x : BD p)‖
    (‖symbol e k (of (Ainf.ξ e ^ k))‖ / ‖(c : ℂ_[p])‖), ?_⟩
  rintro (_|n)
  · rw [pow_zero,AlgHom.one_apply]
    exact le_max_left ..
  have hs := (symbol_zero e (ha' n)).mpr (ha n)
  rw [map_sub,sub_eq_zero,← nsmul_eq_mul, map_nsmul, ← zpow_natCast, symbol_t_mul,
    nsmul_eq_mul] at hs
  have hb := symbol_decay e k a h n
  rw [← hs,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,norm_mul,norm_mul,norm_pow,
    norm_pow,mul_assoc] at hb
  have hp : 0 < ‖(p : ℂ_[p])‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  apply le_max_of_le_right
  rw [le_div_iff₀' (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hc.ne'))]
  exact le_of_mul_le_mul_left hb (by positivity)

end BC

/-! ## Matrix form -/

namespace Slope

open Matrix Polynomial

lemma coeff_mem {K : Type*} [Field K] [IsAlgClosed K]
    (R : Subring K) (f : Polynomial K) (hf : f.Monic)
    (hr : ∀ x, f.IsRoot x → x ∈ R) (i : ℕ) :
    f.coeff i ∈ R := by
  have : f ∈ (mapRingHom R.subtype).range := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic hf]
    refine Subring.multiset_prod_mem _ _ (fun g hg => ?_)
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hg
    refine ⟨X - C ⟨x,hr x (isRoot_of_mem_roots hx)⟩, ?_⟩
    simp
  obtain ⟨g,rfl⟩ := this
  simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma eigen {K : Type*} [Field K] (A : Matrix ι ι K) (x) (h : A.charpoly.IsRoot x) :
    ∃ v, v ≠ 0 ∧ A *ᵥ v = x • v := by
  rw [IsRoot,eval_charpoly,← exists_mulVec_eq_zero_iff] at h
  obtain ⟨v,hv,he⟩ := h
  rw [sub_mulVec,sub_eq_zero,scalar_apply] at he
  exact ⟨v,hv,by rw [← he]; funext; rw [mulVec_diagonal]; rfl⟩

lemma eigen_le {K : Type*} [NormedField K] (A Y : Matrix ι ι K)
    (Z : ℕ → Matrix ι ι K)
    (hy : Y * Z 0 = 1) (hz : ∀ n, Z (n+1) = Z n * A)
    (hb : ∀ i j, ∃ B : ℝ, ∀ n, ‖Z n i j‖ ≤ B)
    (x) (hx : A.charpoly.IsRoot x) :
    ‖x‖ ≤ 1 := by
  obtain ⟨v,hv,he⟩ := eigen _ _ hx
  have hzv : Z 0 *ᵥ v ≠ 0 := by
    intro h
    apply hv
    rw [← one_mulVec v,← hy,← mulVec_mulVec,h,mulVec_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hzv
  choose B hB using hb i
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt
    ((∑ j, B j * ‖v j‖) / ‖(Z 0 *ᵥ v) i‖) h
  have act (k : ℕ) : Z k *ᵥ v = x^k • (Z 0 *ᵥ v) := by
    induction k with
    | zero => rw [pow_zero,one_smul]
    | succ k ih => rw [hz,← mulVec_mulVec,he,mulVec_smul,ih,pow_succ',mul_smul]
  rw [div_lt_iff₀ (norm_pos_iff.mpr hi),← norm_pow,← norm_smul,
    ← Pi.smul_apply,← act] at hn
  exact hn.not_ge ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB j _) (norm_nonneg _)))

end Slope

namespace BC

open BD

variable {ι : Type*} [Fintype ι]

lemma theta_matmul (A B : Matrix ι ι (BD p))
    (ha : ∀ i j, A i j ∈ fil p 0)
    (hb : ∀ i j, B i j ∈ fil p 0) :
    (A * B).map (θ p) = A.map (θ p) * B.map (θ p) := by
  ext i j
  rw [Matrix.map_apply,Matrix.mul_apply,map_sum,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => θ_mul (ha _ _) (hb _ _)

/-- If the inverse comparison matrix has entries in Bcris, is invertible over
Fil⁰ BD, and Frobenius acts via a matrix over Qp, then that matrix has integral
characteristic polynomial. -/
theorem slope_matrix [DecidableEq ι]
    (X : Matrix ι ι (BC p)) (Y : Matrix ι ι (BD p)) (A : Matrix ι ι ℚ_[p])
    (hx : ∀ i j, (X i j : BD p) ∈ fil p 0)
    (hy : ∀ i j, Y i j ∈ fil p 0)
    (hxy : Y * X.map (BC p).val = 1)
    (ha : X.map φ = X * A.map (algebraMap _ _)) (i : ℕ) :
    ‖A.charpoly.coeff i‖ ≤ 1 := by
  let B := A.map (algebraMap _ (BD p))
  have hb (i j) : B i j ∈ fil p 0 := by
    unfold B
    rw [Matrix.map_apply,IsScalarTower.algebraMap_apply _ (Qpbar p),alg_fil]
    exact .inl le_rfl
  let Z (n : ℕ) := (X.map (φ^n)).map (BC p).val
  have hz₀ : Z 0 = X.map (BC p).val := by unfold Z; rw [pow_zero]; rfl
  have hz (n) : Z (n+1) = Z n * B := by
    unfold Z
    rw [pow_succ]
    change (((X.map φ).map (φ^n)).map _) = _
    rw [ha,Matrix.map_mul,Matrix.map_mul]
    congr 1
    ext
    simp only [Matrix.map_apply,AlgHom.commutes,B]
  have hf (n) : ∀ i j, Z n i j ∈ fil p 0 := by
    induction n with
    | zero => rw [hz₀]; exact hx
    | succ n ih =>
      rw [hz]
      exact fun i j => sum_mem fun k _ => mul_fil (ih i k) (hb k j)
  let A' := A.map (algebraMap _ ℂ_[p])
  have θb : B.map (θ p) = A' := by
    ext
    simp only [B,A',Matrix.map_apply,IsScalarTower.algebraMap_apply ℚ_[p] (Qpbar p)
      (BD p), θ_alg, ← IsScalarTower.algebraMap_apply _ _ ℂ_[p]]
  have hr (x) (hx' : A'.charpoly.IsRoot x) : ‖x‖ ≤ 1 := by
    refine Slope.eigen_le A' (Y.map (θ p)) (fun n => (Z n).map (θ p)) ?_ ?_ ?_ x hx'
    · rw [hz₀,← theta_matmul _ (X.map (BC p).val) hy hx,hxy]
      exact Matrix.map_one _ (map_zero _) θ_one
    · intro n
      rw [hz,theta_matmul _ _ (hf n) hb,θb]
    · exact fun j k => slope (X j k) (fun n => hf n j k)
  have h : ‖A'.charpoly.coeff i‖ ≤ 1 :=
    Slope.coeff_mem (integers ℂ_[p]).toSubring _ A'.charpoly_monic hr i
  unfold A' at h
  rwa [Matrix.charpoly_map,Polynomial.coeff_map,norm_algebraMap'] at h

end BC

end
end OAI.NumberTheory.Transcendence.Deep
