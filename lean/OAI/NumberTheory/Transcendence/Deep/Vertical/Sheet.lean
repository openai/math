module

public import OAI.NumberTheory.Transcendence.Deep.Vertical.Pole
public import OAI.NumberTheory.Transcendence.Curves.Cover.Different

/-!
# Sheet evaluation

Evaluate a section on a family of sheets in a disc problem. We show the resulting
growth is controlled by the section parameter plus a controlled number of poles
(independently of cover degree), using a Newton formula based on trace duality.

* Newton correction. For f a linear lift of a character mod a nil ideal, define
  quad(f) by squaring f under the coproduct (Casimir element). Correct the
  first-order error in normalization of quad(f) to obtain step(f). We show
  that iterating step recovers the precise character, using formulas whose
  degree is independent of the algebra's dimension. We also recall that
  in characteristic zero a nil ideal of bounded exponent is nilpotent.
* Apply this to a curve sheet evaluated in a ring with nilpotents. Quantify
  growth at a disc (growth into a subalgebra S), showing that if f has c poles
  then step(f) has at most 3c+1 poles, using the bound of a single pole
  on trace-dual frame elements.
* Get initial lifts f with no poles: on either disc we can lift frame values
  into S (after weighing on inverse disc), by integrality (proved with a
  simple maximum argument).
* This gives the growth estimate `PX.Disc.sheet`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open Polynomial Module

section Nil

theorem poly_zero {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (f : R[X]) {S : Set k} (hS : S.Infinite) (hf : ∀ x ∈ S, f.eval (algebraMap k R x) = 0) :
    f = 0 := by
  nontriviality R
  induction f using (measure natDegree).wf.induction generalizing S with
  | _ f ih =>
    obtain ⟨x, hx⟩ := hS.nonempty
    obtain ⟨g,rfl⟩ := dvd_iff_isRoot.mpr (hf x hx)
    suffices g = 0 by rw [this, mul_zero]
    by_contra hg
    refine hg (ih g ?_ (hS.sdiff (Set.finite_singleton x)) (fun y hy ↦ ?_))
    · show g.natDegree < _
      rw [(monic_X_sub_C _).natDegree_mul' hg, natDegree_X_sub_C]
      omega
    · specialize hf y hy.1
      rw [eval_mul, eval_sub, eval_X, eval_C, ← map_sub] at hf
      exact ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hy.2)).map
        (algebraMap k R)).mul_right_eq_zero.mp hf

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem ideal_pow_annihilates (I : Ideal R) (n : ℕ) (a : R)
    (h : ∀ x ∈ I, x ^ n * a = 0) :
    ∀ x ∈ I ^ n, x * a = 0 := by
  induction n generalizing a with
  | zero =>
    have : a = 0 := by simpa using h 0 I.zero_mem
    simp [this]
  | succ n ih =>
    rw [pow_succ]
    intro x hx
    refine Submodule.mul_induction_on hx (fun u hu y hy ↦ ?_)
      (fun u v hu hv ↦ by rw [add_mul, hu, hv, add_zero])
    rw [mul_assoc]
    refine ih _ (fun z hz ↦ ?_) u hu
    have he : (C z + X * C y)^(n+1) * C a = 0 := by
      refine poly_zero _ (Set.infinite_univ (α := ℚ)) ?_
      intro t _
      rw [eval_mul, eval_C, eval_pow, eval_add, eval_mul, eval_X, eval_C, eval_C]
      exact h _ (I.add_mem hz (I.mul_mem_left _ hy))
    have hn : IsUnit ((n:R)+1) := by
      simpa using (isUnit_iff_ne_zero.mpr (show (n:ℚ)+1 ≠ 0 by positivity)).map
        (algebraMap ℚ R)
    apply hn.mul_right_eq_zero.mp
    simpa [derivative_pow, mul_assoc] using congrArg (fun f ↦ (derivative f).eval 0) he

theorem ideal_pow_zero (I : Ideal R) (n : ℕ) (h : ∀ x ∈ I, x ^ n = 0) :
    I ^ n = ⊥ :=
  le_bot_iff.mp (fun _ hx ↦ Ideal.mem_bot.mpr (by
    simpa using ideal_pow_annihilates I n 1 (by simpa) _ hx))

end Nil

namespace Newton

variable {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra R T] {ι : Type} [Fintype ι]
    (b c : Basis ι R A) (f : A →ₗ[R] T)

def quad : A →ₗ[R] T :=
  ∑ i, f (c i) • (f ∘ₗ LinearMap.mulRight R (b i))

theorem quad_apply (a) : quad b c f a = ∑ i, f (c i) * f (a * b i) := by
  simp [quad]

def step : A →ₗ[R] T := quad b c f + (1 - quad b c f 1) • f

theorem step_apply (a) :
    step b c f a = quad b c f a + (1 - quad b c f 1) * f a :=
  rfl

variable {b c}

/-- If f agrees with the character mod I, then step(f) agrees mod I². -/
theorem step_precision (d : EtaleTrace.Dual b c) (φ : A →ₐ[R] T)
    (I : Ideal T) (hf : ∀ a, f a - φ a ∈ I) (a : A) :
    step b c f a - φ a ∈ I * I := by
  have h1 : 1 - quad b c f 1 ∈ I := by
    rw [quad_apply]
    simp only [one_mul]
    rw [← map_one φ, ← d.symm.sum_mul, map_sum, ← Finset.sum_sub_distrib]
    refine I.sum_mem fun i _ ↦ ?_
    rw [map_mul, ← neg_sub, ← sub_add_sub_cancel _ (f (c i) * φ (b i)), ← mul_sub, ← sub_mul]
    exact I.neg_mem (I.add_mem (I.mul_mem_left _ (hf _)) (I.mul_mem_right _ (hf _)))
  rw [step_apply, show quad b c f a + (1 - quad b c f 1) * f a - φ a =
    (quad b c f a - φ a * quad b c f 1) + (1 - quad b c f 1) * (f a - φ a) by ring]
  refine (I*I).add_mem ?_ (Ideal.mul_mem_mul h1 (hf a))
  have hc : ∑ i, φ (c i) * f (a * b i) = ∑ i, φ (a * c i) * f (b i) :=
    d.casimir (((LinearMap.mul R T).compl₁₂ φ.toLinearMap f).flip) a
  rw [← sub_zero (quad b c f a - _), ← sub_eq_zero.mpr hc,
    quad_apply, quad_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (I*I).sum_mem fun i _ ↦ ?_
  convert Ideal.mul_mem_mul (hf (c i))
    (I.sub_mem (hf (a * b i)) (I.mul_mem_left (φ a) (hf (b i)))) using 1
  rw [one_mul, map_mul φ, map_mul φ]
  ring

end Newton

open Curves

namespace Sheet

variable {L : Line ℚ} {A : Cover L} {T : Type} [CommRing T] [Algebra L.R T]

variable {S : Subring T} {y : T} {f : A →ₗ[L.R] T}
  {ι : Type} [Fintype ι] (F : A.Frame ι)

/-- A linear map lands in S upon scaling by the section factor y^n and a loss r. -/
def Bound (S : Subring T) (y r : T) (f : A →ₗ[L.R] T) : Prop :=
  ∀ {n : ℕ} {a : A}, a ∈ A.W n → r * (y ^ n * f a) ∈ S

theorem from_basis (hq : ∀ q, algebraMap L.R T (algebraMap ℚ L.R q) ∈ S)
    (hy : y ∈ S) (hx : y * algebraMap L.R T L.t ∈ S)
    {r : T} (h : ∀ i, r * (y ^ F.wt i * f (F i)) ∈ S) :
    Bound S y r f := by
  intro n a ha
  let w : A.W n := ⟨a,ha⟩
  change r * (y ^ n * f (w : A)) ∈ S
  rw [← (F.WBasis n).sum_repr w, Submodule.coe_sum, map_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine S.sum_mem fun ⟨i, j⟩ _ ↦ ?_
  rw [Submodule.coe_smul_of_tower, F.WBasis_apply]
  generalize (F.WBasis (n : ℤ)).repr w ⟨i,j⟩ = q
  change r * (y ^ n * f (q • ((algebraMap L.R A L.t) ^ (j:ℕ) * F i))) ∈ S
  have hj := j.isLt
  have hy' : y ^ n = y ^ F.wt i * y ^ (j:ℕ) * y ^ (n - (F.wt i + j)) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le (by omega)]
  rw [← IsScalarTower.algebraMap_smul L.R q, ← map_pow, ← Algebra.smul_def,
    map_smul, map_smul, Algebra.smul_def, Algebra.smul_def, map_pow, hy']
  convert S.mul_mem (S.mul_mem (hq q) (h i))
    (S.mul_mem (S.pow_mem hx (j:ℕ)) (S.pow_mem hy (n - (F.wt i + j)))) using 1
  rw [mul_pow y]
  ring

variable {J : T} (hJ : J = y ^ (L.d.natDegree + 1) *
    algebraMap L.R T (algebraMap ℚ[X] L.R L.d))
include hJ

theorem quad {b : ℕ} (hf : Bound S y (J^b) f) :
    Bound S y (J^(b+b+1)) (Newton.quad F.toBasis (A.traceDual F.toBasis) f) := by
  intro n a ha
  rw [Newton.quad_apply, Finset.mul_sum, Finset.mul_sum]
  refine S.sum_mem fun i _ ↦ ?_
  have hi := F.wt_le i
  have hc := hf (n := L.d.natDegree + 1 - F.wt i)
    (by rw [Int.natCast_sub (by omega)]; exact F.d_traceDual_W i)
  have hb := hf (n := n + F.wt i)
    (by rw [Nat.cast_add]; exact Cover.mul_mem_W ha (F.mem_W i))
  rw [← IsScalarTower.algebraMap_smul L.R, map_smul, Algebra.smul_def] at hc
  convert S.mul_mem hc hb using 1
  rw [mul_mul_mul_comm (J^b), mul_mul_mul_comm (y ^ (_ - _)), ← pow_add y,
    show L.d.natDegree + 1 - F.wt i + (n + F.wt i) = L.d.natDegree + 1 + n by omega, hJ]
  ring

theorem step (hj : J ∈ S) {b : ℕ} (hf : Bound S y (J^b) f) :
    Bound S y (J^(b+(b+b+1))) (Newton.step F.toBasis (A.traceDual F.toBasis) f) := by
  intro n a ha
  rw [Newton.step_apply, mul_add, mul_add, pow_add]
  refine S.add_mem ?_ ?_
  · rw [mul_assoc]
    exact S.mul_mem (S.pow_mem hj _) (quad F hJ hf ha)
  · have h := quad F hJ hf (n := 0) A.one_mem_W
    rw [pow_zero, one_mul] at h
    convert S.mul_mem (hf ha) (S.sub_mem (S.pow_mem hj (b+b+1)) h) using 1
    ring

def cost : ℕ → ℕ
  | 0 => 0
  | l+1 => let b := cost l; b+(b+b+1)

theorem from_lifts (φ : A →ₐ[L.R] T) (hj : J ∈ S)
    (hq : ∀ q, algebraMap L.R T (algebraMap ℚ L.R q) ∈ S)
    (hy : y ∈ S) (hx : y * algebraMap L.R T L.t ∈ S) (hyu : IsUnit y)
    (I : Ideal T) (l : ℕ) (hl : I ^ l = ⊥)
    (hlift : ∀ i, ∃ t ∈ S, t - y ^ F.wt i * φ (F i) ∈ I) :
    Bound S y (J ^ cost l) φ.toLinearMap := by
  suffices h : ∀ k, ∃ f : A →ₗ[L.R] T, Bound S y (J ^ cost k) f ∧
      ∀ a, f a - φ a ∈ I ^ (k+1) by
    obtain ⟨f,hb,hf⟩ := h l
    intro n a ha
    have he := Ideal.pow_le_pow_right l.le_succ (hf a)
    rw [hl, Ideal.mem_bot, sub_eq_zero] at he
    simpa [he] using hb ha
  intro k
  induction k with
  | zero =>
    choose t ht he using hlift
    let v i := (↑(hyu.unit ^ F.wt i)⁻¹ : T)
    have hv i : v i * y ^ F.wt i = 1 := by
      simpa [v] using (hyu.unit ^ F.wt i).inv_mul
    refine ⟨F.toBasis.constr T (fun i ↦ v i * t i), from_basis F hq hy hx (fun i ↦ ?_), ?_⟩
    · rw [Basis.constr_basis, cost, pow_zero, one_mul, ← mul_assoc,
        mul_comm _ (v i), hv, one_mul]
      exact ht i
    · intro a
      rw [zero_add, pow_one, ← F.toBasis.sum_repr a, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine I.sum_mem fun i _ ↦ ?_
      rw [map_smul, map_smul, ← smul_sub, Algebra.smul_def, Basis.constr_basis]
      apply I.mul_mem_left
      have hz := I.mul_mem_left (v i) (he i)
      rwa [mul_sub, ← mul_assoc, hv, one_mul] at hz
  | succ k ih =>
    obtain ⟨f,hb,hf⟩ := ih
    refine ⟨_, step F hJ hj hb, fun a ↦ ?_⟩
    apply Ideal.pow_le_pow_right (show k+1+1 ≤ (k+1)+(k+1) by omega)
    rw [pow_add]
    exact Newton.step_precision _ (A.dual _) φ _ hf a

omit hJ in
theorem in_valuation {K : Type} [Field K] [Algebra L.R K] (W : ValuationSubring K)
    (hq : ∀ q, algebraMap L.R K (algebraMap ℚ L.R q) ∈ W)
    {y : K} (hy : y ∈ W) (hx : y * algebraMap L.R K L.t ∈ W)
    (φ : A →ₐ[L.R] K) (i : ι) : y ^ F.wt i * φ (F i) ∈ W := by
  let u j := y ^ F.wt j * φ (F j)
  obtain ⟨j,-,hj⟩ := Finset.exists_max_image Finset.univ (fun j ↦ W.valuation (u j))
    ⟨i,Finset.mem_univ _⟩
  rw [← W.valuation_le_one_iff]
  apply le_trans (hj _ (Finset.mem_univ i))
  by_cases h : u j = 0
  · simp [h]
  have hb : Bound W.toSubring y (u j)⁻¹ φ.toLinearMap := by
    refine from_basis F hq hy hx fun k ↦ ?_
    change (u j)⁻¹ * u k ∈ W
    rw [← W.valuation_le_one_iff, map_mul, map_inv₀,
      inv_mul_le_one₀ (pos_iff_ne_zero.mpr (by simpa))]
    exact hj k (Finset.mem_univ _)
  rw [W.valuation_le_one_iff]
  have hm := hb (n := F.wt j + F.wt j) (a := F j * F j)
    (by rw [Nat.cast_add]; exact Cover.mul_mem_W (F.mem_W _) (F.mem_W _))
  rw [AlgHom.toLinearMap_apply, map_mul, pow_add, mul_mul_mul_comm, inv_mul_cancel_left₀ h] at hm
  exact hm

end Sheet

theorem rz_clear {K : Type*} [Field K] [CharZero K] (z a : K)
    (h : ∀ V : ValuationSubring K, z ∈ V → (∀ q : ℚ, (q:K) ∈ V) → a ∈ V) :
    ∃ n : ℕ+, (n:ℕ) * a ∈ RZ.regular (RZ.basic z) := by
  refine (RZ.isCompact_basic z).elim_directed_cover
    (fun n : ℕ+ ↦ RZ.basic ((n:ℕ) * a)) (fun _ ↦ RZ.isOpen_basic _) ?_ ?_
  · intro v hv
    refine Set.mem_iUnion.mpr ?_
    let S : Subring K :=
      { carrier := {x | ∃ n : ℕ+, (n:ℕ) * x ∈ v.ring}
        zero_mem' := ⟨1,by simp⟩
        one_mem' := ⟨1,by simp⟩
        neg_mem' := fun ⟨n,hn⟩ ↦ ⟨n,by rw [mul_neg]; exact neg_mem hn⟩
        mul_mem' := fun ⟨n,hn⟩ ⟨m,hm⟩ ↦ ⟨n*m,by
          rw [PNat.mul_coe, Nat.cast_mul, mul_mul_mul_comm]
          exact mul_mem hn hm⟩
        add_mem' := fun ⟨n,hn⟩ ⟨m,hm⟩ ↦ ⟨n*m,by
          rw [PNat.mul_coe, Nat.cast_mul, mul_assoc, mul_add, mul_add,
            mul_left_comm (↑(n:ℕ):K)]
          exact add_mem (mul_mem (natCast_mem v.ring _) hn)
            (mul_mem (natCast_mem v.ring _) hm)⟩ }
    have le : v.ring.toSubring ≤ S := fun x hx ↦ ⟨1, by simpa⟩
    apply h ⟨S, fun x ↦ (v.ring.mem_or_inv_mem x).imp (@le _) (@le _)⟩ (le hv)
    intro q
    refine ⟨⟨q.den,q.den_pos⟩, ?_⟩
    change (q.den:K) * (q:K) ∈ v.ring
    rw [Rat.cast_def, mul_div_cancel₀ _ (by simp)]
    exact intCast_mem v.ring _
  · intro n m
    suffices h' : ∀ i j : ℕ+, RZ.basic ((j:ℕ) * a) ⊆ RZ.basic (((i*j:ℕ+):ℕ) * a) from
      ⟨n*m, by rw [mul_comm n]; exact h' m n, h' n m⟩
    intro i j x hx
    rw [PNat.mul_coe, Nat.cast_mul, mul_assoc]
    exact mul_mem (natCast_mem x.ring _) hx

namespace PX.Disc

variable {p : ℕ} [Fact p.Prime] {L : Line ℚ} {A : Cover L} {l : ℕ}
    {R : Type} [NormedCommRing R] [Algebra ℚ R] (Z : Disc p l R)

/-- Growth of sheet evaluation. -/
theorem sheet (u : A →ₐ[L.R] D) (ev : A →+* (Probe p → R)) (ht : ev A.t = Z.x)
    (hl : ∀ a (σ : Probe p), Z.θ (ev a σ) = σ (u a))
    {n : ℕ} {a : A} (ha : a ∈ A.W n) :
    Z.Growth L.d (Sheet.cost l) n (ev a) := by
  let T := Probe p → R
  let : Algebra L.R T := (ev.comp (algebraMap L.R A)).toAlgebra
  let φ : A →ₐ[L.R] T := { ev with commutes' := fun _ ↦ rfl }
  have ht' : algebraMap L.R T L.t = Z.x := ht
  have hq (q) : algebraMap L.R T (algebraMap ℚ L.R q) = algebraMap ℚ T q :=
    DFunLike.congr_fun (Subsingleton.elim
      ((algebraMap L.R T).comp (algebraMap ℚ L.R)) _) q
  have hd : algebraMap L.R T (algebraMap ℚ[X] L.R L.d) = Z.eval L.d := by
    refine DFunLike.congr_fun (show (algebraMap L.R T).comp _ = Z.eval.toRingHom from ?_) L.d
    refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) (ht'.trans (aeval_X _).symm)
  let θ : T →+* Probe p → PX.C p :=
    RingHom.pi fun σ ↦ Z.θ.comp (Pi.evalRingHom _ σ)
  have hθ : RingHom.ker θ ^ l = ⊥ := ideal_pow_zero _ _ fun t h ↦
    funext fun σ ↦ Z.nil _ (congrFun (RingHom.mem_ker.mp h) σ)

  have main (d : Side) (Y : D) (y : T) (S : Subalgebra ℚ T)
      (hY : ∀ V : ValuationSubring D, d.coord ∈ V → Y ∈ V ∧ Y * Xd ∈ V)
      (hY' : ∀ σ : Probe p, θ y σ = σ Y)
      (hy : y ∈ S) (hx : y * Z.x ∈ S) (hyu : IsUnit y)
      (lift : ∀ t ∈ RZ.regular d.disc, ∃ f ∈ S, ∀ σ : Probe p, θ f σ = σ t)
      (J : T) (hJ : J = y ^ (L.d.natDegree + 1) * Z.eval L.d) (hj : J ∈ S) :
      J ^ Sheet.cost l * (y ^ n * ev a) ∈ S := by
    let F := A.frame
    rw [← hd] at hJ
    rw [← ht'] at hx
    refine Sheet.from_lifts F hJ φ (S := S.toSubring) hj (fun q ↦ ?_) hy hx hyu _ _ hθ ?_ ha
    · rw [hq]; exact S.algebraMap_mem _
    intro i
    obtain ⟨m, hm⟩ := rz_clear d.coord (Y ^ F.wt i * u (F i)) (by
      intro V hv hq
      refine Sheet.in_valuation F V (fun q ↦ ?_) (hY V hv).1
        (by rw [map_td]; exact (hY V hv).2) u i
      simpa using hq q)
    obtain ⟨f,hf,he⟩ := lift _ hm
    refine ⟨_, S.mul_mem (S.algebraMap_mem ((m:ℕ):ℚ)⁻¹) hf, ?_⟩
    rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_mul, map_mul, map_pow]
    funext σ
    have hc : θ (algebraMap ℚ T ((m:ℕ):ℚ)⁻¹) σ = ((m:ℕ) : PX.C p)⁻¹ := by
      let g := ((Pi.evalRingHom _ σ).comp θ).comp (algebraMap ℚ T)
      show g _ = _
      rw [map_inv₀, map_natCast]
    rw [Pi.mul_apply, Pi.mul_apply, Pi.pow_apply, he, hc, map_mul, map_natCast,
      inv_mul_cancel_left₀ (by simp), map_mul, map_pow, hY']
    rw [← hl]
    rfl

  constructor
  · simpa only [one_pow, one_mul] using main .left 1 1 Z.left (by simp [Side.coord]) (by simp)
      Z.left.one_mem (by rw [one_mul]; exact Z.x_left) isUnit_one
      Z.lift_left _ (by simp) (Z.eval_left L.d)
  · refine main .right Xd⁻¹ Z.y Z.right (by simp [Side.coord]) ?_
      Z.y_right (by rw [Z.yx]; exact Z.right.one_mem)
      ⟨⟨_,_,Z.yx,Z.mul⟩,rfl⟩ Z.lift_right _ rfl (Z.rev_right L.d)
    intro σ
    rw [map_inv₀, probe_X]
    apply eq_inv_of_mul_eq_one_left
    rw [← Z.θ_x σ]
    change Z.θ (Z.y σ) * _ = _
    rw [← map_mul, ← Pi.mul_apply, Z.yx, Pi.one_apply, map_one]

end PX.Disc
end OAI.NumberTheory.Transcendence.Deep
