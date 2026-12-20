module
public import Mathlib.Algebra.Group.Pi.Units
public import OAI.NumberTheory.ShaAV.MX.Cut
public import OAI.NumberTheory.ShaAV.MX.Bridge.Record
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Record

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC MvPolynomial

variable {p : Nat.Primes} {I σ : Type*} {K : Amb} {e : ℂ ≃+* Cp p}
  {Y : I → Polynomial ℂ} {k : ℕ}

local notation "v" => World.v (World.fin e)
local notation "PS" => PowerSeries ℂ

/-- Families of series recorded to every order. -/
def full (K : Amb) (e : ℂ ≃+* Cp p) (Y : I → Polynomial ℂ) : Subring (I → PS) where
  carrier := {x | ∀ k, (fun i ↦ Jet.psCut k (x i)) ∈ cuts K e Y k}
  add_mem' {x y} hx hy k := by
    simp only [Pi.add_apply, map_add]
    exact add_mem (hx k) (hy k)
  mul_mem' {x y} hx hy k := by
    simp only [Pi.mul_apply, map_mul]
    exact mul_mem (hx k) (hy k)
  neg_mem' {x} hx k := by
    simp only [Pi.neg_apply, map_neg]
    exact neg_mem (hx k)
  zero_mem' k := by simp only [Pi.zero_apply, map_zero]; exact zero_mem _
  one_mem' k := by simp only [Pi.one_apply, map_one]; exact one_mem _

lemma full_const {a : ℂ} (ha : a ∈ slice K e) :
    (fun _ ↦ PowerSeries.C a) ∈ full K e Y := by
  intro k
  simp only [Jet.psCut_C]
  exact cuts_const ha

lemma full_poly {f : Polynomial ℂ} (h : f ∈ polys (slice K e)) :
    (fun i ↦ (f.comp (Y i) : PS)) ∈ full K e Y :=
  fun _ ↦ ⟨f, h, fun _ ↦ Jet.psCut_coe _⟩

lemma full_cc {x : I → PS} (hx : x ∈ full K e Y) :
    (fun i ↦ PowerSeries.constantCoeff (x i)) ∈ terms K e (tip Y) := by
  simpa using cuts_aug (hx 1)

private lemma cuts_zero (x : I → Jet 0 ℂ) : x ∈ cuts K e Y 0 := by
  rw [show x = 0 by ext i n; exact Fin.elim0 n]
  exact zero_mem _

lemma full_unit [Finite I] (hy : ∀ i, Y i ∈ polys (slice K e))
    (x : full K e Y) (hx : ∀ i, v (PowerSeries.constantCoeff (x.val i)) = 1) :
    IsUnit x := by
  have hu : IsUnit x.val := Pi.isUnit_iff.mpr fun i ↦ by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, ← (v).pos_iff, hx]
    exact one_pos
  obtain ⟨y, h⟩ := isUnit_iff_exists_inv.mp hu
  suffices y ∈ full K e Y from IsUnit.of_mul_eq_one ⟨y, this⟩ (Subtype.ext h)
  intro k
  rcases eq_or_ne k 0 with rfl | hk
  · exact cuts_zero _
  haveI : NeZero k := ⟨hk⟩
  let z : cuts K e Y k := ⟨_, x.property k⟩
  have hz : IsUnit z := cuts_unit hy z (by simpa [z])
  obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.mp hz
  have hEq : (fun i ↦ Jet.psCut k (y i)) = r.val := by
    apply (hz.map (cuts K e Y k).subtype).mul_left_cancel
    change _ = (z * r).val
    rw [hr]
    funext i
    change Jet.psCut k (x.val i) * _ = 1
    rw [← map_mul, show x.val i * y i = 1 from congrFun h i, map_one]
  exact hEq.symm ▸ r.property

section
variable {R : Type*} [CommRing R]

lemma pi_sum_mem {ι : Type*} {S : Subring (I → R)} {s : Finset ι} {f : I → ι → R}
    (h : ∀ j ∈ s, (fun i ↦ f i j) ∈ S) :
    (fun i ↦ ∑ j ∈ s, f i j) ∈ S := by
  rw [show (fun i ↦ ∑ j ∈ s, f i j) = ∑ j ∈ s, fun i ↦ f i j by ext; simp]
  exact sum_mem h

lemma pi_prod_mem {ι : Type*} {S : Subring (I → R)} {s : Finset ι} {f : I → ι → R}
    (h : ∀ j ∈ s, (fun i ↦ f i j) ∈ S) :
    (fun i ↦ ∏ j ∈ s, f i j) ∈ S := by
  rw [show (fun i ↦ ∏ j ∈ s, f i j) = ∏ j ∈ s, fun i ↦ f i j by ext; simp]
  exact prod_mem h

lemma pi_aeval_mem [Algebra ℂ R] {S : Subring (I → R)}
    {f : MvPolynomial σ ℂ}
    (hf : ∀ d, (fun _ ↦ algebraMap ℂ R (f.coeff d)) ∈ S)
    {x : I → σ → R} (hx : ∀ j, (fun i ↦ x i j) ∈ S) :
    (fun i ↦ aeval (x i) f) ∈ S := by
  rw [f.as_sum]
  simp only [map_sum, aeval_monomial, Finsupp.prod]
  exact pi_sum_mem fun d _ ↦ mul_mem (hf d)
    (pi_prod_mem fun j _ ↦ pow_mem (hx j) _)

private lemma square_step [Algebra ℂ R] [Fintype σ]
    (y d : σ → R) (h : ∀ i j, d i * d j = 0) (f : MvPolynomial σ ℂ) :
    aeval (y + d) f = aeval y f + ∑ i, aeval y (pderiv i f) * d i := by
  classical
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add f g ihf ihg =>
    simp only [map_add, ihf, ihg, add_mul, Finset.sum_add_distrib]
    abel
  | mul_X f j ih =>
    rw [map_mul, ih, aeval_X, Pi.add_apply]
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X,
      add_mul, Finset.sum_add_distrib, apply_ite (aeval y), map_zero,
      mul_ite, mul_zero, mul_one, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hn : (∑ i, aeval y (pderiv i f) * d i) * d j = 0 := by
      simp [Finset.sum_mul, mul_assoc, h]
    have he : (∑ i, aeval y (pderiv i f) * d i) * y j =
        ∑ i, aeval y (pderiv i f) * y j * d i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linear_combination hn + he

end

variable [Finite I] [Fintype σ] [DecidableEq σ]

private lemma solve [NeZero k] (hy : ∀ i, Y i ∈ polys (slice K e))
    (m : I → Matrix σ σ (Jet k ℂ))
    (hm : ∀ a b, (fun i ↦ m i a b) ∈ cuts K e Y k)
    (hd : ∀ i, v ((Jet.augmentation k).mapMatrix (m i)).det = 1)
    (x : I → σ → Jet k ℂ)
    (hx : ∀ a, (fun i ↦ (m i).mulVec (x i) a) ∈ cuts K e Y k)
    (a : σ) :
    (fun i ↦ x i a) ∈ cuts K e Y k := by
  have hi (i) : IsUnit (m i) := by
    rw [Matrix.isUnit_iff_isUnit_det, Jet.unit, ← Jet.augmentation_eq,
      RingHom.map_det, isUnit_iff_ne_zero, ← (v).pos_iff, hd]
    exact one_pos
  have h : (fun i ↦ (Ring.inverse (m i)).mulVec ((m i).mulVec (x i)) a) ∈ cuts K e Y k := by
    simp only [Matrix.mulVec, dotProduct]
    apply pi_sum_mem
    intro b _
    exact mul_mem (show _ ∈ cuts K e Y k from Record.inverse m hy hm hd a b) (hx b)
  simpa only [Matrix.mulVec_mulVec, fun i ↦ Ring.inverse_mul_cancel _ (hi i), Matrix.one_mulVec] using h

/-- Lift through a square implicit system. -/
theorem through_implicit (hy : ∀ i, Y i ∈ polys (slice K e))
    (F : σ → MvPolynomial σ ℂ) (hF : ∀ a d, (F a).coeff d ∈ slice K e)
    (x : I → σ → PS)
    (hzero : ∀ a, (fun i ↦ PowerSeries.constantCoeff (x i a)) ∈ terms K e (tip Y))
    (hdet : ∀ i, v (Matrix.of fun a b ↦
      MvPolynomial.eval (fun j ↦ PowerSeries.constantCoeff (x i j)) (pderiv b (F a))).det = 1)
    (hout : ∀ a, (fun i ↦ aeval (x i) (F a)) ∈ full K e Y)
    (a : σ) :
    (fun i ↦ x i a) ∈ full K e Y := by
  intro n
  dsimp only
  induction n generalizing a with
  | zero => exact cuts_zero _
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · obtain ⟨y, hy, h⟩ := terms_lift (k := 1) (hzero a)
      suffices (fun i ↦ Jet.psCut 1 (x i a)) = y by rwa [this]
      ext i j
      rw [Subsingleton.elim j 0, ← Jet.augmentation_eq, ← Jet.augmentation_eq, h,
        Jet.augmentation_psCut]
    haveI : NeZero n := ⟨hn⟩
    choose f hf he using ih
    let y (i) (j) : PS := (f j).comp (Y i)
    have same (i) (j) : Jet.psCut n (x i j) = Jet.psCut n (y i j) := by
      simpa [y] using he j i
    let cut := Jet.psCut (R := ℂ) (n+1)
    let Y' (i) (j) := cut (y i j)
    let D (i) (j) := cut (x i j) - Y' i j
    have hY (j) : (fun i ↦ Y' i j) ∈ cuts K e Y (n+1) :=
      (full_poly (hf j)) _
    have hD (i) (a b) : D i a * D i b = 0 := by
      dsimp only [D, Y', cut]
      rw [← map_sub, ← map_sub, ← map_mul, Jet.psCut_eq_zero]
      apply dvd_trans (pow_dvd_pow PowerSeries.X (show n+1 ≤ n+n by omega))
      rw [pow_add]
      apply mul_dvd_mul <;> rw [← Jet.psCut_eq_zero, map_sub, same, sub_self]
    have haug (i) (j) :
        Jet.augmentation (n+1) (Y' i j) = PowerSeries.constantCoeff (x i j) := by
      simpa [Y', cut] using congrArg (Jet.augmentation n) (same i j).symm
    suffices (fun i ↦ D i a) ∈ cuts K e Y (n+1) by
      simpa only [Pi.add_def, D, sub_add_cancel] using add_mem this (hY a)
    let M (i) := Matrix.of fun a b ↦ aeval (Y' i) (pderiv b (F a))
    apply solve hy M _ _ D _ a
    · intro a b
      exact pi_aeval_mem (fun d ↦ cuts_const (by
        rw [coeff_pderiv]
        exact mul_mem (hF _ _) (add_mem (natCast_mem _ _) (one_mem _)))) hY
    · intro i
      rw [← hdet i]
      congr 2
      ext a b
      let u : Jet (n+1) ℂ →ₐ[ℂ] ℂ := {
        Jet.augmentation (n+1) with
        commutes' := Jet.augmentation_con _ }
      change u (aeval (Y' i) _) = _
      rw [← AlgHom.comp_apply, comp_aeval]
      simp [show ∀ j, u (Y' i j) = _ from haug i]
    · intro a
      have eq (i) : (M i).mulVec (D i) a =
          cut (aeval (x i) (F a)) - aeval (Y' i) (F a) := by
        rw [← AlgHom.comp_apply, comp_aeval,
          show (fun j ↦ cut (x i j)) = Y' i + D i by funext j; simp [D],
          square_step _ _ (hD i), add_sub_cancel_left]
        rfl
      simp only [eq]
      exact sub_mem ((hout a) _) (pi_aeval_mem (fun d ↦ cuts_const (hF a d)) hY)

end OAI.NumberTheory.ShaFiniteness.Jets.Record
