module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.OrdersDefs

/-! # Order calculation on a fixed support -/

@[expose] public section

noncomputable section

open CategoryTheory OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Orders

variable {k : Type} [CommRing k] {D : Display k} {P : Type} {L : Orders D P}
variable {s t r : L.S} {p q : P} {X Y Z : D.Test}

lemma Fits.mono (hp : L.Fits s p) (h : s ≤ t) : L.Fits t p :=
  le_trans hp h

lemma fits_support (L : Orders D P) (p : P) : L.Fits (L.support p) p := le_rfl

section

variable [Zero P] {x y : L.O s X}

lemma Bound.add (hx : L.Bound s p X x) (hy : L.Bound s p X y) :
    L.Bound s p X (x + y) := by
  refine ⟨hx.fit, ?_⟩
  rw [map_add, ← Frac.mem_colon]
  exact Submodule.add_mem _ hx.mult hy.mult

lemma Bound.neg (hx : L.Bound s p X x) : L.Bound s p X (-x) := by
  refine ⟨hx.fit, ?_⟩
  rw [map_neg, ← Frac.mem_colon]
  exact Submodule.neg_mem _ hx.mult

lemma Bound.zero (hp : L.Fits s p) : L.Bound s p X 0 := by
  refine ⟨hp, ?_⟩
  rw [map_zero, ← Frac.mem_colon]
  exact Submodule.zero_mem _

end

variable [AddCommGroup P] [Module ℝ P] [Lattice P] [L.Law]

lemma Fits.zero : L.Fits s 0 := Law.zero_fits _

lemma Fits.add (hp : L.Fits s p) (hq : L.Fits s q) : L.Fits s (p + q) :=
  Law.add_fits hp hq

lemma Fits.smul (hp : L.Fits s p) (c : ℝ) : L.Fits s (c • p) :=
  Law.smul_fits c hp

lemma Fits.neg (hp : L.Fits s p) : L.Fits s (-p) := by simpa using hp.smul (-1)

lemma Fits.sub (hp : L.Fits s p) (hq : L.Fits s q) : L.Fits s (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

lemma Fits.nsmul (hp : L.Fits s p) (n : ℕ) : L.Fits s (n • p) := by
  simpa only [Nat.cast_smul_eq_nsmul] using hp.smul n

lemma Fits.of_abs_le (hp : L.Fits s p) (h : |q| ≤ |p|) : L.Fits s q :=
  Law.fits_abs_le hp h

lemma Fits.abs [IsOrderedAddMonoid P] (hp : L.Fits s p) : L.Fits s |p| :=
  hp.of_abs_le (by simp)

lemma Fits.ideal_add (hp : L.Fits s p) (hq : L.Fits s q) :
    L.ideal s (p + q) = L.ideal s p * L.ideal s q :=
  Law.ideal_add hp hq

lemma Fits.ideal_mul_M (hp : L.Fits s p) :
    L.ideal s p * L.M s = L.ideal s p := by
  simpa using (hp.ideal_add Fits.zero).symm

lemma Fits.M_mul_ideal (hp : L.Fits s p) :
    L.M s * L.ideal s p = L.ideal s p := by
  rw [mul_comm, hp.ideal_mul_M]

lemma Fits.mul_mem (hp : L.Fits s p) (hq : L.Fits s q)
    {x y} (hx : x ∈ (L.ideal s p).on X) (hy : y ∈ (L.ideal s q).on X) :
    x * y ∈ (L.ideal s (p + q)).on X := by
  rw [hp.ideal_add hq]
  exact Frac.mul_mem_mul hx hy

lemma Fits.pow_mem (hp : L.Fits s p) {x} (hx : x ∈ (L.ideal s p).on X)
    {n : ℕ} (hn : 0 < n) :
    x ^ n ∈ (L.ideal s (n • p)).on X := by
  induction n, hn using Nat.le_induction with
  | base => simpa
  | succ n _ ih =>
    rw [pow_succ, succ_nsmul]
    exact (hp.nsmul n).mul_mem hp ih hx

variable {x y : L.O s X}

lemma Bound.mono (hx : L.Bound s p X x) (hq : L.Fits s q) (h : q ≤ p) :
    L.Bound s q X x :=
  ⟨hq, hx.mult.mono le_rfl (Law.ideal_anti hq hx.fit h)⟩

lemma Bound.of_mem (hp : L.Fits s p) (hx : Reg.val x ∈ (L.ideal s p).on X) :
    L.Bound s p X x :=
  ⟨hp, Frac.Multiplies.of_mem hx hp.ideal_mul_M.le⟩

lemma Bound.one : L.Bound s 0 X 1 := by
  refine ⟨.zero, ?_⟩
  rw [map_one]
  exact .one le_rfl

lemma Bound.inc (a : X.base.unop) : L.Bound s 0 X (L.inc s X a) := by
  refine ⟨.zero, ?_⟩
  rw [Orders.inc, Reg.val_inc]
  exact .of_mem (Frac.algebraMap_mem_one a) (one_mul _).le

lemma Bound.of_full (hp : L.Fits s p) (h : (L.patch s).on X = ⊤) :
    L.Bound s p X 1 := by
  apply Bound.of_mem hp
  rw [map_one]
  exact Law.full h hp

lemma Bound.shift (hx : L.Bound s p X x) (hq : L.Fits s q) :
    (L.ideal s q).Multiplies (L.ideal s (p + q)) X (Reg.val x) := by
  have := hx.mult.mul_right (L.ideal s q)
  rwa [hq.M_mul_ideal, ← hx.fit.ideal_add hq] at this

lemma Bound.mul_mem (hx : L.Bound s p X x) (hq : L.Fits s q)
    (hy : Reg.val y ∈ (L.ideal s q).on X) :
    Reg.val (x * y) ∈ (L.ideal s (p + q)).on X := by
  rw [map_mul]
  exact (hx.shift hq).mul_mem hy

lemma Bound.mul (hx : L.Bound s p X x) (hy : L.Bound s q X y) :
    L.Bound s (p + q) X (x * y) := by
  refine ⟨hx.fit.add hy.fit, ?_⟩
  rw [mul_comm, map_mul]
  exact hy.mult.mul (hx.shift hy.fit)

lemma Bound.pow (hx : L.Bound s p X x) (n : ℕ) :
    L.Bound s (n • p) X (x ^ n) := by
  induction n with
  | zero => rw [_root_.zero_smul, pow_zero]; exact .one
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul hx

end OAI.NumberTheory.Langlands.HeckeLFunctions.Orders

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Orders

variable {k : Type} [CommRing k] {D : Display k} {P : Type} {L : Orders D P}
variable {s t r : L.S} {p q : P} {X Y Z : D.Test}

variable [AddCommGroup P] [Module ℝ P]
variable {N : ℝ} {e d : P} {u v : (L.O s X)ˣ}

private lemma shift_sub {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]
    {x y z w : G} (h : x - y ≤ z - w) : x - z ≤ y - w := by
  rwa [sub_le_sub_iff, add_comm y, ← sub_le_sub_iff]

namespace Test

lemma congr (hu : L.Test s X N p e u) (hp : p = q) (he : e = d) :
    L.Test s X N q d u := hp ▸ he ▸ hu

lemma change (hu : L.Test s X N p e u) {M : ℝ} (hq : L.Fits s q) (hd : L.Fits s d)
    (h : N • p = M • q) (h' : N • e = M • d) :
    L.Test s X M q d u where
  fit := hq
  fit_err := hd
  pos := by simpa only [smul_sub, h, h'] using hu.pos
  neg := by simpa only [smul_sub, smul_neg, h, h'] using hu.neg

variable [Lattice P] [L.Law]

lemma inv (hu : L.Test s X N p e u) : L.Test s X N (-p) e u⁻¹ where
  fit := hu.fit.neg
  fit_err := hu.fit_err
  pos := hu.neg
  neg := by simpa only [neg_neg, inv_inv] using hu.pos

lemma one : L.Test s X N 0 0 1 where
  fit := .zero
  fit_err := .zero
  pos := by rw [sub_zero, smul_zero]; exact .one
  neg := by rw [sub_zero, neg_zero, smul_zero]; exact .one

lemma inc (a : X.base.unopˣ) : L.Test s X N 0 0 (unitsMap (L.inc s X) a) where
  fit := .zero
  fit_err := .zero
  pos := by
    rw [sub_zero, smul_zero]
    exact .inc _
  neg := by
    rw [sub_zero, neg_zero, smul_zero, ← map_inv]
    exact .inc _

lemma mul (hu : L.Test s X N p e u) (hv : L.Test s X N q d v) :
    L.Test s X N (p + q) (e + d) (u * v) where
  fit := hu.fit.add hv.fit
  fit_err := hu.fit_err.add hv.fit_err
  pos := by
    rw [add_sub_add_comm, smul_add]
    exact hu.pos.mul hv.pos
  neg := by
    rw [neg_add, add_sub_add_comm, smul_add, mul_inv]
    exact hu.neg.mul hv.neg

lemma mul_inc (hu : L.Test s X N p e u) (a : X.base.unopˣ) :
    L.Test s X N p e (u * unitsMap (L.inc s X) a) := by
  simpa only [add_zero] using hu.mul (.inc a)

lemma pow (hu : L.Test s X N p e u) (n : ℕ) :
    L.Test s X (n * N) p e (u ^ n) where
  fit := hu.fit
  fit_err := hu.fit_err
  pos := by
    rw [mul_smul, Nat.cast_smul_eq_nsmul]
    exact hu.pos.pow _
  neg := by
    rw [mul_smul, Nat.cast_smul_eq_nsmul, ← inv_pow]
    exact hu.neg.pow _

private lemma scale_nn (hu : L.Test s X N p e u) {n : ℤ} (hn : 0 ≤ n)
    {M a : ℝ} (h : n * N = M * a) :
    L.Test s X M (a • p) (a • e) (u ^ n) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [Int.cast_natCast] at h
  rw [zpow_natCast]
  exact (hu.pow n).change (hu.fit.smul _) (hu.fit_err.smul _)
    (by rw [h, mul_smul M]) (by rw [h, mul_smul M])

lemma scale (hu : L.Test s X N p e u) (hN : 0 < N) {M : ℝ} (hM : 0 ≤ M)
    {n : ℤ} {a : ℝ} (h : n * N = M * a) :
    L.Test s X M (a • p) (|a| • e) (u ^ n) := by
  rcases le_total 0 a with ha | ha
  · have : (0 : ℝ) ≤ n :=
      nonneg_of_mul_nonneg_left (h.ge.trans' (mul_nonneg hM ha)) hN
    rw [abs_of_nonneg ha]
    exact hu.scale_nn (by exact_mod_cast this) h
  · have h' : ((-n : ℤ) : ℝ) * N = M * -a := by
      rw [Int.cast_neg, neg_mul, h, mul_neg]
    have hn : (0 : ℝ) ≤ ((-n : ℤ) : ℝ) :=
      nonneg_of_mul_nonneg_left (h'.ge.trans' (mul_nonneg hM (neg_nonneg.mpr ha))) hN
    rw [abs_of_nonpos ha]
    simpa only [zpow_neg, inv_inv, neg_smul, neg_neg] using
      (hu.scale_nn (by exact_mod_cast hn) h').inv

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma weaken (hu : L.Test s X N p e u) (hN : 0 ≤ N)
    (hq : L.Fits s q) (hd : L.Fits s d) (h : |p - q| + e ≤ d) :
    L.Test s X N q d u where
  fit := hq
  fit_err := hd
  pos := by
    apply hu.pos.mono ((hq.sub hd).smul _)
    apply smul_le_smul_of_nonneg_left _ hN
    have : q - p ≤ d - e := by
      rw [← neg_sub p q]
      exact (neg_le_abs _).trans (le_sub_iff_add_le.mpr h)
    exact shift_sub this
  neg := by
    apply hu.neg.mono ((hq.neg.sub hd).smul _)
    apply smul_le_smul_of_nonneg_left _ hN
    apply shift_sub
    rw [neg_sub_neg]
    exact (le_abs_self _).trans (le_sub_iff_add_le.mpr h)

lemma mono (hu : L.Test s X N p e u) (hN : 0 ≤ N) (hd : L.Fits s d) (h : e ≤ d) :
    L.Test s X N p d u :=
  hu.weaken hN hu.fit hd (by simpa)

lemma one_of_le (hp : L.Fits s p) (he : L.Fits s e) (h : |p| ≤ e) (hN : 0 ≤ N) :
    L.Test s X N p e 1 :=
  one.weaken hN hp he (by simpa)

end Test

end OAI.NumberTheory.Langlands.HeckeLFunctions.Orders
