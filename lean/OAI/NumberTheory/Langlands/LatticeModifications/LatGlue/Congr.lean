module

public import OAI.NumberTheory.Langlands.AG.PerfectionBasic
public import OAI.NumberTheory.Langlands.AG.Away
public import OAI.NumberTheory.Langlands.WittVector.Unit
public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import OAI.NumberTheory.Langlands.TeichMul
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.Order.Filter.Finite

/-! # Congruences of matrices over Witt vectors, for patching -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.LatGlue
open AG _root_.WittVector WittVector Matrix

variable {k : Type} [CommRing k] {p n : ℕ} [Fact p.Prime] {A B C : CommAlgCat.{0} k}

abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

abbrev W (p n : ℕ) [Fact p.Prime] (A : CommAlgCat.{0} k) := Mat n (WittVector p A)

def w (f : A ⟶ B) : WittVector p A →+* WittVector p B :=
  WittVector.map f.hom.toRingHom

def res (f : A ⟶ B) : W p n A →+* W p n B := (w f).mapMatrix

variable {m : ℕ} {x y : W p n A}

@[simp] lemma w_teich (f : A ⟶ B) (s : A) :
    w f (teichmuller p s) = teichmuller p (f s) :=
  map_teichmuller ..

lemma w_comp (f : A ⟶ B) (g : B ⟶ C) (a : WittVector p A) :
    w g (w f a) = w (f ≫ g) a := rfl

lemma res_comp (f : A ⟶ B) (g : B ⟶ C) (x : W p n A) :
    res g (res f x) = res (f ≫ g) x := rfl

@[simp] lemma res_smul (f : A ⟶ B) (a : WittVector p A) (x : W p n A) :
    res f (a • x) = w f a • res f x := by
  ext i j : 1
  exact map_mul (w f) a (x i j)

def tr (m : ℕ) : W p n A →+* Mat n (TruncatedWittVector p m A) :=
  (truncate m).mapMatrix

lemma tr_iff : tr m x = tr m y ↔
    ∀ i j (l : Fin m), (x i j).coeff l = (y i j).coeff l := by
  constructor
  · intro h i j l
    exact congrArg (fun m ↦ (m i j).coeff l) h
  · intro h; ext i j l; exact h i j l

lemma ext_tr (h : ∀ m, tr (m+1) x = tr (m+1) y) : x = y := by
  ext i j l
  exact tr_iff.mp (h l) i j ⟨l, by omega⟩

lemma tr_le {m'} (hm : m' ≤ m) (h : tr m x = tr m y) :
    tr m' x = tr m' y :=
  tr_iff.mpr fun i j l ↦ tr_iff.mp h i j (l.castLE hm)

lemma tr_res (f : A ⟶ B) (h : tr m x = tr m y) :
    tr m (res f x) = tr m (res f y) :=
  tr_iff.mpr fun i j l ↦ congrArg f.hom (tr_iff.mp h i j l)

lemma tr_smul (a : WittVector p A) (x : W p n A) :
    tr m (a • x) = truncate m a • tr m x := by
  ext i j : 1
  exact map_mul (truncate m) a (x i j)

lemma exists_tr_lim (x : ℕ → W p n A)
    (h : ∀ m, tr (m+1) (x m) = tr (m+1) (x (m+1))) :
    ∃ y, ∀ m, tr (m+1) (x m) = tr (m+1) y := by
  refine ⟨of fun i j ↦ mk p (fun n ↦ (x n i j).coeff n), fun m ↦ ?_⟩
  refine tr_iff.mpr fun i j ⟨l,hl⟩ ↦ ?_
  change (x m i j).coeff l = (x l i j).coeff l
  have e : l ≤ m := by omega
  clear hl
  induction m, e using Nat.le_induction with
  | base => rfl
  | succ m hle ih => exact (tr_iff.mp (h m) i j ⟨l, by omega⟩).symm.trans (ih 0)

lemma isUnit_tr [ZeroCast k p] (h : tr 1 x = tr 1 y) : IsUnit x ↔ IsUnit y := by
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_coeff_zero]
  have e : truncate 1 x.det = truncate 1 y.det := by
    rw [RingHom.map_det, RingHom.map_det]; exact congrArg det h
  rw [show x.det.coeff 0 = y.det.coeff 0 from congrArg (TruncatedWittVector.coeff 0) e]

open Filter

private lemma lift_eventually (s : A) (x : AwayAlg s) (l : ℕ) (hl : 0 < l) :
    ∀ᶠ N : ℕ in atTop, ∃ a : A, toAway s a = ((toAway s s)^N)^l * x := by
  obtain ⟨n,a,e⟩ := IsLocalization.Away.surj s x
  filter_upwards [eventually_ge_atTop n] with N hN
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (hN.trans (Nat.le_mul_of_pos_right N hl))
  refine ⟨a*s^m, ?_⟩
  change x * (toAway s s)^n = toAway s a at e
  rw [map_mul, map_pow, ← e]
  rw [← pow_mul, hm, pow_add]
  rw [mul_assoc, mul_comm x]

lemma tr_lift (s : A) (x : W p n (AwayAlg s)) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ y : W p n A, tr m (res (toAway s) y) =
      tr m ((teichmuller p (toAway s s))^N • x) := by
  have h : ∀ᶠ N : ℕ in atTop, ∀ i j (l : Fin m), ∃ a : A, toAway s a =
      ((teichmuller p (toAway s s))^N * x i j).coeff l := by
    simp only [eventually_all, ← map_pow (teichmuller p), coeff_teichmuller_mul]
    exact fun i j l ↦ lift_eventually s _ _ (pow_pos (Fact.out : p.Prime).pos _)
  filter_upwards [h] with N hN
  choose a ha using hN
  refine ⟨of fun i j ↦ mk p fun l ↦ if hl : l < m then a i j ⟨l, hl⟩ else 0,
    tr_iff.mpr fun i j l ↦ ?_⟩
  change toAway s (if hl : (l : ℕ) < m then _ else _) = _
  rw [dite_eq_left l.isLt]; exact ha i j l

private lemma kill [IsReduced A] (s a b : A) (e : toAway s a = toAway s b) (l : ℕ)
    (hl : 0 < l) : s^l * a = s^l * b := by
  obtain ⟨⟨_,r,rfl⟩,h⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers s) (AwayAlg s)).mp e
  rw [← sub_eq_zero, ← mul_sub]
  have h' : s^r * (a-b) = 0 := by rw [mul_sub, sub_eq_zero]; exact h
  apply IsNilpotent.eq_zero
  refine ⟨r+1, ?_⟩
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le
    ((Nat.le_succ r).trans (Nat.le_mul_of_pos_left (r+1) hl))
  rw [mul_pow, ← pow_mul, hu, pow_add, pow_succ' (a-b)]
  rw [mul_mul_mul_comm, h', zero_mul]

lemma tr_kill [ZeroCast k p] [PerfectRing A p] (s : A)
    (h : tr m (res (toAway s) x) = tr m (res (toAway s) y)) :
    tr m (teichmuller p s • x) = tr m (teichmuller p s • y) := by
  have : IsReduced A := by
    rw [isReduced_iff_pow_one_lt p (Fact.out : p.Prime).one_lt]
    exact fun a ha ↦ (pfrobEquiv A p).injective (ha.trans (map_zero _).symm)
  refine tr_iff.mpr fun i j l ↦ ?_
  change (teichmuller p s * x i j).coeff l = (teichmuller p s * y i j).coeff l
  rw [coeff_teichmuller_mul, coeff_teichmuller_mul]
  exact kill s _ _ (tr_iff.mp h i j l) _ (pow_pos (Fact.out : p.Prime).pos _)

end OAI.NumberTheory.Langlands.LatticeModifications.LatGlue
