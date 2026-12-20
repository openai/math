module
public import OAI.NumberTheory.RankCircuits.EC.Biquad

/-!
# Keeping track of a coefficient at infinity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Curve
open Polynomial

variable {F : Type*} [Field F]

structure Head (p : F[X]) (n : ℕ) (c : F) : Prop where
  le : p.natDegree ≤ n
  coeff : p.coeff n = c

namespace Head

variable {p q : F[X]} {n m : ℕ} {c d : F}

lemma ne (h : Head p n c) (hc : c ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact hc (h.coeff.symm.trans (coeff_zero _))

lemma natDegree (h : Head p n c) (hc : c ≠ 0) : p.natDegree = n :=
  le_antisymm h.le (le_natDegree_of_ne_zero (by rwa [h.coeff]))

lemma leading (h : Head p n c) (hc : c ≠ 0) : p.leadingCoeff = c := by
  rw [leadingCoeff,h.natDegree hc,h.coeff]

lemma monic (h : Head p n 1) : p.Monic := h.leading one_ne_zero

lemma of_monic (h : p.Monic) : Head p p.natDegree 1 := ⟨le_rfl,h⟩

lemma of_lt (h : p.natDegree < n) : Head p n 0 :=
  ⟨h.le,coeff_eq_zero_of_natDegree_lt h⟩

lemma lt (h : Head p n 0) (hp : p ≠ 0) : p.natDegree < n := by
  apply lt_of_le_of_ne h.le
  rintro rfl
  exact hp (leadingCoeff_eq_zero.mp h.coeff)

lemma nil (h : Head p 0 c) : p = C c := by
  rw [← h.coeff]
  exact eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h.le)

lemma const (c : F) : Head (C c) 0 c := ⟨by simp,by simp⟩

lemma zero : Head (0:F[X]) n 0 := ⟨by simp,by simp⟩

lemma one : Head (1:F[X]) 0 1 := ⟨by simp,by simp⟩

lemma var : Head (X:F[X]) 1 1 := ⟨by simp,by simp⟩

lemma map (h : Head p n c) (f : F →+* F) : Head (p.map f) n (f c) :=
  ⟨natDegree_map_le.trans h.le, by rw [coeff_map,h.coeff]⟩

lemma add (h : Head p n c) (g : Head q n d) : Head (p+q) n (c+d) :=
  ⟨natDegree_add_le_of_degree_le h.le g.le,by rw [coeff_add,h.coeff,g.coeff]⟩

lemma sub (h : Head p n c) (g : Head q n d) : Head (p-q) n (c-d) :=
  ⟨(natDegree_sub_le ..).trans (max_le h.le g.le),by rw [coeff_sub,h.coeff,g.coeff]⟩

lemma mul (h : Head p n c) (g : Head q m d) : Head (p*q) (n+m) (c*d) :=
  ⟨natDegree_mul_le.trans (add_le_add h.le g.le),
    by rw [coeff_mul_add_eq_of_natDegree_le h.le g.le,h.coeff,g.coeff]⟩

lemma cancel (h : Head (p*q) (n+m) c) (g : Head q m 1) : Head p n c := by
  have hp : p.natDegree ≤ n := by
    rcases eq_or_ne p 0 with rfl|nz
    · simp
    simpa [natDegree_mul nz g.monic.ne_zero,g.natDegree one_ne_zero] using h.le
  exact ⟨hp,by rw [←h.coeff,coeff_mul_add_eq_of_natDegree_le hp g.le,g.coeff,mul_one]⟩

lemma scale (h : Head p n c) (d : F) : Head (C d*p) n (d*c) := by
  simpa using (const d).mul h

lemma pow (h : Head p n c) (k : ℕ) : Head (p^k) (k*n) (c^k) := by
  induction k with
  | zero => simpa using (one (F := F))
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.succ_mul]
    exact ih.mul h

/-- Homogeneous substitution preserving a given head. -/
lemma compose {A B : F[X]} (h : Head p n c) (a : Head A m 1) (b : Head B m 0) :
    ∃ q : F[X], Head q (n*m) c ∧
      (∀ x y, A.eval x = y * B.eval x → q.eval x = p.eval y * B.eval x ^ n) ∧
      ∀ x, B.eval x = 0 → q.eval x = c * A.eval x ^ n := by
  induction n generalizing p with
  | zero =>
    rw [h.nil,zero_mul]
    exact ⟨_,const c,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨q,hq,fin,inf⟩ := ih (p := p.divX) ⟨by
      rw [natDegree_divX_eq_natDegree_tsub_one]; exact Nat.sub_le_iff_le_add.mpr h.le,
      by rw [coeff_divX,h.coeff]⟩
    refine ⟨q*A + C (p.coeff 0)*B^(n+1), ?_, ?_, ?_⟩
    · rw [Nat.succ_mul]
      have h1 := (b.pow (n+1)).scale (p.coeff 0)
      rw [Nat.succ_mul] at h1
      simpa using (hq.mul a).add h1
    · intro x y e
      conv_rhs => rw [←p.divX_mul_X_add]
      simp only [eval_add,eval_mul,eval_C,eval_pow,fin x y e,e,eval_X]
      ring
    · intro x e
      rw [eval_add,eval_mul,inf x e,eval_mul,eval_pow,e]
      ring

end Head

variable (a b : ℤ) {x s y t : F[X]} {n m : ℕ}

lemma kxx_head (hx : Head x n 1) (hs : Head s n 0) (hy : Head y m 1) (ht : Head t m 0) :
    Head (kxx a b x s y t) (2*(n+m)) 1 := by
  have h := hy.mul hs
  rw [add_comm] at h
  have g := ((hs.mul ht).mul ((hx.mul ht).add h)).scale (4*b)
  rw [←two_mul] at g
  simpa [map_ofNat,kxx] using (((hx.mul hy).sub ((hs.mul ht).scale a)).pow 2).sub g

lemma kmid_head (hx : Head x n 1) (hs : Head s n 0) (hy : Head y m 1) (ht : Head t m 0) :
    Head (kmid a b x s y t) (2*(n+m)) 0 := by
  have h := hy.mul hs
  rw [add_comm] at h
  have g := ((hx.mul hy).add ((hs.mul ht).scale a)).mul ((hx.mul ht).add h)
  rw [←two_mul] at g
  simpa [map_ofNat,kmid] using g.add (((hs.mul ht).pow 2).scale (2*b))

lemma eval_kxx (z : F) : (kxx a b x s y t).eval z =
    kxx a b (x.eval z) (s.eval z) (y.eval z) (t.eval z) := by simp [kxx]

lemma eval_kmid (z : F) : (kmid a b x s y t).eval z =
    kmid a b (x.eval z) (s.eval z) (y.eval z) (t.eval z) := by simp [kmid]

lemma eval_kss (z : F) : (kss x s y t).eval z =
    kss (x.eval z) (s.eval z) (y.eval z) (t.eval z) := by simp [kss]

end OAI.NumberTheory.RankCircuits.EC.Curve
