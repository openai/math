module

public import OAI.NumberTheory.Langlands.LatticeModifications.ADLV.Reach

/-!
# Artin–Schreier interpolation
-/

@[expose] public section

noncomputable section

/-! ## Engineering Artin–Schreier preimages -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.ADLV

namespace AS

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {p : ℕ} [Fact p.Prime] {k R : Type}
variable [CommRing R] [PerfectRing R p] [ZeroCast R p]

lemma complete (f : ℕ → Laurent p R)
    (h : ∀ n, (f (n+1) - f n).Fil n) (h0 : (f 0).Fil 0) :
    ∃ x, ∀ n, (x - f n).Fil n := by
  have d {n m : ℕ} (le : n ≤ m) : (f m - f n).Fil n := by
    induction m, le using Nat.le_induction with
    | base => simp
    | succ m e ih => exact ((h m).weaken (by omega)).trans ih
  let g i := (f ((i+1 : ℤ).toNat)).digit i
  have z : ∀ i < 0, g i = 0 := by
    intro i hi
    dsimp [g]
    rw [show (i+1).toNat = 0 by omega]
    exact h0 i hi
  obtain ⟨x, hx⟩ := Laurent.exists_digit (p := p) g ⟨0, z⟩
  refine ⟨x, fun n => Laurent.fil_sub_iff.mpr fun i hi => ?_⟩
  rw [hx]
  exact (Laurent.fil_sub_iff.mp (d (by omega : (i+1).toNat ≤ n)) i (by omega)).symm

variable [Field k]

open Polynomial in
lemma residue [IsAlgClosed k] (r y : k) {q : ℕ} (hq : q ≠ 1) :
    ∃ x, x - r * x ^ q = y := by
  let f := X - C r * X ^ q - C y
  have c : f.coeff 1 ≠ 0 := by simp [f, coeff_C_mul, coeff_X_pow, Ne.symm hq]
  have d : 0 < f.degree :=
    lt_of_lt_of_le (by norm_num) (le_degree_of_ne_zero c)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f d.ne'
  exact ⟨x, by simpa [IsRoot, f, sub_eq_zero] using hx⟩

variable [PerfectRing k p] [ZeroCast k p]

lemma surj [IsAlgClosed k] {a : ℕ} (ha : 0 < a) {r y : Laurent p k}
    (hr : r.Fil 0) (hy : y.Fil 0) :
    ∃ x : Laurent p k, x.Fil 0 ∧ x - r * frob a x = y := by
  let F x := x - r * frob a x
  have sub x z : F (x-z) = F x - F z := by simp [F, mul_sub]; abel
  have fil {n : ℤ} {x : Laurent p k} (hx : x.Fil n) : (F x).Fil n :=
    hx.sub (by simpa using hr.mul (fil_frob (a := a) |>.mpr hx))
  have corr (n : ℕ) (z : Laurent p k) : ∃ x : Laurent p k, x.Fil n ∧ (F x).digit n = z.digit n := by
    have q := one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt ha.ne'
    obtain ⟨b, hb⟩ := residue (r.digit 0) (z.digit n) q.ne'

    let x := Laurent.pz p k n * Laurent.teich p b
    have hx : x.Fil n := Laurent.fil_pz_mul.mpr (by rw [sub_self]; exact Laurent.teich_fil _)
    have dx : x.digit n = b := by rw [Laurent.digit_pz_mul, sub_self, Laurent.digit_teich, ite_eq_left rfl]
    refine ⟨x, hx, ?_⟩
    have fx := (fil_frob (a := a)).mpr hx
    have d := hr.digit_mul fx
    rw [zero_add] at d
    have mul := hr.mul fx
    rw [zero_add] at mul
    rw [hx.digit_sub mul, d, digit_frob, dx, hb]
  choose g fg dg using corr
  let f : ℕ → Laurent p k := Nat.rec 0 (fun n x => x - g n (F x - y))
  have zero : f 0 = 0 := rfl
  have suc n : f (n+1) = f n - g n (F (f n) - y) := rfl
  have approx (n : ℕ) : (F (f n) - y).Fil n := by
    induction n with
    | zero => simpa [zero, F] using hy
    | succ n ih =>
      rw [suc, sub, sub_right_comm, Nat.cast_succ, Laurent.fil_succ_iff]
      have h := fil (fg n (F (f n) - y))
      exact ⟨ih.sub h, by rw [ih.digit_sub h, dg, sub_self]⟩
  obtain ⟨x, hx⟩ := complete f (fun n => by rw [suc]; simpa using fg n _) (by simp [zero])
  refine ⟨x, by simpa [zero] using hx 0, sub_eq_zero.mp (Laurent.eq_zero_of_fil fun i => ?_)⟩
  have h := fil (hx i.toNat)
  rw [sub] at h
  exact (h.trans (approx _)).weaken (by omega)

lemma ratio (a : ℕ) (b : Laurent p k) : ∃ r : Laurent p k, r.Fil 0 ∧ b*r = frob a b := by
  by_cases z : b = 0
  · exact ⟨0, Laurent.zero_fil _, by simp [z]⟩
  refine ⟨b⁻¹ * frob a b, ?_, mul_inv_cancel_left₀ z _⟩
  obtain ⟨v, hv⟩ := Laurent.exists_ord_eq z
  rw [← Laurent.le_ord_iff, Laurent.ord_mul, ord_frob,
    Laurent.ord_inv_of_ord hv, hv, ← WithTop.coe_add]
  simp

/-- Construct a parameter with prescribed endpoints and simultaneous
Artin–Schreier preimages of its multiples by the given coefficients. -/
lemma parameter [IsAlgClosed k] (w : Window k R) {a : ℕ} (ha : 0 < a)
    {ι : Type} (s : Finset ι) (m : ℤ) (b : ι → Laurent p k) (hb : ∀ i, (b i).Fil m)
    (d : Laurent p k) (hd : d.Fil 0) :
    ∃ c : Laurent p R, c.Fil 0 ∧ Laurent.map w.left c = 0 ∧ Laurent.map w.right c = d ∧
      ∀ i ∈ s, ∃ y : Laurent p R, y.Fil m ∧
        y - frob a y = Laurent.map w.base (b i) * c := by
  classical
  induction s using Finset.induction_on generalizing b d with
  | empty =>
    refine ⟨Laurent.teich p w.t * Laurent.map w.base d,
      (Laurent.teich_fil _).mul (hd.map _), ?_, ?_, by simp⟩
    · simp [w.left_t]
    · simp [w.right_t, map_map_id w.right_base]

  | @insert i s _ ih =>
    obtain ⟨r, hr, er⟩ := ratio a (b i)
    have ex j : ∃ u, frob a u = b j * r := (Laurent.frob ^ a).surjective _
    choose u hu using ex
    have fu j : (u j).Fil m := by
      rw [← fil_frob (a := a), hu]
      simpa using (hb j).mul hr
    obtain ⟨e, he, de⟩ := surj ha hr hd
    obtain ⟨z, hz, lz, rz, az⟩ := ih (fun j => b j - u j)
      (fun j => (hb j).sub (fu j)) e he
    refine ⟨z - Laurent.map w.base r * frob a z,
      hz.sub ((hr.map _).mul (fil_frob.mpr hz)), ?_, ?_, ?_⟩
    · simp [map_frob, lz]
    · rw [map_sub, map_mul, map_frob, map_map_id w.right_base, rz, de]
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨Laurent.map w.base (b j) * z,
        by simpa using ((hb j).map w.base).mul hz,
        by rw [mul_sub, ← mul_assoc, ← map_mul, er, map_frob, map_mul]⟩
    obtain ⟨y, hy, ey⟩ := az j hj
    refine ⟨y + Laurent.map w.base (u j) * z,
      hy.add (by simpa using ((fu j).map w.base).mul hz), ?_⟩
    rw [map_add, add_sub_add_comm, ey, map_mul, ← map_frob, hu, map_mul, map_sub]
    ring

end AS
end OAI.NumberTheory.Langlands.LatticeModifications.ADLV

/-! ## Interpolating across Frobenius seams -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.ADLV

namespace Interpolate

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {n p : ℕ} [Fact p.Prime] {V k R S : Type}
variable [Field k] [PerfectRing k p] [ZeroCast k p]
variable [CommRing R] [PerfectRing R p] [ZeroCast R p]
variable [CommRing S] [PerfectRing S p] [ZeroCast S p]

def expn (D : Diagram V) (a : ℕ) (v : V) : ℕ :=
  ∑ i ∈ Finset.range a, D.twist ((D.s ^ i) v)

lemma positive [Finite V] {D : Diagram V} (d : D.Sound) (v) :
    0 < expn D (orderOf D.s) v := by
  obtain ⟨i, hi⟩ := d.positive v
  unfold expn
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨i % orderOf D.s, Finset.mem_range.mpr (Nat.mod_lt i (orderOf_pos _)), ?_⟩
  rw [pow_mod_orderOf]
  exact Nat.pos_of_ne_zero hi

def shift (D : Diagram V) (x : V → Laurent p R) (v : V) : Laurent p R :=
  frob (D.twist (D.s.symm v)) (x (D.s.symm v))

variable {D : Diagram V} {m : ℤ}

lemma shift_s (x : V → Laurent p R) (v) :
    shift D x (D.s v) = frob (D.twist v) (x v) := by simp [shift]

lemma shift_iterate (x : V → Laurent p R) (a : ℕ) (v) :
    (shift D)^[a] x ((D.s ^ a) v) = frob (expn D a v) (x v) := by
  induction a with
  | zero => simp [expn]
  | succ a ih =>
    rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, shift_s, ih]
    unfold expn
    rw [Finset.sum_range_succ, Nat.add_comm, frob_add]

lemma fil_iterate {x : V → Laurent p R} (hx : ∀ v, (x v).Fil m) (a : ℕ) (v) :
    ((shift D)^[a] x v).Fil m := by
  induction a generalizing v with
  | zero => exact hx v
  | succ a ih => rw [Function.iterate_succ_apply', shift, fil_frob]; exact ih _

lemma solve (x : V → Laurent p R) (hx : ∀ v, ∃ z : Laurent p R, z.Fil m ∧
    z - frob (expn D (orderOf D.s) v) z = x v) :
    ∃ a : V → Laurent p R, (∀ v, (a v).Fil m) ∧ ∀ v, a v - shift D a v = x v := by
  choose z hz ez using hx
  refine ⟨fun v => ∑ i ∈ Finset.range (orderOf D.s), (shift D)^[i] z v,
    fun v => Laurent.fil_sum fun _ _ => fil_iterate hz _ _, ?_⟩
  intro v
  dsimp only
  rw [shift, map_sum, ← Finset.sum_sub_distrib]
  have e := Finset.sum_range_sub' (fun i => (shift D)^[i] z v) (orderOf D.s)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at e
  have t := shift_iterate (D := D) z (orderOf D.s) v
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at t
  rw [t, ez] at e
  exact e

def delta (D : Diagram V) (x : V → Laurent p k) (v : V) := x v - shift D x v

lemma pin (w : Window k R) (x : V → Laurent p k) (hx : ∀ v, (x v).Fil m)
    (c : V → Laurent p R) (rc : ∀ v, Laurent.map w.right (c v) = 1)
    (ok : ∀ v, ∃ z : Laurent p R, z.Fil m ∧
      z - frob (expn D (orderOf D.s) v) z = Laurent.map w.base (delta D x v) * c v) :
    ∃ y : V → Laurent p R, (∀ v, (y v).Fil m) ∧
      (∀ v, Laurent.map w.right (y v) = x v) ∧
      (∀ v, y v - shift D y v = Laurent.map w.base (delta D x v) * c v) ∧
      ((∀ v, x v = 0) → ∀ v, y v = 0) := by
  by_cases z : ∀ v, x v = 0
  · exact ⟨fun _ => 0, by simp, by simp [z], by simp [delta, shift, z], by simp⟩
  obtain ⟨a, ha, ea⟩ := solve (D := D) _ ok
  let b v := x v - Laurent.map w.right (a v)
  have fixb v : b v = shift D b v := by
    have q := congrArg (Laurent.map w.right) (ea v)
    rw [map_sub, shift, map_frob, map_mul, rc, mul_one, map_map_id w.right_base] at q
    unfold b
    rw [shift, map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mpr q.symm

  refine ⟨fun v => a v + Laurent.map w.base (b v),
    fun v => (ha v).add (((hx v).sub ((ha v).map _)).map _),
    ?_, ?_, fun e => (z e).elim⟩
  · intro v
    dsimp only
    rw [map_add, map_map_id w.right_base]
    exact add_sub_cancel _ _
  · intro v
    dsimp only
    rw [shift, map_add, ← map_frob, ← ea, fixb]
    exact add_sub_add_right_eq_sub _ _ _

lemma matrix [Finite V] [IsAlgClosed k] (w : Window k R) (d : D.Sound)
    (X : V → Mat n p k) (hx : ∀ v, Size m (X v)) :
    ∃ (c : V → Laurent p R) (Y : V → Mat n p R),
      (∀ v, (c v).Fil 0) ∧ (∀ v, Laurent.map w.left (c v) = 0) ∧
      (∀ v, Size m (Y v)) ∧ (∀ v, (Laurent.map w.right).mapMatrix (Y v) = X v) ∧
      (∀ v, Y (D.s v) - (frob (D.twist v)).mapMatrix (Y v) =
        c (D.s v) • (Laurent.map w.base).mapMatrix
          (X (D.s v) - (frob (D.twist v)).mapMatrix (X v))) ∧
      (∀ i j, (∀ v, X v i j = 0) → ∀ v, Y v i j = 0) := by
  let x (ij : Fin n × Fin n) v := X v ij.1 ij.2
  have fx ij v : (x ij v).Fil (-m) := hx v _ _

  choose c hc lc rc ac using fun v => AS.parameter w (positive d v)
    Finset.univ (-m) (fun ij => delta D (x ij) v)
    (fun ij => (fx ij v).sub (fil_frob.mpr (fx _ _))) _ Laurent.one_fil
  choose y fy ry ey zy using fun ij =>
    pin w (x ij) (fx ij) c rc (fun v => ac v ij (Finset.mem_univ _))
  refine ⟨c, fun v => Matrix.of fun i j => y (i, j) v,
    hc, lc, fun v i j => fy (i, j) v,
    fun v => Matrix.ext fun i j => ry (i, j) v, ?_, fun i j => zy (i, j)⟩
  intro v
  apply Matrix.ext
  intro i j
  have e := ey (i, j) (D.s v)
  rw [shift_s, delta, shift_s, mul_comm] at e
  exact e

end Interpolate
end OAI.NumberTheory.Langlands.LatticeModifications.ADLV
