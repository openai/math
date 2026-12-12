module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingBasic
public import OAI.NumberTheory.Transcendence.Curves.Taylor.Lift
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Taylor operators in an étale direction

See S6 §§geometry–contours.
Lift time translations to power series uniquely by formal étaleness.
Works integrally. We also need that iteration in a torsion-free
target satisfies Hasse's law. Here for simplicity we arrange that via
the ordinary derivative (compare Curves/Taylor/Basic; our argument
generalizes the ingredients needed here from curves there).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts.DeRham

open PowerSeries
open scoped Polynomial

/-- A distinguished variable, in which we can take Taylor coefficients. -/
structure Direction (R A : Type*) [CommRing R] [CommRing A] where
  base : R →+* A
  t : A
  et : (Polynomial.eval₂RingHom base t).FormallyEtale

namespace Direction

variable {R A : Type*} [CommRing R] [CommRing A]
  (d : Direction R A)
  {B B' : Type*} [CommRing B] [CommRing B']

abbrev map : R[X] →+* A := Polynomial.eval₂RingHom d.base d.t

private lemma comp_eq {u v : A →+* B} (hb : ∀ r, u (d.base r) = v (d.base r))
    (ht : u d.t = v d.t) : u.comp d.map = v.comp d.map := by
  ext <;> simp [map, hb, ht]

lemma ext_nil {u v : A →+* B} (hb : ∀ r, u (d.base r) = v (d.base r))
    (ht : u d.t = v d.t) (q : B →+* B') (hq : IsNilpotent (RingHom.ker q))
    (h : ∀ a, q (u a) = q (v a)) : u = v :=
  d.et.formallyUnramified.ext hq (RingHom.ext h) (d.comp_eq hb ht)

lemma ext_series {u v : A →+* B⟦X⟧} (hb : ∀ r, u (d.base r) = v (d.base r))
    (ht : u d.t = v d.t) (h : ∀ a, constantCoeff (u a) = constantCoeff (v a)) :
    u = v :=
  letI := d.map.toAlgebra
  letI : Algebra.FormallyUnramified R[X] A := d.et.formallyUnramified
  Curves.Taylor.ext R[X] (RingHom.congr_fun (d.comp_eq hb ht)) h

lemma exists_series :
    ∃ u : A →+* A⟦X⟧, (∀ r, u (d.base r) = C (d.base r)) ∧ u d.t = C d.t + X ∧
      ∀ a, constantCoeff (u a) = a := by
  let := d.map.toAlgebra
  let : Algebra.FormallySmooth R[X] A := d.et.formallySmooth
  let g := Polynomial.eval₂RingHom (C.comp d.base) (C d.t + X)
  have h : constantCoeff.comp g = d.map := by ext <;> simp [map, g]
  obtain ⟨u, hu, h0⟩ := Curves.Taylor.exists_lift g (RingHom.id A) (RingHom.congr_fun h)
  change ∀ r, u (d.map r) = g r at hu
  exact ⟨u, fun r => by simpa [map, g] using hu (Polynomial.C r),
    by simpa [map, g] using hu Polynomial.X, h0⟩

/-- Taylor expansion in the given direction. -/
def series : A →+* A⟦X⟧ :=
  d.exists_series.choose

lemma series_base (r) : d.series (d.base r) = C (d.base r) :=
  d.exists_series.choose_spec.1 _

lemma series_t : d.series d.t = C d.t + X :=
  d.exists_series.choose_spec.2.1

@[simp] lemma constantCoeff_series (a) : constantCoeff (d.series a) = a :=
  d.exists_series.choose_spec.2.2 _

/-- Taylor coefficients. -/
def T (n : ℕ) : A →+ A :=
  (coeff n).toAddMonoidHom.comp d.series.toAddMonoidHom

lemma coeff_series (n a) : coeff n (d.series a) = d.T n a := rfl

@[simp] lemma T_zero (a) : d.T 0 a = a := by simp [← coeff_series]

lemma coeff_of_scaled_time
    (u : A →+* B⟦X⟧) (p : A →+* B) (w : B)
    (hb : ∀ r, u (d.base r) = C (p (d.base r)))
    (ht : u d.t = C (p d.t) + C w * X)
    (h₀ : ∀ a, constantCoeff (u a) = p a)
    (n : ℕ) (a : A) :
    coeff n (u a) = w^n * p (d.T n a) := by
  have : u = (rescale w).comp ((PowerSeries.map p).comp d.series) := by
    have rescale_C (z) : (rescale w) (C z) = C z := by
      ext n; cases n <;> simp [coeff_rescale]
    have constantCoeff_rescale z : constantCoeff ((rescale w) z) = constantCoeff z := by
      simp only [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul]
    apply d.ext_series
    · simp [hb, series_base, rescale_C]
    · simp [ht, series_t, rescale_X, rescale_C]
    · intro b
      rw [h₀, RingHom.comp_apply, RingHom.comp_apply, constantCoeff_rescale,
        ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_series, T_zero]
  rw [this, RingHom.comp_apply, RingHom.comp_apply, coeff_rescale, coeff_map, coeff_series]

lemma T₁_mul (a b) : d.T 1 (a * b) = d.T 1 a * b + a * d.T 1 b := by
  simp [← coeff_series, coeff_one_mul, mul_comm]

lemma T₁_base (r) : d.T 1 (d.base r) = 0 := by
  simp [← coeff_series, series_base]

lemma T₁_time : d.T 1 d.t = 1 := by
  simp [← coeff_series, series_t]

lemma derivative_series (a : A) : derivative (d.series a) = d.series (d.T 1 a) := by
  let pair (x y : A⟦X⟧) : TrivSqZeroExt (A⟦X⟧) (A⟦X⟧) := (x, y)
  have fst (x y : A⟦X⟧) : (pair x y).fst = x := rfl
  have snd (x y : A⟦X⟧) : (pair x y).snd = y := rfl
  let u : A →+* TrivSqZeroExt (A⟦X⟧) (A⟦X⟧) := {
    toFun b := pair (d.series b) (derivative (d.series b))
    map_zero' := by ext : 1 <;> simp [fst, snd]
    map_one' := by ext : 1 <;> simp [fst, snd]
    map_add' x y := by ext : 1 <;> simp [fst, snd]
    map_mul' x y := by ext : 1 <;> simp [fst, snd]; rw [mul_comm (d.series y)] }
  have T₁_one : d.T 1 1 = 0 := by simpa using d.T₁_base 1
  let v : A →+* TrivSqZeroExt (A⟦X⟧) (A⟦X⟧) := {
    toFun b := pair (d.series b) (d.series (d.T 1 b))
    map_zero' := by ext : 1 <;> simp [fst, snd]
    map_one' := by ext : 1 <;> simp [fst, snd, T₁_one]
    map_add' x y := by ext : 1 <;> simp [fst, snd]
    map_mul' x y := by ext : 1 <;> simp [fst, snd, T₁_mul]; exact add_comm .. }
  have : u = v := by
    refine d.ext_nil ?_ ?_ (TrivSqZeroExt.fstHom (A⟦X⟧) _ _).toRingHom ?_ (fun _ => rfl)
    · intro r; simp [u, v, series_base, T₁_base]
    · simp [u, v, series_t, T₁_time]
    · exact ⟨2, TrivSqZeroExt.kerIdeal_sq ..⟩
  exact congrArg TrivSqZeroExt.snd (RingHom.congr_fun this a)

lemma T_of_T₁ (n : ℕ) (a : A) :
    d.T n (d.T 1 a) = (n+1 : ℕ) • d.T (n+1) a := by
  rw [← coeff_series, ← derivative_series, coeff_derivative, coeff_series, nsmul_eq_mul]
  rw [mul_comm]
  push_cast
  rfl

/-- Iterativity after applying additive data in a torsion-free output.
This avoids a torsion-free hypothesis on the whole coordinate ring. -/
lemma eval_T_T {G : Type*} [AddCommMonoid G] [IsAddTorsionFree G]
    (φ : A →+ G) (m n : ℕ) (a : A) :
    φ (d.T m (d.T n a)) = (m+n).choose n • φ (d.T (m+n) a) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    apply (nsmul_right_inj (Nat.succ_ne_zero n)).mp
    rw [← map_nsmul, ← map_nsmul, ← T_of_T₁, ih, T_of_T₁, map_nsmul,
      ← mul_smul, ← mul_smul]
    rw [mul_comm, Nat.add_one_mul_choose_eq, mul_comm, add_assoc]

open Finset in
/-- The value after a nilpotent time-step. -/
lemma nil_step (N : ℕ) (hN : 0 < N)
    (b : B) (hb : b^N = 0) (f₀ f₁ : A →+* B)
    (hbase : ∀ r, f₁ (d.base r) = f₀ (d.base r))
    (ht : f₁ d.t = f₀ d.t + b)
    (q : B →+* B') (hq : IsNilpotent (RingHom.ker q)) (hqb : q b = 0)
    (h : ∀ a, q (f₁ a) = q (f₀ a)) (a : A) :
    f₁ a = ∑ i ∈ range N, f₀ (d.T i a) * b^i := by
  -- evaluation hom via truncation (compare Groups/Structure/NilExp)
  let e := Polynomial.eval₂RingHom f₀ b
  have ht' (p : A[X]) : e (trunc N (p : A⟦X⟧)) = e p := by
    have hd : Polynomial.X ^ N ∣ trunc N (p : A⟦X⟧) - p :=
      Polynomial.X_pow_dvd_iff.mpr fun i hi => by simp [coeff_trunc, hi]
    simpa [e, hb, sub_eq_zero] using map_dvd e hd
  let F : A⟦X⟧ →+* B := {
    toFun p := e (trunc N p)
    map_one' := by simpa using ht' 1
    map_zero' := by simp
    map_add' := by simp
    map_mul' p p' := by rw [← trunc_trunc_mul_trunc, ← Polynomial.coe_mul, ht', map_mul] }
  have hc (c : A) : F (C c) = f₀ c := by simpa [F, e] using ht' (Polynomial.C c)
  have hx : F X = b := by simpa [F, e] using ht' Polynomial.X
  have hF (x : A) : F (d.series x) = ∑ i ∈ range N, f₀ (d.T i x) * b^i := by
    simp [F, trunc_apply, Nat.Ico_zero_eq_range, coeff_series, e]
  have : f₁ = F.comp d.series := by
    refine d.ext_nil ?_ ?_ q hq ?_
    · simp [hbase, series_base, hc]
    · simp [ht, series_t, hc, hx]
    · intro x
      rw [h, RingHom.comp_apply, hF, map_sum, sum_eq_single_of_mem 0 (mem_range.mpr hN)]
      · simp
      · intro i _ hi; simp [hqb, hi]
  rw [this, RingHom.comp_apply, hF]

end Direction

/-! ## Effective degree cost

For a finite alphabet of generators, the cost counts total degree,
including letters for any scalar denominators needed (e.g. one letter
`1/D`). We use a predicate instead of an exact minimal cost. -/

variable {R A : Type*} [CommRing R] [CommRing A]

inductive Low (G : Set A) : ℕ → A → Prop
  | int (n : ℤ) : Low G 0 (n : A)
  | atom {a} : a ∈ G → Low G 1 a
  | add {n a b} : Low G n a → Low G n b → Low G n (a + b)
  | mul {n m a b} : Low G n a → Low G m b → Low G (n+m) (a * b)
  | mono {n m a} : Low G n a → n ≤ m → Low G m a

namespace Low

variable {G G' : Set A} {n m : ℕ} {a b : A}

lemma zero : Low G n 0 := by simpa using (Low.int (G := G) 0).mono (Nat.zero_le n)
lemma one : Low G n 1 := by simpa using (Low.int (G := G) 1).mono (Nat.zero_le n)
lemma nat (k : ℕ) : Low G 0 (k : A) := by simpa using Low.int (G := G) k

lemma neg (h : Low G n a) : Low G n (-a) := by simpa using h.mul (.int (-1))

lemma sub (ha : Low G n a) (hb : Low G n b) : Low G n (a-b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

lemma pow (h : Low G n a) (k : ℕ) : Low G (n*k) (a^k) := by
  induction k with
  | zero => rw [pow_zero]; exact .one
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

lemma sum {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ i ∈ s, Low G n (f i)) : Low G n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : Low G n 0)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma scale (f : A →+* R) {H : Set R} (ha : Low G n a)
    (h : ∀ x ∈ G, Low H m (f x)) :
    Low H (n*m) (f a) := by
  induction ha with
  | int => rw [map_intCast, zero_mul]; exact .int _
  | atom hx => rw [one_mul]; exact h _ hx
  | add _ _ ih ih' => rw [map_add]; exact ih.add ih'
  | mul _ _ ih ih' => rw [map_mul, add_mul]; exact ih.mul ih'
  | mono _ le ih => exact ih.mono (Nat.mul_le_mul_right _ le)

lemma through (f : A →+* R) {H : Set R} (ha : Low G n a)
    (h : ∀ x ∈ G, Low H 1 (f x)) : Low H n (f a) := by
  simpa using ha.scale f h

lemma enlarge (ha : Low G n a) (h : ∀ x ∈ G, Low G' 1 x) : Low G' n a :=
  ha.through (RingHom.id _) h

end Low

namespace Direction

variable (d : Direction R A) {D : Type*} [CommRing D]

/-- For application, D is the ring of the fiber product with itself
over the space of constant parameters. The expansion is at the diagonal,
moving the right variable only. -/
structure Tracks (D : Type*) [CommRing D] where
  l : A →+* D
  r : A →+* D
  q : D →+* A
  ql (a) : q (l a) = a
  qr (a) : q (r a) = a
  base (z) : r (d.base z) = l (d.base z)
  v : D →+* A⟦X⟧
  left (a) : v (l a) = C a
  right (a) : v (r a) = d.series a
  zero (b) : constantCoeff (v b) = q b

namespace Tracks

variable {d} (w : d.Tracks D)

def gens (G : Set A) : Set D := w.l '' G ∪ w.r '' G

def delta (a : A) := w.r a - w.l a

/-- A quadratic diagonal identity δa = (δtime) b + quadratic. -/
def Relation (a : A) (b : D) {k : ℕ} (p s : Fin k → D) : Prop :=
  w.delta a = w.delta d.t * b + ∑ i, p i * s i ∧
    ∀ i, w.q (p i) = 0 ∧ w.q (s i) = 0

/-- Our finite certificate for a single letter: there is a diagonal identity
of bounded cost. -/
def Score (G : Set A) (L : ℕ) (a : A) : Prop :=
  ∃ (b : D) (k : ℕ) (p s : Fin k → D), w.Relation a b p s ∧
    Low (w.gens G) L b ∧ (∀ i, Low (w.gens G) L (p i)) ∧ ∀ i, Low (w.gens G) L (s i)

lemma exists_relation (a : A) :
    ∃ (b : D) (k : ℕ) (p s : Fin k → D), w.Relation a b p s := by
  let I := RingHom.ker w.q
  let J := Ideal.span {w.delta d.t} ⊔ I * I
  have h : J ≤ I := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) Ideal.mul_le_left
    simp [I, RingHom.mem_ker, delta, w.qr, w.ql]
  let q' : D ⧸ J →+* A := Ideal.Quotient.lift J w.q fun _ hx => h hx
  let π := Ideal.Quotient.mk J
  have hn : IsNilpotent (RingHom.ker q') := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    rintro x hx y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_right (Ideal.mul_mem_mul hx hy)
  have eq : π.comp w.r = π.comp w.l := by
    refine d.ext_nil (fun z => congrArg π (w.base z)) ?_ q' hn
      (fun a => (w.qr a).trans (w.ql a).symm)
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr dvd_rfl))
  have hda : w.delta a ∈ J :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (RingHom.congr_fun eq a)
  obtain ⟨z, hz, r, hr, he⟩ := Submodule.mem_sup.mp hda
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hz
  suffices ∃ (k : ℕ) (p s : Fin k → D), r = ∑ i, p i * s i ∧
      ∀ i, p i ∈ I ∧ s i ∈ I by
    obtain ⟨k, p, s, rfl, h⟩ := this
    exact ⟨b, k, p, s, he.symm, h⟩
  refine Submodule.mul_induction_on hr ?_ ?_
  · exact fun m hm n hn => ⟨1, fun _ => m, fun _ => n, by simp, fun _ => ⟨hm, hn⟩⟩
  · rintro x y ⟨k, p, s, rfl, h⟩ ⟨k', p', s', rfl, h'⟩
    refine ⟨k+k', Fin.addCases p p', Fin.addCases s s', by rw [Fin.sum_univ_add]; simp,
      Fin.addCases ?_ ?_⟩
    · simpa using h
    · simpa using h'

namespace Score

variable {w} {G G' : Set A} {L L' : ℕ}

private lemma gens_mono (hG : ∀ x ∈ G, Low G' 1 x) :
    ∀ b ∈ w.gens G, Low (w.gens G') 1 b := by
  rintro b (⟨x, hx, rfl⟩|⟨x, hx, rfl⟩)
  · exact (hG x hx).through w.l fun y hy => .atom (Or.inl ⟨y, hy, rfl⟩)
  · exact (hG x hx).through w.r fun y hy => .atom (Or.inr ⟨y, hy, rfl⟩)

lemma mono (hG : ∀ x ∈ G, Low G' 1 x) (hL : L ≤ L') {a : A}
    (h : w.Score G L a) : w.Score G' L' a := by
  obtain ⟨b, k, p, s, h, hb, hp, hs⟩ := h
  exact ⟨b, k, p, s, h, (hb.enlarge (gens_mono hG)).mono hL,
    fun i => ((hp i).enlarge (gens_mono hG)).mono hL,
    fun i => ((hs i).enlarge (gens_mono hG)).mono hL⟩

lemma of_constant {a : A} (ha : w.r a = w.l a) : w.Score G L a :=
  ⟨0, 0, fun _ => 0, fun _ => 0, by simp [Relation, delta, ha],
     Low.zero, fun _ => Low.zero, fun _ => Low.zero⟩

/-- Combining two positive orders saves at least `2*L`. -/
private def fee (L n : ℕ) := (2*n - 1) * (2*L)

private lemma fee_add (i j L : ℕ) :
    fee L i + fee L j ≤ fee L (i+j) := by
  unfold fee
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

private lemma fee_pair {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) (L : ℕ) :
    fee L i + fee L j + 2*L ≤ fee L (i+j) := by
  unfold fee
  rw [← add_mul, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

private lemma fee_succ (i L : ℕ) :
    L + fee L i ≤ fee L (i+1) :=
  (Nat.add_comm L _).trans_le ((Nat.add_le_add_left (by simp [fee]; omega) _).trans (fee_add i 1 L))

private lemma step (n : ℕ)
    (ih : ∀ {z : D}, Low (w.gens G) L z → ∀ i ≤ n,
      Low G (L + fee L i) (coeff i (w.v z)))
    {a : A} (h : w.Score G L a) :
    Low G (fee L (n+1)) (coeff (n+1) (w.v (w.r a))) := by
  obtain ⟨b, k, p, s, ⟨hr, hq⟩, hb, hp, hs⟩ := h
  have hta : coeff (n+1) (w.v (w.delta a)) = coeff (n+1) (w.v (w.r a)) := by
    simp [delta, w.left]
  have ht : w.v (w.delta d.t) = X := by
    simp [delta, w.left, w.right, series_t]
  rw [← hta, hr, map_add, map_add, map_mul, ht, coeff_succ_X_mul, map_sum, map_sum]
  refine ((ih hb n le_rfl).mono (fee_succ n L)).add (Low.sum (fun i _ => ?_))
  rw [map_mul, coeff_mul]
  refine Low.sum ?_
  rintro ⟨i₁, i₂⟩ h₀
  have h₀ : i₁+i₂ = n+1 := Finset.mem_antidiagonal.mp h₀
  change Low G _ (coeff i₁ (w.v (p i)) * coeff i₂ (w.v (s i)))
  by_cases h₁ : i₁ = 0
  · rw [h₁, coeff_zero_eq_constantCoeff_apply, w.zero, (hq i).1, zero_mul]
    exact .zero
  by_cases h₂ : i₂ = 0
  · rw [h₂, coeff_zero_eq_constantCoeff_apply, w.zero, (hq i).2, mul_zero]
    exact .zero
  refine ((ih (hp i) i₁ (by omega)).mul (ih (hs i) i₂ (by omega))).mono ?_
  rw [← h₀]
  have := fee_pair h₁ h₂ L
  omega

private lemma bound (h : ∀ a ∈ G, w.Score G L a) (N : ℕ) :
    ∀ {k b}, Low (w.gens G) k b → ∀ n < N,
      Low G (k+fee L n) (coeff n (w.v b)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    intro k b hb
    induction hb with
    | int z =>
      intro n _
      rw [map_intCast, ← map_intCast (C (R := A)) z, coeff_C]
      split
      · exact (Low.int z).mono (Nat.zero_le _)
      · exact .zero
    | atom hb =>
      intro n hn
      rcases hb with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · rw [w.left, coeff_C]
        split
        · exact (Low.atom ha).mono (Nat.le_add_right ..)
        · exact .zero
      cases n with
      | zero =>
        rw [coeff_zero_eq_constantCoeff_apply, w.zero, w.qr]
        exact (Low.atom ha).mono (Nat.le_add_right ..)
      | succ n =>
        exact (step n (fun hb i hi => ih hb i (by omega)) (h a ha)).mono (Nat.le_add_left ..)
    | add _ _ ih₁ ih₂ =>
      intro n hn
      rw [map_add, map_add]
      exact (ih₁ n hn).add (ih₂ n hn)
    | mul _ _ ih₁ ih₂ =>
      intro n hn
      rw [map_mul, coeff_mul]
      refine Low.sum ?_
      rintro ⟨i, j⟩ hij
      have hij : i+j=n := Finset.mem_antidiagonal.mp hij
      subst n
      exact ((ih₁ i (by omega)).mul (ih₂ j (by omega))).mono (by
        have := fee_add i j L; omega)
    | mono _ le ih₁ =>
      exact fun n hn => (ih₁ n hn).mono (Nat.add_le_add_right le _)

/-- All Taylor coefficients are of controlled cost.

For positive order, solve the coefficient from a diagonal identity.
In the quadratic terms both factors start in positive order; in the linear
term, one unit of order pays the identity cost. We bound all letters and
therefore all words simultaneously, by induction on the target order. -/
lemma low_T {a : A} {k : ℕ} (h : ∀ a ∈ G, w.Score G L a) (n : ℕ) (ha : Low G k a) :
    Low G (k + n * (4*L)) (d.T n a) := by
  rw [← coeff_series, ← w.right]
  refine (bound h (n+1) (ha.through w.r fun x hx => .atom (Or.inr ⟨x, hx, rfl⟩)) n
    (Nat.lt_succ_self _)).mono ?_
  refine Nat.add_le_add_left ((Nat.mul_le_mul_right _ (Nat.sub_le (2*n) 1)).trans ?_) _
  rw [mul_comm 2 n, mul_assoc, ← mul_assoc 2]

  exact le_refl _

open Filter

lemma eventually {ι : Type*} {l : Filter ι} (G : ι → Set A) (L : ι → ℕ)
    (hD : ∀ b, ∀ᶠ i in l, Low (w.gens (G i)) (L i) b)
    (a : A) : ∀ᶠ i in l, w.Score (G i) (L i) a := by
  obtain ⟨b, k, p, s, h⟩ := w.exists_relation a
  filter_upwards [hD b, eventually_all.mpr (fun j => hD (p j)),
    eventually_all.mpr (fun j => hD (s j))] with i hb hp hs
  exact ⟨b, k, p, s, h, hb, hp, hs⟩

end Score

end Tracks

end Direction

open Filter

namespace Low

variable {ι : Type*} (l : Filter ι) (G : ι → Set A)

/-- Elements eventually in the alphabet ring, of bounded cost. -/
def stable : Subring A where
  carrier := {a | ∃ n, ∀ᶠ i in l, Low (G i) n a}
  zero_mem' := ⟨0, .of_forall fun _ => Low.zero⟩
  one_mem' := ⟨0, .of_forall fun _ => Low.one⟩
  add_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    refine ⟨max n m, (ha.and hb).mono ?_⟩
    exact fun i h => (h.1.mono (le_max_left ..)).add (h.2.mono (le_max_right ..))
  neg_mem' := by
    rintro a ⟨n, ha⟩
    exact ⟨n, ha.mono (fun _ h => h.neg)⟩
  mul_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    exact ⟨n+m, (ha.and hb).mono (fun _ h => h.1.mul h.2)⟩

variable {l G}

lemma eventual_mem {a : A} (ha : ∀ᶠ i in l, a ∈ G i) : a ∈ stable l G :=
  ⟨1, ha.mono (fun _ h => .atom h)⟩

lemma eventually_of_stable {L : ι → ℕ} (hL : Tendsto L l atTop)
    {a : A} (ha : a ∈ stable l G) :
    ∀ᶠ i in l, Low (G i) (L i) a := by
  obtain ⟨n, h⟩ := ha
  exact (h.and (hL.eventually (eventually_ge_atTop n))).mono (fun _ hh => hh.1.mono hh.2)

lemma prod {G : Set A} {s : Finset ι} {f : ι → A} {n : ι → ℕ}
    (h : ∀ i ∈ s, Low G (n i) (f i)) :
    Low G (∑ i ∈ s, n i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact .one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

open MvPolynomial in
lemma range_iff {g : ι → A} {n : ℕ} {a : A} :
    Low (Set.range g) n a ↔
      ∃ f : MvPolynomial ι ℤ, f.totalDegree ≤ n ∧ eval₂Hom (Int.castRingHom A) g f = a := by
  constructor
  · intro h
    induction h with
    | int z => exact ⟨MvPolynomial.C z, by rw [totalDegree_C], by simp⟩
    | atom h =>
      obtain ⟨i, rfl⟩ := h
      exact ⟨MvPolynomial.X i, by simp, by simp⟩
    | add _ _ ih ih' =>
      obtain ⟨f, hf, rfl⟩ := ih
      obtain ⟨g, hg, rfl⟩ := ih'
      exact ⟨_, (totalDegree_add ..).trans (max_le hf hg), map_add ..⟩
    | mul _ _ ih ih' =>
      obtain ⟨f, hf, rfl⟩ := ih
      obtain ⟨g, hg, rfl⟩ := ih'
      exact ⟨_, (totalDegree_mul ..).trans (Nat.add_le_add hf hg), map_mul ..⟩
    | mono _ h ih =>
      obtain ⟨f, hf, rfl⟩ := ih
      exact ⟨f, hf.trans h, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    rw [f.as_sum, map_sum]
    refine Low.sum (fun i hi => ?_)
    rw [eval₂Hom_monomial]
    have h : i.sum (fun _ e => e) ≤ n := Finset.sup_le_iff.mp hf i hi
    rw [← zero_add n]
    refine (Low.int _).mul ((Low.prod ?_).mono h)
    intro x hx
    simpa using (Low.atom (Set.mem_range_self (f := g) x)).pow (i x)

end Low

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts.DeRham
