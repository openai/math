module

import OAI.NumberTheory.Transcendence.Arith.Gauge.Pivot
public import OAI.NumberTheory.Transcendence.Curves.RCost.Wjets
public import Mathlib.Analysis.Normed.Field.Ultra

/-!
# Annihilator of a window of section jets

The annihilator of the window W_{m−1}, jets through m, under the
"residue pairing" (coefficient of degree m) can be described explicitly.
It consists of jets of sections of the dual normalization of twist 0,
identified by trace. These dual sections need not lie in the normalization,
but after multiplication by the boundary polynomial they do.

As a consequence, given f in W_{m+j−1}, its jet tail (j through j+m),
modulo that window, can be expressed from its first j jets using
the above dual sections.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Cover PowerSeries
open scoped Polynomial

variable {k : Type} [Field k] {L : Line k} {A : Cover L} {c : k}

abbrev D (L : Line k) := L.d.natDegree + 1
abbrev Sheet (A : Cover L) (c : k) := A.Fiber (.id k) c
abbrev J (A : Cover L) (c : k) (l : ℕ) := Sheet A c × Fin l
abbrev Ordinary (A : Cover L) (c : k) :=
  A.IsSplitting (fun p : Sheet A c => p)

theorem D_pos (L : Line k) : 0 < D L := Nat.succ_pos _

/-- Frame bounds, including location of the dual. -/
def Framed (A : Cover L) : Prop :=
  ∃ F : A.Frame (Fin A.deg), (∀ i, F.wt i ≤ D L) ∧
    ∀ i, L.d • A.traceDual F.toBasis i ∈ A.W (D L - (F.wt i : ℤ))


def jet (p : Sheet A c) (i : ℕ) : A →ₗ[k] k where
  toFun f := coeff i (A.taylor p.val f)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [taylor_smul]

theorem jet_apply (p : Sheet A c) (i : ℕ) (f : A) :
    jet p i f = coeff i (A.taylor p.val f) := rfl

theorem jet_shift (p : Sheet A c) (i j : ℕ) (f : A) :
    jet p i ((A.t - algebraMap k A c)^j * f) =
      if j ≤ i then jet p (i-j) f else 0 := by
  simp only [jet_apply, map_mul, map_pow, A.fiber_taylor_sub, coeff_X_pow_mul']

def tail (c : k) (l j : ℕ) (f : A) : J A c l → k :=
  fun i => jet i.1 (j + i.2.val) f

/-- Dual-normalization sections, with the clearing property isolated. -/
structure Witness (g : A) : Prop where
  clear : L.d • g ∈ A.W (D L)
  test {f : A} {n : ℤ} (hf : f ∈ A.W n) :
    Algebra.trace L.R A (f * g) ∈ L.Bdd n

section Formula

variable {ι : Type} [Fintype ι] (F : A.Frame ι) (r : ι → k[X])

theorem witness_sum (hd : ∀ i,
      L.d • A.traceDual F.toBasis i ∈ A.W (D L - (F.wt i : ℤ)))
    (hr : ∀ i, (r i).natDegree ≤ F.wt i) :
    Witness (∑ i, r i • A.traceDual F.toBasis i) where
  clear := by
    rw [Finset.smul_sum]
    refine (A.W _).sum_mem (fun i _ => ?_)
    rw [smul_comm, Algebra.smul_def]
    exact A.W_mono (show F.wt i + (D L - (F.wt i : ℤ)) ≤ D L by omega)
      (mul_mem_W (A.polynomial_mem_W (fun _ => by exact_mod_cast hr i)) (hd i))
  test {f n} hf := by
    rw [Finset.mul_sum, map_sum]
    refine (L.Bdd _).sum_mem (fun i _ => ?_)
    rw [mul_smul_comm, ← IsScalarTower.algebraMap_smul (R := k[X]) L.R,
      map_smul, smul_eq_mul, trace_traceDual]
    exact L.Bdd_mono (show F.wt i + (n - F.wt i) ≤ n by omega)
      (L.mul_mem_Bdd
        (L.algebraMap_mem_Bdd.mpr (fun _ => by exact_mod_cast hr i))
        (F.mem_W_iff.mp hf i))

private theorem reconstruct (hs : Ordinary A c)
    (z : Sheet A c → k⟦X⟧) (p : Sheet A c) :
    ∑ i, (∑ q : Sheet A c, z q * A.taylor q.1 (F i)) *
      A.taylor p.1 (A.traceDual F.toBasis i) = z p := by
  classical
  have h (q : Sheet A c) :
      ∑ i, A.taylor q.1 (F i) * A.taylor p.1 (A.traceDual F.toBasis i) =
        if q = p then 1 else 0 :=
    hs.taylor.dot F.toBasis q p
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h]
  simp

end Formula

/-- The dual window given a collection of series killing the section window
under the residue pairing. -/
theorem witnesses (hs : Ordinary A c) (hF : Framed A)
    {m : ℕ} {z : Sheet A c → k⟦X⟧}
    (h : ∀ f ∈ A.W (m - 1 : ℤ),
      coeff m (∑ p, z p * A.taylor p.1 f) = 0) :
    ∃ g : A, Witness g ∧ ∀ p i, i ≤ m → jet p i g = coeff i (z p) := by
  obtain ⟨F, _, hd⟩ := hF
  let b (i : Fin A.deg) := ∑ p, z p * A.taylor p.1 (F i)
  let r (i : Fin A.deg) := Polynomial.taylor (-c) (trunc (m+1) (b i))
  refine ⟨_, witness_sum F r hd ?_, ?_⟩
  · intro i
    rw [Polynomial.natDegree_taylor, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_trunc]
    split
    · have e := h _ (A.W_mono (by omega)
        (mul_mem_W (A.shift_mem c (m-n)) (F.mem_W i)))
      simp_rw [map_mul, map_pow, A.fiber_taylor_sub,
        mul_left_comm (z _) (X ^ _), ← Finset.mul_sum] at e
      rwa [coeff_X_pow_mul', ite_eq_left (by omega), show m-(m-n) = n by omega] at e
    · rfl
  · intro p j hj
    rw [← reconstruct F hs z p, jet_apply, ← sub_eq_zero, ← map_sub]
    refine (X_pow_dvd_iff (n := m+1)).mp ?_ j (by omega)
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun i _ => ?_)
    rw [Algebra.smul_def, map_mul, ← sub_mul, fiber_taylor_poly]
    apply dvd_mul_of_dvd_left
    change X ^ (m+1) ∣ (Polynomial.taylor c (r i) : k⟦X⟧) - b i
    refine X_pow_dvd_iff.mpr (fun k hk => ?_)
    simp [r, Polynomial.taylor_taylor, coeff_trunc, hk]

theorem Witness.zero_coeff (hs : Ordinary A c) {g : A} (hg : Witness g)
    {f : A} {n : ℕ} (hf : f ∈ A.W (n - 1 : ℤ)) :
    coeff n (∑ p : Sheet A c, A.taylor p.1 f * A.taylor p.1 g) = 0 := by
  obtain ⟨r, hr, e⟩ := L.mem_Bdd.mp (hg.test hf)
  simp_rw [← map_mul]
  rw [← hs.trace_taylor_poly e, Polynomial.map_id, Polynomial.coeff_coe]
  by_cases hz : r = 0
  · simp [hz]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [Polynomial.natDegree_taylor]
  specialize hr hz
  omega

/-- The reversed jet row, acting on the window. -/
def row (c : k) (m : ℕ) (g : A) : J A c (m+1) → k :=
  fun i => jet i.1 (m-i.2.val) g

private theorem coeff_mul_split (f g : k⟦X⟧) (m j : ℕ) :
    coeff (j+m) (f*g) =
      (∑ i : Fin j, coeff (j+m-i.val) g * coeff i.val f) +
        (∑ i : Fin (m+1), coeff (m-i.val) g * coeff (j+i.val) f) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [show (j+m).succ = j+(m+1) from rfl, Finset.sum_range_add _ j (m+1), ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  simp [mul_comm, show ∀ i, j+m-(j+i) = m-i by omega]

/-- Action of a dual row on the tail determined by the head. -/
theorem Witness.pair (hs : Ordinary A c) {g : A} (hg : Witness g)
    {m j : ℕ} {f : A} (hf : f ∈ A.W (m - 1 + (j : ℤ))) :
    row c m g ⬝ᵥ tail c (m+1) j f =
      -∑ i : J A c j, jet i.1 (j + m - i.2.val) g * A.jets c j f i := by
  have h := hg.zero_coeff hs (n := j + m)
    (A.W_mono (by omega) hf)
  simp_rw [map_sum, coeff_mul_split, Finset.sum_add_distrib] at h
  rw [eq_neg_iff_add_eq_zero, add_comm, dotProduct,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact h

/-- Representation of any window-annihilating row by a dual section. -/
theorem witness_row (hs : Ordinary A c) (hF : Framed A)
    {m : ℕ} (r : J A c (m+1) → k)
    (h : ∀ f ∈ A.W (m - 1 : ℤ), r ⬝ᵥ A.jets c (m+1) f = 0) :
    ∃ g : A, Witness g ∧ row c m g = r := by
  let z (p : Sheet A c) :=
    mk (fun n => r (p, ⟨m-n, by omega⟩))
  have hz (p : Sheet A c) (i : Fin (m+1)) :
      coeff (m-i.val) (z p) = r (p, i) := by
    rw [coeff_mk]
    congr
    omega
  obtain ⟨g, hg, e⟩ := witnesses hs hF (m := m) (z := z) (by
    intro f hf
    rw [map_sum, ← h f hf, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [mul_comm]
    simpa [hz, jets_apply] using coeff_mul_split (A.taylor p.1 f) (z p) m 0)
  refine ⟨g, hg, ?_⟩
  funext ⟨p, i⟩
  exact (e p _ (Nat.sub_le m i.val)).trans (hz p i)

end RCost
end OAI.NumberTheory.Transcendence.Curves

/-!
## A local loss budget and growth of a dual jet window
-/

namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost

open Cover PowerSeries

variable {k : Type} [Field k]

structure Carry (α : AbsoluteValue k ℝ) (N : ℕ) (r : ℝ) : Prop where
  one : 1 ≤ r
  size : IsNonarchimedean α ∨ (N : ℝ) ≤ r

variable {α : AbsoluteValue k ℝ} {N : ℕ} {r M : ℝ}

namespace Carry
variable (h : Carry α N r)
include h

theorem nonneg : 0 ≤ r := zero_le_one.trans h.one

theorem mono {N' : ℕ} {r' : ℝ} (hN : N' ≤ N) (hr : r ≤ r') :
    Carry α N' r' :=
  ⟨h.one.trans hr, h.size.imp_right (fun h => (Nat.cast_le.mpr hN).trans (h.trans hr))⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → k} (hs : s.card ≤ N)
    (hM : 0 ≤ M) (hf : ∀ i ∈ s, α (f i) ≤ M) :
    α (∑ i ∈ s, f i) ≤ r*M := by
  rcases h.size with hv | hN
  · refine le_trans ?_ (le_mul_of_one_le_left hM h.one)
    rcases Finset.eq_empty_or_nonempty s with rfl | ht
    · simpa using hM
    exact (hv.apply_sum_le_sup ht).trans (Finset.sup'_le _ _ hf)
  · refine (α.sum_le s f).trans ((Finset.sum_le_sum hf).trans ?_)
    simpa using mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hs).trans hN) hM

theorem add {x y : k} (hN : 2 ≤ N) (hx : α x ≤ M) (hy : α y ≤ M) :
    α (x + y) ≤ r*M := by
  simpa using h.sum (f := ![x,y]) (s := Finset.univ) (by simpa using hN)
    ((α.nonneg _).trans hx) (by intro i _; fin_cases i <;> assumption)

theorem sub {x y : k} (hN : 2 ≤ N) (hx : α x ≤ M) (hy : α y ≤ M) :
    α (x - y) ≤ r*M := by
  rw [sub_eq_add_neg]
  exact h.add hN hx (by rwa [α.map_neg])

end Carry

def ShortPS (α : AbsoluteValue k ℝ) (l : ℕ) (f : k⟦X⟧) (M : ℝ) : Prop :=
  ∀ i, i < l → α (coeff i f) ≤ M

variable {l : ℕ}

namespace ShortPS

theorem mono {l' : ℕ} {M' : ℝ} {f : k⟦X⟧} (hf : ShortPS α l f M)
    (hl : l' ≤ l) (hM : M ≤ M') : ShortPS α l' f M' :=
  fun i hi => (hf i (hi.trans_le hl)).trans hM

theorem one : ShortPS α l 1 1 := by
  intro i hi
  rw [coeff_one]
  split <;> simp

theorem mul {f g : k⟦X⟧} {m : ℝ}
    (hf : ShortPS α l f m) (hg : ShortPS α l g M) (h : Carry α N r) (hl : l ≤ N) :
    ShortPS α l (f*g) (r*(m*M)) := by
  intro i hi
  have hm := (α.nonneg _).trans (hf i hi)
  have hM := (α.nonneg _).trans (hg i hi)
  rw [coeff_mul]
  apply h.sum (by simpa using (Nat.succ_le_of_lt (hi.trans_le hl))) (by positivity)
  rintro ⟨a,b⟩ hab
  have : a+b = i := by simpa using hab
  rw [map_mul]
  exact mul_le_mul (hf a (by omega)) (hg b (by omega)) (α.nonneg _) hm

end ShortPS

variable {L : Line k} {A : Cover L} {c : k} {f : A}

def ShortJet (α : AbsoluteValue k ℝ) (c : k) (l : ℕ) (f : A) (M : ℝ) : Prop :=
  ∀ p : Sheet A c, ∀ i, i < l → α (jet p i f) ≤ M

namespace ShortJet

theorem mono {l' : ℕ} {M' : ℝ} (hf : ShortJet α c l f M)
    (hl : l' ≤ l) (hM : M ≤ M') : ShortJet α c l' f M' :=
  fun p i hi => (hf p i (hi.trans_le hl)).trans hM

theorem jets (hf : ShortJet α c l f M) (i : J A c l) :
    α (A.jets c l f i) ≤ M :=
  hf i.1 _ i.2.isLt

theorem of_jets (hf : ∀ i, α (A.jets c l f i) ≤ M) : ShortJet α c l f M :=
  fun p i hi => hf (p, ⟨i, hi⟩)

theorem of_row {m : ℕ} (hf : ∀ i, α (row c m f i) ≤ M) : ShortJet α c (m+1) f M := by
  intro p i hi
  rw [← show m - (m-i) = i by omega]
  exact hf (p, ⟨m-i, by omega⟩)

theorem ps (hf : ShortJet α c l f M) (p : Sheet A c) :
    ShortPS α l (A.taylor p.1 f) M :=
  hf p

theorem shift {l' : ℕ} (hf : ShortJet α c l f M) (hM : 0 ≤ M) (j : ℕ)
    (hl : l' ≤ j + l) :
    ShortJet α c l' ((A.t - algebraMap k A c)^j * f) M := by
  intro p i hi
  rw [jet_shift]
  split
  · exact hf p _ (by omega)
  · simpa

theorem of_shift {l' : ℕ} {j : ℕ}
    (hf : ShortJet α c l ((A.t - algebraMap k A c)^j * f) M)
    (hl : j + l' ≤ l) : ShortJet α c l' f M := by
  intro p i hi
  simpa [jet_shift] using hf p (i+j) (by omega)

end ShortJet

/-- Normalized Taylor series at c of the boundary polynomial. -/
def boundary (L : Line k) (c a : k) : k⟦X⟧ :=
  C a * (Polynomial.taylor c L.d : k⟦X⟧)

theorem taylor_boundary (p : Sheet A c) (a : k) (f : A) :
    A.taylor p.1 (a • L.d • f) = boundary L c a * A.taylor p.1 f := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
    taylor_algebraMap, fiber_taylor_poly, RingHom.id_apply, ← mul_assoc]
  rfl

structure Boundary (α : AbsoluteValue k ℝ) (L : Line k) (c a : k) (l : ℕ)
    (r : ℝ) : Prop where
  unit : IsUnit (boundary L c a)
  short : ShortPS α l (boundary L c a) r
  inv : ShortPS α l (boundary L c a)⁻¹ r

namespace Boundary
variable {a : k} (hb : Boundary α L c a l r)
include hb

theorem mono {l' : ℕ} {r' : ℝ} (hl : l' ≤ l) (hr : r ≤ r') :
    Boundary α L c a l' r' :=
  ⟨hb.unit, hb.short.mono hl hr, hb.inv.mono hl hr⟩

theorem forward (h : Carry α N r) (hl : l ≤ N) (hf : ShortJet α c l f M) :
    ShortJet α c l (a • L.d • f) (r*(r*M)) := by
  intro p i hi
  rw [jet_apply, taylor_boundary]
  exact hb.short.mul (hf.ps p) h hl i hi

theorem backward (h : Carry α N r) (hl : l ≤ N) (hf : ShortJet α c l (a • L.d • f) M) :
    ShortJet α c l f (r*(r*M)) := by
  intro p i hi
  have := hb.inv.mul (hf.ps p) h hl i hi
  rwa [taylor_boundary, ← mul_assoc, PowerSeries.inv_mul_cancel _ (hb.unit.map constantCoeff).ne_zero,
    one_mul] at this

end Boundary

/-- Hypotheses for the local jet arguments to length l. -/
structure Local (α : AbsoluteValue k ℝ) (A : Cover L) (c : k)
    (l : ℕ) (r : ℝ) : Prop where
  ord : Ordinary A c
  frame : Framed A
  carry : Carry α (l*(A.deg+1)) r
  boundary : ∃ a, Boundary α L c a l r
  grow {n : ℕ} (hn : n < l) {f : A} (hf : f ∈ A.W n) {M : ℝ}
    (hM : 0 ≤ M) (hs : ShortJet α c (n+1) f M) :
    ShortJet α c l f (r*M)

namespace Local
variable (h : Local α A c l r)
include h

theorem one : 1 ≤ r := h.carry.one

theorem nonneg : 0 ≤ r := h.carry.nonneg

theorem carry_l : Carry α l r :=
  h.carry.mono (by rw [Nat.mul_add, Nat.mul_one]; omega) le_rfl

theorem carry_j {j : ℕ} (hj : j ≤ l) :
    Carry α (Fintype.card (J A c j)) r := by
  refine h.carry.mono ?_ le_rfl
  rw [Fintype.card_prod, Fintype.card_fin, h.ord.card, Nat.mul_comm]
  exact Nat.mul_le_mul hj (by omega)

theorem witness (hl : D L < l) {g : A} (hg : Witness g) (hM : 0 ≤ M)
    (hs : ShortJet α c (D L + 1) g M) :
    ShortJet α c l g (r^5*M) := by
  obtain ⟨a, hb⟩ := h.boundary
  have := (hb.mono hl le_rfl).forward h.carry_l hl hs
  have hr := h.nonneg
  have := h.grow hl ((A.W _).smul_mem _ hg.clear) (by positivity) this
  exact (hb.backward h.carry_l le_rfl this).mono le_rfl (by apply le_of_eq; ring)

/-- Tail estimate, in dual form. If the first j jet vectors are small,
the next m+1 jets are close to the window for W_{m-1}. -/
theorem dual_tail {m j : ℕ} (hm : D L ≤ m) (hl : j + m < l)
    (hf : f ∈ A.W (m - 1 + (j : ℤ))) (hM : 0 ≤ M) (hs : ShortJet α c j f M)
    {t : J A c (m+1) → k}
    (ht : ∀ x ∈ A.W (m-1 : ℤ), t ⬝ᵥ A.jets c (m+1) x = 0)
    (hb : ∀ i, α (t i) ≤ 1) :
    α (t ⬝ᵥ tail c (m+1) j f) ≤ r^6*M := by
  obtain ⟨g, hg, rfl⟩ := witness_row h.ord h.frame t ht
  have hgs : ShortJet α c l g (r^5) := by
    simpa only [mul_one] using h.witness (by omega) hg zero_le_one
      ((ShortJet.of_row hb).mono (Nat.succ_le_succ hm) le_rfl)
  rw [hg.pair h.ord hf, α.map_neg, show r^6*M = r*(r^5*M) by ring]
  have hr := h.nonneg
  refine (h.carry_j (j := j) (by omega)).sum (by simp) (by positivity)
    (fun i _ => ?_)
  rw [map_mul]
  exact mul_le_mul (hgs _ _ (by omega)) (hs.jets i) (α.nonneg _) (by positivity)

end Local
end RCost
end OAI.NumberTheory.Transcendence.Curves

/-!
## Boundary Taylor bounds on puncture-free disks
-/

namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open PowerSeries
open scoped Polynomial

variable {k : Type} [Field k] {α : AbsoluteValue k ℝ} {l : ℕ} {r : ℝ}

private theorem geometric_coeff (a : k) (n : ℕ) :
    coeff n (1 - C a * X)⁻¹ = a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := congrArg (coeff (n+1))
      (PowerSeries.mul_inv_cancel (1 - C a * X) (by simp)).symm
    rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul, ih] at h
    rw [pow_succ', ← sub_eq_zero, ← h]
    simp [coeff_one]

private theorem geometric_short (hr : 1 ≤ r) (a : k) (ha : α a ≤ r) :
    ShortPS α l (1 - C a * X) (r ^ l) ∧
      ShortPS α l (1 - C a * X)⁻¹ (r ^ l) := by
  constructor
  · intro i hi
    rw [map_sub, coeff_one, coeff_C_mul, coeff_X]
    have h : 1 ≤ r^l := one_le_pow₀ hr
    have h' := ha.trans (le_self_pow₀ hr (by omega : l ≠ 0))
    rcases i with _|_|i
    · simpa
    · simpa [α.map_neg]
    · simpa using zero_le_one.trans h
  · intro i hi
    rw [geometric_coeff, map_pow]
    exact (pow_le_pow_left₀ (α.nonneg _) ha _).trans (pow_le_pow_right₀ hr hi.le)

private def normPoly (c : k) (p : k[X]) : k⟦X⟧ :=
  C (p.eval c)⁻¹ * (Polynomial.taylor c p : k⟦X⟧)

private theorem normPoly_mul (c : k) (p q : k[X]) :
    normPoly c (p*q) = normPoly c p * normPoly c q := by
  simp [normPoly, Polynomial.taylor_mul]
  ring

private theorem normPoly_of_constant (c : k) {p : k[X]} (hp : p.natDegree = 0)
    (hne : p.eval c ≠ 0) : normPoly c p = 1 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hp] at hne ⊢
  simp only [Polynomial.eval_C] at hne
  simp [normPoly, ← map_mul, hne]

private theorem normPoly_linear (c a : k) (hne : a - c ≠ 0) :
    normPoly c (Polynomial.X - Polynomial.C a) = 1 - C (a - c)⁻¹ * X := by
  have h : C (a - c)⁻¹ * (C a - C c) = 1 := by
    rw [← map_sub, ← map_mul, inv_mul_cancel₀ hne, map_one]
  simp [normPoly]
  rw [← neg_sub a c, inv_neg, map_neg]
  linear_combination h

private theorem normPoly_short [IsAlgClosed k] (h : Carry α l r)
    (c : k) (p : k[X]) (hd : ∀ a, α (a - c) < r⁻¹ → p.eval a ≠ 0) :
    ShortPS α l (normPoly c p) (r ^ ((l+1)*p.natDegree)) ∧
      ShortPS α l (normPoly c p)⁻¹ (r ^ ((l+1)*p.natDegree)) := by
  have hr : 0 < r := zero_lt_one.trans_le h.one
  generalize he : p.natDegree = n
  induction n generalizing p with
  | zero =>
    rw [normPoly_of_constant _ he (hd c (by simpa)), show (1 : k⟦X⟧)⁻¹ = 1 by
      simp,
      Nat.mul_zero, pow_zero]
    exact ⟨ShortPS.one, ShortPS.one⟩
  | succ n ih =>
    have hp : p ≠ 0 := by rintro rfl; simp at he
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree hp, he]
      positivity)
    have hge : r⁻¹ ≤ α (a-c) := not_lt.mp (fun he => hd a he ha)
    have hne : a - c ≠ 0 := by intro e; simp [e] at hge; linarith
    have hle : α (a-c)⁻¹ ≤ r := by
      rw [map_inv₀]
      simpa using one_div_le_one_div_of_le (by positivity) hge
    obtain ⟨hab, hai⟩ := geometric_short (l := l) h.one _ hle
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr ha
    rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp),
      Polynomial.natDegree_X_sub_C] at he
    simp_rw [Polynomial.eval_mul] at hd
    obtain ⟨hqb, hqi⟩ := ih q (fun b hb => right_ne_zero_of_mul (hd b hb)) (by omega)
    rw [normPoly_mul, normPoly_linear _ _ hne, PowerSeries.mul_inv_rev,
      Nat.mul_add, Nat.mul_one, pow_add, pow_succ]
    exact ⟨(hab.mul hqb h le_rfl).mono le_rfl (by apply le_of_eq; ring),
      (hqi.mul hai h le_rfl).mono le_rfl (by apply le_of_eq; ring)⟩

theorem boundary_unit {L : Line k} {c a : k} (hc : L.d.eval c ≠ 0) (ha : a ≠ 0) :
    IsUnit (boundary L c a) := by
  rw [isUnit_iff_constantCoeff, boundary, map_mul, ← coeff_zero_eq_constantCoeff_apply
    (φ := (Polynomial.taylor c L.d : k⟦X⟧)), Polynomial.coeff_coe, Polynomial.taylor_coeff_zero]
  simpa using (mul_ne_zero ha hc).isUnit

theorem boundary_of_disk [IsAlgClosed k] {L : Line k} {c : k}
    (h : Carry α l r) (hd : ∀ a, α (a - c) < r⁻¹ → L.d.eval a ≠ 0) :
    Boundary α L c (L.d.eval c)⁻¹ l (r ^ ((l+1)*L.d.natDegree)) := by
  have hc := hd c (by simpa using zero_lt_one.trans_le h.one)
  obtain ⟨hb, hi⟩ := normPoly_short h c L.d hd
  exact ⟨boundary_unit hc (inv_ne_zero hc), hb, hi⟩

end RCost
end OAI.NumberTheory.Transcendence.Curves

/-!
## Retractions and lifts
-/

namespace OAI.NumberTheory.Transcendence.Curves.RCost

open Cover
open scoped Classical

section Retraction

variable {k V I : Type} [Field k] [AddCommGroup V] [Module k V]

structure Retraction (α : AbsoluteValue k ℝ) (f : V →ₗ[k] (I → k)) where
  back : (I → k) →ₗ[k] V
  left : ∀ x, back (f x) = x
  bound : ∀ j i, α (f (back (Pi.single j 1)) i) ≤ 1
  diff : ∀ j i, α ((Pi.single j 1 : I → k) i - f (back (Pi.single j 1)) i) ≤ 1

namespace Retraction

theorem exists_of_injective [Finite I] (α : AbsoluteValue k ℝ) (f : V →ₗ[k] (I → k))
    (hf : Function.Injective f) : Nonempty (Retraction α f) := by
  obtain ⟨p, hp, hb, hd⟩ := Arith.Gauge.exists_retraction α f hf
  exact ⟨p, hp, hb, hd⟩

variable {α : AbsoluteValue k ℝ} {f : V →ₗ[k] (I → k)} (p : Retraction α f)

def mat (i j : I) : k :=
  f (p.back (Pi.single j 1)) i

def diffMat (i j : I) : k :=
  (Pi.single j 1 : I → k) i - p.mat i j

variable [Fintype I]

theorem mul (x : I → k) (i : I) :
    p.mat i ⬝ᵥ x = f (p.back x) i := by
  conv_rhs => rw [show x = ∑ j, x j • Pi.single j (1:k) by
    ext; simp [Finset.sum_apply, Pi.single_apply]]
  simp [Finset.sum_apply, mat, dotProduct, mul_comm]

theorem diff_mul (x : I → k) (i : I) :
    p.diffMat i ⬝ᵥ x = x i - f (p.back x) i := by
  rw [← p.mul]
  simp [diffMat, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem kill (x : V) (i : I) :
    p.diffMat i ⬝ᵥ f x = 0 := by
  rw [p.diff_mul, p.left, sub_self]

theorem error_le {x y : I → k} {r M : ℝ}
    (h : Carry α (Fintype.card I) r) (hM : 0 ≤ M)
    (hy : ∀ i, α (x i - y i) ≤ M) (i : I) :
    α (f (p.back x) i - f (p.back y) i) ≤ r*M := by
  rw [← p.mul, ← p.mul, ← dotProduct_sub, dotProduct]
  apply h.sum (by simp) hM
  intro j _
  rw [map_mul]
  exact (mul_le_of_le_one_left (α.nonneg _) (p.bound j i)).trans (hy j)

end Retraction
end Retraction

variable {k : Type} [Field k] {L : Line k} {A : Cover L} {c : k}

/-- Window map. -/
abbrev window (A : Cover L) (c : k) (m : ℕ) :
    A.W (m-1 : ℤ) →ₗ[k] (J A c (m+1) → k) :=
  A.Wjets (m-1 : ℤ) c (m+1)

theorem Framed.window_injective (hF : Framed A) (hs : Ordinary A c) (m : ℕ) :
    Function.Injective (window A c m) := by
  obtain ⟨F, _⟩ := hF
  exact F.Wjets_injective hs (by omega)

namespace Local
variable {α : AbsoluteValue k ℝ} {l m j : ℕ} {r M : ℝ}
variable (h : Local α A c l r)
include h

theorem tail_error (p : Retraction α (window A c m)) (hm : D L ≤ m) (hl : j + m < l)
    {f : A} (hf : f ∈ A.W (m - 1 + (j : ℤ))) (hM : 0 ≤ M) (hs : ShortJet α c j f M)
    (i : J A c (m+1)) :
    α (tail c (m+1) j f i - window A c m (p.back (tail c (m+1) j f)) i) ≤ r^6*M := by
  rw [← p.diff_mul]
  exact h.dual_tail hm hl hf hM hs (fun x hx => p.kill ⟨x, hx⟩ i) (fun k => p.diff k i)

private theorem lift_core (p : Retraction α (window A c m))
    (hm : D L ≤ m) (hl : j + m < l)
    (y : J A c j → k) (hM : 0 ≤ M) (hy : ∀ i, α (y i) ≤ M) :
    ∃ x ∈ A.W (m - 1 + (j : ℤ)), A.jets c j x = y ∧ ShortJet α c l x (r^7*M) := by
  obtain ⟨F, hw, _⟩ := h.frame
  obtain ⟨f, he⟩ := F.Wjets_surjective (m := m - 1 + (j : ℤ)) h.ord
    (by intro i; have := hw i; omega) y
  rw [Wjets_apply] at he
  have hs : ShortJet α c j (f : A) M := ShortJet.of_jets (by rwa [he])
  let g := p.back (tail c (m+1) j (f : A))
  let x := (f : A) - (A.t - algebraMap k A c)^j * (g : A)
  have hx : x ∈ A.W (m - 1 + (j : ℤ)) :=
    Submodule.sub_mem _ f.property (A.W_mono (by omega)
      (mul_mem_W (A.shift_mem c j) g.property))
  have he' : A.jets c j x = y := by
    simp [x, jets_shift_zero, he]
  refine ⟨x, hx, he', ?_⟩
  rw [show r^7*M = r*(r^6*M) by ring]
  refine h.grow hl (A.W_mono (by omega) hx) (by have := h.nonneg; positivity) ?_
  intro q i hi
  dsimp [x]
  rw [map_sub, jet_shift]
  split
  · have := h.tail_error p hm hl f.property hM hs (q, ⟨i-j, by omega⟩)
    change α (jet q (j + (i-j)) f - jet q (i-j) g) ≤ _ at this
    rwa [show j + (i-j) = i by omega] at this
  · rw [sub_zero]
    exact (hs q i (by omega)).trans (le_mul_of_one_le_left hM (one_le_pow₀ h.one))

theorem retraction (m : ℕ) : Nonempty (Retraction α (window A c m)) :=
  Retraction.exists_of_injective α _ (h.frame.window_injective h.ord m)

/-- Quantitative lift from arbitrary jets, without iterating one-jet lifts. -/
theorem lift {n : ℤ} (hl : j + D L < l)
    (hn : L.d.natDegree + (j : ℤ) ≤ n)
    (y : J A c j → k) (hM : 0 ≤ M) (hy : ∀ i, α (y i) ≤ M) :
    ∃ x ∈ A.W n, A.jets c j x = y ∧ ShortJet α c l x (r^7*M) := by
  obtain ⟨p⟩ := h.retraction (D L)
  obtain ⟨x, hx, hxx⟩ := h.lift_core p le_rfl hl y hM hy
  exact ⟨x, A.W_mono (by unfold D; omega) hx, hxx⟩

end Local
end OAI.NumberTheory.Transcendence.Curves.RCost
