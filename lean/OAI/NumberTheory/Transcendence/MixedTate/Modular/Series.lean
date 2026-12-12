module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Identification
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SimplicityInputs
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.FD

/-!
# q-series and Hecke operators

We use `HasQ`, a convenient form of the q-expansion predicate, to do
calculations even without a level condition. Basic operations include
dilating (slash by V), selecting a residue class of indices (`selectQ`),
and a sum of upper-triangular slashes for fixed diagonals.

As an application we prove the formula for the coefficients of the Hecke
operator and the equivalence of eigenform conditions.
-/

@[expose] public section
noncomputable section

open CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups
open Function.Periodic

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

/-- Having a q-expansion with given coefficients. -/
def HasQ (h : ℝ) (f : ℍ → ℂ) (c : ℕ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n => c n * qParam h z ^ n) (f z)

variable {k : ℤ} {N : ℕ} {h : ℝ} {f g : ℍ → ℂ} {c c' : ℕ → ℂ}

theorem hasQ (f : CuspForm (Gamma1 N) k) : HasQ 1 f (coeff f) :=
  qSum one_pos (one_period N) f

theorem mem_strictPeriods_gamma (N : ℕ) :
    (N : ℝ) ∈ (Γ(N) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

theorem hasQ_gamma [NeZero N] (f : CuspForm Γ(N) k) :
    HasQ N f (fun n => (qExpansion N f).coeff n) :=
  qSum (Nat.cast_pos.mpr (NeZero.pos N)) (mem_strictPeriods_gamma N) f

namespace HasQ

theorem congr (hf : HasQ h f c) (e : ∀ n, c n = c' n) : HasQ h f c' :=
  funext e ▸ hf

theorem ext (hf : HasQ h f c) (hg : HasQ h g c') (e : ∀ n, c n = c' n) : f = g :=
  funext fun z => (hf.congr e z).unique (hg z)

theorem zero (h : ℝ) : HasQ h 0 (fun _ => 0) :=
  fun _ => by simpa only [zero_mul] using! hasSum_zero

theorem add (hf : HasQ h f c) (hg : HasQ h g c') :
    HasQ h (f + g) (fun n => c n + c' n) := fun z => by
  simpa only [add_mul] using! (hf z).add (hg z)

theorem sub (hf : HasQ h f c) (hg : HasQ h g c') :
    HasQ h (f - g) (fun n => c n - c' n) := fun z => by
  simpa only [sub_mul] using! (hf z).sub (hg z)

theorem smul (hf : HasQ h f c) (a : ℂ) : HasQ h (a • f) (fun n => a * c n) := fun z => by
  simpa only [mul_assoc] using! (hf z).mul_left a

theorem sum {ι : Type*} {f : ι → ℍ → ℂ} {c : ι → ℕ → ℂ} {s : Finset ι}
    (hf : ∀ i ∈ s, HasQ h (f i) (c i)) :
    HasQ h (∑ i ∈ s, f i) (fun n => ∑ i ∈ s, c i n) := fun z => by
  simp only [Finset.sum_mul, Finset.sum_apply]
  exact hasSum_sum fun i hi => hf i hi z

theorem coeff_zero (hf : HasQ h 0 c) (hh : 0 < h) (n : ℕ) : c n = 0 := by
  let z : CuspForm (Gamma1 1) 2 := 0
  have an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h z) 0 :=
    analyticAt_cuspFunction_zero hh (fun _ => rfl) z.holo'
      (isBoundedAtImInfty_of_hasSum_qExpansion hh hf)
  refine (qExpansion_coeff_unique z hh an hf n).trans ?_
  change (qExpansion h 0).coeff n = 0
  rw [qExpansion_zero, map_zero]

theorem unique (hf : HasQ h f c) (hf' : HasQ h f c') (hh : 0 < h) (n : ℕ) :
    c n = c' n := by
  have e := hf.sub hf'
  rw [sub_self] at e
  exact sub_eq_zero.mp (e.coeff_zero hh n)

theorem coeff_eq {f : CuspForm (Gamma1 N) k} (hf : HasQ 1 f c) (n : ℕ) :
    coeff f n = c n :=
  (hasQ f).unique hf one_pos n

/-! ### Dilation -/

variable {d : ℕ}

theorem thin_iff {w x : ℂ} (hd : 0 < d) (hc : ∀ n, ¬ d ∣ n → c n = 0) :
    HasSum (fun n => c (d*n) * (w^d)^n) x ↔ HasSum (fun n => c n * w^n) x := by
  simp_rw [← pow_mul]
  exact (mul_right_injective₀ hd.ne').hasSum_iff (f := fun n => c n * w^n) (fun n hn => by
    rw [hc, zero_mul]
    rintro ⟨m, rfl⟩
    exact hn ⟨m, rfl⟩)

theorem dilate_series {w x : ℂ} (hd : 0 < d) (hs : HasSum (fun n => c n * (w^d)^n) x) :
    HasSum (fun n => (if d ∣ n then c (n/d) else 0) * w^n) x := by
  apply (thin_iff hd (c := fun n => if d ∣ n then c (n/d) else 0)
    (fun n hn => ite_eq_right hn)).mp
  exact hs.congr_fun fun n => by rw [ite_eq_left (dvd_mul_right ..), Nat.mul_div_cancel_left _ hd]

theorem from_scaled (hf : HasQ d f c) (k : ℤ) (hd : 0 < d) :
    HasQ 1 (f ∣[k] Vmat d) (fun n => (d : ℂ)^(k-1) * c n) := by
  intro z
  rw [slash_V hd, mul_comm]
  have e : qParam d (toReal (Vmat d) • z : ℍ) = qParam 1 z := by
    rw [smul_V hd]
    simp only [qParam, Complex.ofReal_natCast, Complex.ofReal_one, div_one]
    congr 1
    have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  simp_rw [mul_assoc, ← e]
  exact (hf _).mul_left _

theorem widen (hf : HasQ 1 f c) (hd : 0 < d) :
    HasQ d f (fun n => if d ∣ n then c (n/d) else 0) := by
  intro z
  apply dilate_series hd
  have e : qParam d z ^ d = qParam 1 z := by
    simp only [qParam, Complex.ofReal_natCast, Complex.ofReal_one,
      ← Complex.exp_nat_mul, div_one]
    congr 1
    exact mul_div_cancel₀ _ (by exact_mod_cast hd.ne')
  rw [e]
  exact hf z

theorem slash_Vmat (hf : HasQ 1 f c) (k : ℤ) (hd : 0 < d) :
    HasQ 1 (f ∣[k] Vmat d) (fun n => (d : ℂ)^(k-1) * if d ∣ n then c (n/d) else 0) :=
  (hf.widen hd).from_scaled k hd

/-! ### Translation and residue selection -/

open ZMod

theorem translate [NeZero d] (hf : HasQ 1 f c) (k : ℤ) (b : ℤ) :
    HasQ 1 (f ∣[k] Umat (b/d)) (fun n => stdAddChar ((n : ZMod d) * (b : ZMod d)) * c n) := by
  intro z
  rw [slash_U]
  have e : qParam 1 (toReal (Umat (b/d)) • z : ℍ) =
      qParam 1 z * stdAddChar (b : ZMod d) := by
    rw [smul_U, stdAddChar_coe]
    simp [qParam, mul_add, Complex.exp_add, mul_div_assoc]
  refine (hf _).congr_fun (fun n => ?_)
  beta_reduce
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, e, mul_pow]
  ring

theorem invariant_iff (hf : HasQ 1 f c) (k : ℤ) (hd : 0 < d) :
    f ∣[k] Umat (1/d) = f ↔ ∀ n, ¬ d ∣ n → c n = 0 := by
  have : NeZero d := ⟨hd.ne'⟩
  have h := hf.translate (d := d) k 1
  simp only [Int.cast_one, mul_one] at h
  constructor
  · intro e n hn
    rw [e] at h
    have h' := h.unique hf one_pos n
    by_contra hn'
    exact hn ((natCast_eq_zero_iff ..).mp (injective_stdAddChar <| by
      rw [AddChar.map_zero_eq_one]
      exact mul_left_eq_self₀.mp h' |>.resolve_right hn'))
  · intro t
    refine h.ext hf fun n => ?_
    by_cases hd : d ∣ n
    · rw [(natCast_eq_zero_iff ..).mpr hd, AddChar.map_zero_eq_one, one_mul]
    · rw [t n hd, mul_zero]

end HasQ

section Select
variable {d : ℕ} [NeZero d]
open ZMod

/-- Selecting coefficients with index in a given residue class. -/
def selectQ (k : ℤ) (r : ZMod d) (f : ℍ → ℂ) : ℍ → ℂ :=
  (d : ℂ)⁻¹ • ∑ b : ZMod d, stdAddChar (-(r*b)) • f ∣[k] Umat (b.val/d)

theorem HasQ.shift (hf : HasQ 1 f c) (k : ℤ) (b : ZMod d) :
    HasQ 1 (f ∣[k] Umat (b.val/d)) (fun n => stdAddChar ((n : ZMod d) * b) * c n) := by
  simpa only [Int.cast_natCast, natCast_zmod_val] using hf.translate (d := d) k b.val

theorem HasQ.select (hf : HasQ 1 f c) (k : ℤ) (r : ZMod d) :
    HasQ 1 (selectQ k r f) (fun n => if (n : ZMod d) = r then c n else 0) := by
  have h (b : ZMod d) : HasQ 1 (stdAddChar (-(r*b)) • f ∣[k] Umat (b.val/d))
      (fun n => stdAddChar (b * ((n : ZMod d) - r)) * c n) := by
    refine ((hf.shift k b).smul _).congr fun n => ?_
    rw [← mul_assoc, ← AddChar.map_add_eq_mul,
      show -(r*b) + (n : ZMod d)*b = b * (n - r : ZMod d) by ring]
  refine ((HasQ.sum fun b _ => h b).smul _).congr fun n => ?_
  rw [← Finset.sum_mul, AddChar.sum_mulShift _ (isPrimitive_stdAddChar _), card]
  simp only [sub_eq_zero]
  split
  · exact inv_mul_cancel_left₀ (NeZero.ne _) _
  · simp

theorem HasQ.select_shift (hf : HasQ 1 f c) (k : ℤ) (r b : ZMod d) :
    selectQ k r f ∣[k] Umat (b.val/d) = stdAddChar (r*b) • selectQ k r f := by
  have h := hf.select k r
  refine (h.shift k b).ext (h.smul _) fun n => ?_
  by_cases e : (n : ZMod d) = r
  · rw [e]
  · rw [ite_eq_right e, mul_zero, mul_zero]

theorem HasQ.select_ne_zero (hf : HasQ 1 f c) (k : ℤ) (r : ZMod d)
    {n : ℕ} (hn : (n : ZMod d) = r) (h : c n ≠ 0) :
    selectQ k r f ≠ 0 := by
  intro e
  have t := hf.select k r
  rw [e] at t
  exact h ((ite_eq_left hn).symm.trans (t.coeff_zero one_pos n))

theorem Global.select (hf : Global k f) (r : ZMod d) :
    Global k (selectQ k r f) :=
  (sum fun _ _ => (hf.slash _).smul _).smul _

theorem sum_zmod {A : Type*} [AddCommMonoid A] (v : ℕ → A) :
    ∑ b : ZMod d, v b.val = ∑ b ∈ Finset.range d, v b :=
  Finset.sum_bij' (fun b _ => b.val) (fun b _ => (b : ZMod d))
    (fun b _ => Finset.mem_range.mpr b.val_lt)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ => natCast_zmod_val _)
    (fun _ h => val_cast_of_lt (Finset.mem_range.mp h))
    (fun _ _ => rfl)

theorem selectQ_zero (k : ℤ) (f : ℍ → ℂ) :
    selectQ k (0 : ZMod d) f = (d : ℂ)⁻¹ •
      ∑ b ∈ Finset.range d, f ∣[k] Umat (b/d) := by
  rw [selectQ, ← sum_zmod]
  simp

theorem HasQ.select_zero (hf : HasQ 1 f c) (k : ℤ) (z : ℍ) :
    HasSum (fun n => c (d*n) * (qParam 1 z ^ d)^n) (selectQ k (0 : ZMod d) f z) := by
  have h := hf.select k (0 : ZMod d)
  simp only [natCast_eq_zero_iff] at h
  exact ((thin_iff (c := fun n => if d ∣ n then c n else 0) (NeZero.pos d)
    (fun n hn => ite_eq_right hn)).mpr (h z)).congr_fun fun n => by rw [ite_eq_left (dvd_mul_right ..)]

end Select

/-! ### Sum with fixed diagonals -/

section Upper
variable {a d : ℕ}

theorem sum_B (ha : 0 < a) [NeZero d] (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (∑ b ∈ Finset.range d, f ∣[k] Bmat a b d) z =
      (a : ℂ)^(k-1) * selectQ k (0 : ZMod d) f (toReal (Bmat a 0 d) • z) := by
  have hd := NeZero.pos d
  have h : 0 < (a : ℚ)*d := by positivity
  rw [selectQ_zero, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_apply,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : toReal (Umat (b/d)) • (toReal (Bmat a 0 d) • z) =
      toReal (Bmat a b d) • z := by
    apply UpperHalfPlane.ext
    rw [smul_U, smul_B h, smul_B h, Rat.cast_zero, add_zero, Rat.cast_div, add_div]
  rw [slash_B h, slash_U, e, Rat.cast_natCast, Rat.cast_natCast]
  ring

theorem HasQ.sum_B (hf : HasQ 1 f c) (k : ℤ) (ha : 0 < a) (hd : 0 < d) :
    HasQ 1 (∑ b ∈ Finset.range d, f ∣[k] Bmat a b d)
      (fun n => (a : ℂ)^(k-1) * if a ∣ n then c (d*(n/a)) else 0) := by
  intro z
  have : NeZero d := ⟨hd.ne'⟩
  rw [Modular.sum_B ha]
  have e : qParam 1 (toReal (Bmat a 0 d) • z : ℍ) ^ d = qParam 1 z ^ a := by
    rw [smul_B (by positivity)]
    simp only [qParam, Rat.cast_natCast, Rat.cast_zero, add_zero, Complex.ofReal_one,
      div_one, ← Complex.exp_nat_mul]
    have : (d : ℂ) ≠ 0 := NeZero.ne _
    congr 1
    field_simp
  beta_reduce
  simp_rw [mul_assoc]
  apply HasSum.mul_left
  apply dilate_series (c := fun n => c (d*n)) ha
  rw [← e]
  exact hf.select_zero k _

end Upper

namespace Weight

theorem newform_weight_pow (m : ℕ) (a : ℂ) : a^(wt m - 1) = a^(m+1) := by
  rw [show wt m - 1 = ↑(m + 1) by unfold wt; omega, zpow_natCast]

/-- The nebentype with the weight factor. -/
def neb (m : ℕ) (ε : DirichletCharacter ℂ N) (a : ℕ) : ℂ := (a : ℂ)^(m+1) * ε a

variable {m t : ℕ}

theorem neb_one (m : ℕ) (ε : DirichletCharacter ℂ N) : neb m ε 1 = 1 := by simp [neb]

private theorem filter_divisors (ht : 0 < t) (n : ℕ) :
    (t.gcd n).divisors = t.divisors.filter (· ∣ n) := by
  ext d
  simp [Nat.dvd_gcd_iff, Nat.mem_divisors, ht.ne', (Nat.gcd_pos_of_pos_left n ht).ne']

theorem hasQ_op (m : ℕ) (ε : DirichletCharacter ℂ N) (hf : HasQ 1 f c) (ht : 0 < t) :
    HasQ 1 (op m ε t f) (heckeCoeff (neb m ε) c t) := by
  have h (a : ℕ) (ha : a ∈ t.divisors) :
      HasQ 1 (ε a • ∑ b ∈ Finset.range (t/a), f ∣[wt m] Bmat a b ((t/a : ℕ) : ℚ))
        (fun n => if a ∣ n then neb m ε a * c (t/a*(n/a)) else 0) := by
    have hd := (Nat.mem_divisors.mp ha).1
    refine ((hf.sum_B _ (Nat.pos_of_dvd_of_pos hd ht) (Nat.div_pos (Nat.le_of_dvd ht hd)
      (Nat.pos_of_dvd_of_pos hd ht))).smul _).congr fun n => ?_
    rw [newform_weight_pow, neb]
    split <;> ring
  refine (HasQ.sum h).congr fun n => ?_
  rw [heckeCoeff, filter_divisors ht, Finset.sum_filter]

/-! ### The eigenform test -/

variable {ε : DirichletCharacter ℂ N}

theorem heckeCoeff_one (m : ℕ) (ε : DirichletCharacter ℂ N) (c : ℕ → ℂ) (t : ℕ) :
    heckeCoeff (neb m ε) c t 1 = c t := by simp [heckeCoeff, neb_one]

theorem Hecke.eq_heckeCoeff (h : Hecke m ε c) (hc : c 0 = 0) (ht : 0 < t) (n : ℕ) :
    c t * c n = heckeCoeff (neb m ε) c t n := by
  obtain rfl|hn := Nat.eq_zero_or_pos n
  · simp [heckeCoeff, hc]
  · exact h t n ht hn

theorem op_eigen_iff (hf : HasQ 1 f c) (ht : 0 < t) (a : ℂ) :
    op m ε t f = a • f ↔ ∀ n, heckeCoeff (neb m ε) c t n = a * c n := by
  have h := hasQ_op m ε hf ht
  refine ⟨?_, h.ext (hf.smul a)⟩
  intro e
  rw [e] at h
  exact h.unique (hf.smul a) one_pos

theorem op_eigen_one (hf : HasQ 1 f c) (ht : 0 < t) {a : ℂ}
    (h : op m ε t f = a • f) : c t = a * c 1 :=
  (heckeCoeff_one m ε c t).symm.trans ((op_eigen_iff hf ht _).mp h 1)

theorem op_eigen_norm (hf : HasQ 1 f c) (hc : c 1 = 1) (ht : 0 < t)
    (h : ∃ a : ℂ, op m ε t f = a • f) : op m ε t f = c t • f := by
  obtain ⟨a, h⟩ := h
  rwa [op_eigen_one hf ht h, hc, mul_one]

theorem Hecke.op {f : Forms m N} (h : Hecke m ε (coeff f)) (ht : 0 < t) :
    op m ε t f = coeff f t • (f : ℍ → ℂ) :=
  (op_eigen_iff (hasQ f) ht _).mpr fun n => (h.eq_heckeCoeff (coeff_zero f) ht n).symm

theorem Newform.op_eq (f : Newform m) (ht : 0 < t) :
    op m f.eps t f = f.a t • (f : ℍ → ℂ) :=
  f.hecke.op ht

theorem eigen_iff (f : Forms m N) (h₁ : coeff f 1 = 1) :
    Hecke m ε (coeff f) ↔ ∀ t, 0 < t → ∃ c : ℂ, op m ε t f = c • (f : ℍ → ℂ) := by
  refine ⟨fun h t ht => ⟨_, h.op ht⟩, ?_⟩
  intro h t n ht _
  exact ((op_eigen_iff (hasQ f) ht _).mp
    (op_eigen_norm (hasQ f) h₁ ht (h t ht)) n).symm

/-! ### Indexing the sum by upper triangular matrices -/

/-- Finite index set for the Hecke operator. -/
def Index (t : ℕ) := Σ a : t.divisors, Fin (t/a.val)

instance : Fintype (Index t) := by unfold Index; infer_instance

namespace Index

def a (i : Index t) := i.1.val
def d (i : Index t) := t / i.a
def b (i : Index t) := i.2.val

theorem dvd (i : Index t) : i.a ∣ t := (Nat.mem_divisors.mp i.1.property).1
theorem pos (i : Index t) : 0 < t := Nat.pos_of_ne_zero (Nat.mem_divisors.mp i.1.property).2

theorem mul (i : Index t) : i.a * i.d = t := Nat.mul_div_cancel' i.dvd
theorem lt (i : Index t) : i.b < i.d := i.2.isLt

theorem a_pos (i : Index t) : 0 < i.a := Nat.pos_of_dvd_of_pos i.dvd i.pos
theorem d_pos (i : Index t) : 0 < i.d := Nat.zero_le _ |>.trans_lt i.lt

def mat (i : Index t) := Bmat i.a i.b i.d

theorem pos_q (i : Index t) : 0 < (i.a : ℚ)*i.d := by rw [← Nat.cast_mul, mul, Nat.cast_pos]; exact i.pos

theorem det_pos (i : Index t) : 0 < i.mat.det.val := pos_B i.pos_q _

end Index

theorem op_eq_sum (m : ℕ) (ε : DirichletCharacter ℂ N) (t : ℕ) (f : ℍ → ℂ) :
    op m ε t f = ∑ i : Index t, ε i.a • f ∣[wt m] i.mat := by
  change op m ε t f = ∑ i : (Σ a : t.divisors, Fin (t/a.val)),
    ε i.1.val • f ∣[wt m] Bmat i.1.val i.2.val ((t/i.1.val : ℕ) : ℚ)
  rw [Fintype.sum_sigma, op, ← Finset.sum_attach]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Fin.sum_univ_eq_sum_range, Finset.smul_sum]

/-! ### Transporting slash relations -/

namespace CarriesRelations
variable {σ : Gal(ℂ/ℚ)}

theorem sum {ι : Type} [Fintype ι] (h : CarriesRelations m σ f g)
    (b : ι → ℂ) (A : ι → G) (hA : ∀ i, 0 < (A i).det.val)
    (e : ∑ i, b i • f ∣[wt m] A i = 0) :
    ∑ i, σ (b i) • g ∣[wt m] A i = 0 := by
  let t := (Fintype.equivFin ι).symm
  rw [← Equiv.sum_comp t] at e ⊢
  exact h _ _ _ (fun i => hA (t i)) e

theorem sum_eq {ι : Type} [Fintype ι] (h : CarriesRelations m σ f g)
    (b : ι → ℂ) (A : ι → G) (hA : ∀ i, 0 < (A i).det.val) (z : ℂ)
    (e : ∑ i, b i • f ∣[wt m] A i = z • f) :
    ∑ i, σ (b i) • g ∣[wt m] A i = σ z • g := by
  have t := h.sum (Option.elim' (-z) b) (Option.elim' 1 A)
    (by rintro (_|i)
        · simp
        · exact hA i)
  apply sub_eq_zero.mp
  rw [sub_eq_neg_add]
  simpa [Fintype.sum_option, SlashAction.slash_one, e] using t

theorem slash_eq (h : CarriesRelations m σ f g) {A : G} (hA : 0 < A.det.val) (z : ℂ)
    (e : f ∣[wt m] A = z • f) : g ∣[wt m] A = σ z • g := by
  simpa using h.sum_eq (fun _ : Unit => 1) (fun _ => A) (fun _ => hA) z (by simpa)

theorem invAt (h : CarriesRelations m σ f g) {Γ : Subgroup SL(2, ℤ)}
    (hf : InvAt (wt m) Γ f) : InvAt (wt m) Γ g := by
  intro γ hγ
  simpa only [slash_qsl, map_one, one_smul] using h.slash_eq
    (A := qsl γ) (by rw [qsl_det]; exact one_pos) 1 (by rw [one_smul, slash_qsl, hf γ hγ])

theorem coeff {f : Newform m} (g : Forms m N) (h : CarriesRelations m σ f g)
    (ε : DirichletCharacter ℂ f.level) (hε : ∀ d, ε d = σ (f.eps d)) (t : ℕ) :
    coeff g t = σ (f.a t) * coeff g 1 := by
  obtain rfl|ht := Nat.eq_zero_or_pos t
  · simp [coeff_zero]
  apply op_eigen_one (ε := ε) (hasQ g) ht
  have e := f.op_eq ht
  rw [op_eq_sum] at e ⊢
  simp_rw [hε]
  exact h.sum_eq _ _ Index.det_pos _ e

end CarriesRelations

/-! ### Finiteness -/

/-- Simultaneous diamond realization (also extended by zero on non-units). -/
private theorem diamondOp (m : ℕ) (d : ZMod N) :
    ∃ L : Module.End ℂ (ℍ → ℂ), ∀ (f : ℍ → ℂ) (ε : DirichletCharacter ℂ N),
      HasCharacter m f ε → L f = ε d • f := by
  by_cases hd : IsUnit d
  · obtain ⟨γ, hγ, rfl⟩ := diamond_lift d hd
    exact ⟨⟨⟨fun f => f ∣[wt m] γ, SlashAction.add_slash _ _⟩,
      fun c f => SL_smul_slash _ _ f c⟩, fun _ _ h => h γ hγ⟩
  · exact ⟨0, fun _ _ _ => by rw [MulChar.map_nonunit _ hd, zero_smul]; rfl⟩

/-- The Hecke operator in the various character subspaces is one and the same
linear operator. -/
theorem commonOp (m N t : ℕ) :
    ∃ L : Module.End ℂ (ℍ → ℂ), ∀ (f : ℍ → ℂ) (ε : DirichletCharacter ℂ N),
      HasCharacter m f ε → L f = op m ε t f := by
  choose L h using fun d : ZMod N => diamondOp m d
  let S (i : Index t) : Module.End ℂ (ℍ → ℂ) :=
    ⟨⟨fun f => f ∣[wt m] i.mat, SlashAction.add_slash _ _⟩,
      fun c f => rat_smul_slash i.det_pos _ f c⟩
  refine ⟨∑ i, (S i).comp (L i.a), fun f ε hf => ?_⟩
  rw [LinearMap.sum_apply, op_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, h _ f ε hf, map_smul]
  rfl

theorem Newform.linearIndependent {ι : Type*} (f : ι → Newform m)
    (hf : Function.Injective f) (hl : ∀ i, (f i).level = N) :
    LinearIndependent ℂ (fun i => (f i : ℍ → ℂ)) := by
  refine linearIndependent_of_scaling _ (fun i => (f i).ne_zero) (fun i => (f i).a)
    (fun i j e => hf (Newform.ext ((hl i).trans (hl j).symm) (fun n _ => congrFun e n))) ?_
  intro s b hb t
  obtain rfl|ht := Nat.eq_zero_or_pos t
  · simp [Newform.a_zero]
  obtain ⟨L, hL⟩ := commonOp m N t
  have he (i) : L (f i) = (f i).a t • (f i : ℍ → ℂ) := by
    rw [← hl i] at hL
    exact (hL _ _ (f i).diamond).trans ((f i).op_eq ht)
  simpa only [map_sum, map_zero, map_smul, he, ← mul_smul] using congrArg L hb

theorem finite_newforms (m N : ℕ) : {f : Newform m | f.level = N}.Finite := by
  obtain rfl|hN := Nat.eq_zero_or_pos N
  · exact Set.finite_empty.subset fun f hf => (f.positive.ne' hf).elim
  have : NeZero N := ⟨hN.ne'⟩
  have : FiniteDimensional ℂ (Forms m N) := Elliptic.finiteDim_CuspForm _ _
  have h : LinearIndependent ℂ (fun f : {f : Newform m // f.level = N} =>
      raise (dvd_of_eq f.property) f.val.form) :=
    LinearIndependent.of_comp (coeLinear _ _)
      (Newform.linearIndependent Subtype.val Subtype.val_injective Subtype.property)
  exact h.finite

end Weight
end OAI.NumberTheory.Transcendence.MixedTate.Modular
