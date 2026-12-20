module

public import OAI.NumberTheory.RankCircuits.W.Adic

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.W

open Filter Topology Real

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
  [NormedAlgebra (Cp p) A]

-- For scalar facts not involving A
local notation "pW" => (p.val : W p A)
local notation "q" => (p.val : ℝ)

/-- Tilt valuation at least h in the first digit. -/
@[expose] def High (h : ℝ) (x : W p A) : Prop := ‖ghost 0 (head x)‖ ≤ exp (-h)

lemma qpow_pos (p : Nat.Primes) (j : ℤ) : 0 < (p.val : ℝ)^j := zpow_pos (q_pos p) _

lemma exists_bound (p : Nat.Primes) (h : ℝ) :
    ∃ j : ℤ, (p.val : ℝ)^j * h ≤ log p.val := by
  have ht := (inv_pow_tendsto p).mul_const h
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (log_pos p))).exists
  use -(n:ℤ)
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hn.le

variable {x y : W p A} {k : ℕ} {h g : ℝ}


private lemma slope_step (p : Nat.Primes) (h : ℝ) (j : ℤ) :
    exp (-((p.val : ℝ)^(j+1)*h)) = exp (-((p.val : ℝ)^j*h)) ^ p.val := by
  rw [← exp_nat_mul, zpow_add_one₀ (q_pos p).ne']
  congr 1
  ring

lemma IsTeich.ghost_norm (hx : IsTeich x)
    (hh : ‖W.ghost 0 x‖ = exp (-h)) (j : ℤ) :
    ‖W.ghost j x‖ = exp (-(q^j*h)) := by
  induction j using Int.induction_on with
  | zero => simpa
  | succ i ih => rw [hx.ghost, WBase.norm_pow _ _ p.prop.ne_zero, ih, slope_step]
  | pred i ih =>
    apply pow_left_inj₀ (norm_nonneg _) (exp_pos _).le p.prop.ne_zero |>.mp
    rw [← slope_step, ← WBase.norm_pow _ _ p.prop.ne_zero, ← hx.ghost, sub_add_cancel]
    exact ih

lemma high_shift (j : ℤ) :
    High h x ↔ ‖ghost j (head x)‖ ≤ exp (-(q^j*h)) := by
  have step (i : ℤ) :
      (‖ghost (i+1) (head x)‖ ≤ exp (-(q^(i+1)*h))) ↔
      ‖ghost i (head x)‖ ≤ exp (-(q^i*h)) := by
    rw [(head_teich x).ghost, WBase.norm_pow _ _ p.prop.ne_zero, slope_step]
    exact pow_le_pow_iff_left₀ (norm_nonneg _) (exp_pos _).le p.prop.ne_zero
  induction j using Int.induction_on with
  | zero => simp [High]
  | succ i ih => rwa [step]
  | pred i ih => rwa [← step, sub_add_cancel]


lemma high_ghost {j : ℤ} (hj : q^j*h ≤ log q) :
    High h x ↔ ‖ghost j x‖ ≤ exp (-(q^j*h)) := by
  rw [high_shift j]
  have h' : q⁻¹ ≤ exp (-(q^j*h)) := by
    simpa [exp_neg, exp_log (q_pos p)] using (exp_le_exp.mpr (neg_le_neg hj))
  have d := (ghost_head_le x j).trans h'
  constructor
  · intro hh
    simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le d hh)
  · intro hh
    rw [norm_sub_rev] at d
    simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le d hh)

lemma High.add (hx : High h x) (hy : High h y) : High h (x+y) := by
  obtain ⟨j,hj⟩ := exists_bound p h
  rw [high_ghost hj] at *
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

lemma High.mul (hx : High h x) (hy : High g y) : High (h+g) (x*y) := by
  rw [High, head_mul, map_mul, neg_add, exp_add]
  exact (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) (exp_pos _).le)

lemma High.mono (hx : High h x) (hle : g ≤ h) : High g x :=
  hx.trans (exp_le_exp.mpr (neg_le_neg hle))

lemma deep_iff :
    Deep k h x ↔ ∀ i < k, High h (D^[i] x) := by
  constructor
  · intro hx i hi
    obtain ⟨j,hj⟩ := exists_bound p h
    exact (high_ghost hj).mpr (hx i hi j hj)
  · exact fun hx i hi _ hj => (high_ghost hj).mp (hx i hi)


lemma deep_succ :
    Deep (k+1) h x ↔ High h x ∧ Deep k h (D x) := by
  simp only [deep_iff]
  constructor
  · exact fun hx => ⟨hx 0 (Nat.zero_lt_succ _), fun i hi => hx (i+1) (by omega)⟩
  · rintro ⟨a,b⟩ (_|i) hi
    · exact a
    · exact b i (by omega)

lemma deep_ghost {j : ℤ} (hj : q^j*h ≤ log q) :
    Deep k h x ↔ ∀ i < k, ‖ghost j (D^[i] x)‖ ≤ exp (-(q^j*h)) := by
  simp only [deep_iff, high_ghost hj]

@[simp] lemma deep_empty : Deep 0 h x := by simp [deep_iff]

lemma Deep.shorten (hx : Deep k h x) {m} (hm : m ≤ k) : Deep m h x :=
  fun i hi => hx i (lt_of_lt_of_le hi hm)

lemma Deep.prev (hx : Deep (k+1) h x) : Deep k h x := hx.shorten k.le_succ

lemma Deep.mono (hx : Deep k h x) (hle : g ≤ h) : Deep k g x :=
  deep_iff.mpr fun i hi => (deep_iff.mp hx i hi).mono hle

lemma deep_nonpos (hle : h ≤ 0) : Deep k h x :=
  deep_iff.mpr fun _ _ => (norm_ghost_le ..).trans
    (one_le_exp_iff.mpr (neg_nonneg.mpr hle))

lemma deep_closed : IsClosed {g | Deep k g x} := by
  simp only [deep_iff, High, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)


lemma deep_of_lt (hx : ∀ g < h, Deep k g x) : Deep k h x :=
  deep_closed.mem_of_tendsto (f := id) (b := 𝓝[<] h) nhdsWithin_le_nhds
    (mem_of_superset self_mem_nhdsWithin fun _ => hx _)

lemma deep_phi (j : ℤ) :
    Deep k (q^j*h) (phi j x) ↔ Deep k h x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [deep_succ, deep_succ, D_phi, ih, High, head_phi, ghost_phi, zero_add,
      ← high_shift]

@[simp] lemma deep_zero : Deep k h (0 : W p A) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [deep_succ, D_zero]
    exact ⟨by simp [High, (exp_pos _).le], ih⟩

/-- Basic closure of a family of tilted-depth predicates. -/
structure Filtered (F : ℝ → W p A → Prop) : Prop where
  zero (h : ℝ) : F h 0
  int (n : ℤ) : F 0 n
  add {h : ℝ} {x y : W p A} : F h x → F h y → F h (x+y)
  mul {h g : ℝ} {x y : W p A} : F h x → F g y → F (h+g) (x*y)
  phi {h : ℝ} {x : W p A} (j : ℤ) : F h x → F (q^j*h) (phi j x)

namespace Filtered
variable {F : ℝ → W p A → Prop} (f : Filtered F)
include f
lemma neg (hx : F h x) : F h (-x) := by simpa using f.mul (f.int (-1)) hx
lemma sub (hx : F h x) (hy : F h y) : F h (x-y) :=
  sub_eq_add_neg x y ▸ f.add hx (f.neg hy)


lemma sum {ι : Type*} {s : Finset ι} {z : ι → W p A} (hz : ∀ i ∈ s, F h (z i)) :
    F h (∑ i ∈ s, z i) :=
  Finset.sum_induction z _ (fun _ _ => f.add) (f.zero _) hz

lemma pow (hx : F h x) (n : ℕ) : F (n*h) (x^n) := by
  induction n with
  | zero => simpa using f.int 1
  | succ n ih => simpa [pow_succ,add_mul] using f.mul ih hx

lemma down {z} (hz : F (q*h) z) : F h (W.phi (-1) z) := by
  simpa [inv_mul_cancel_left₀ (q_pos p).ne'] using f.phi (-1) hz

lemma error_add (hx : F h x) (hy : F h y) :
    F h (D x + D y - D (x+y)) := by
  rw [D_add, sub_sub_cancel]
  apply f.down
  apply f.sum
  intro i hi
  have hz (n : ℕ) : F 0 n := by simpa using f.int n
  have hm := f.mul (f.pow hx i) (f.pow hy (p.val-i))
  rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le (Finset.mem_Ioo.mp hi).2.le] at hm
  exact add_zero (q*h) ▸ f.mul hm (hz _)

end Filtered


lemma deep_filtered (k : ℕ) : Filtered (Deep k (p:=p) (A:=A)) := by
  induction k with
  | zero => constructor <;> intros <;> exact deep_empty
  | succ k f =>
    refine ⟨fun _ => deep_zero, fun _ => deep_nonpos le_rfl, ?_, ?_, fun _ => (deep_phi _).mpr⟩
    · intro h x y hx hy
      obtain ⟨hx₀,hx'⟩ := deep_succ.mp hx
      obtain ⟨hy₀,hy'⟩ := deep_succ.mp hy
      refine deep_succ.mpr ⟨hx₀.add hy₀, ?_⟩
      simpa using f.sub (f.add hx' hy') (f.error_add hx.prev hy.prev)
    · intro h g x y hx hy
      obtain ⟨hx₀,hx'⟩ := deep_succ.mp hx
      obtain ⟨hy₀,hy'⟩ := deep_succ.mp hy
      refine deep_succ.mpr ⟨hx₀.mul hy₀, ?_⟩
      rw [D_mul, ← map_pow]
      exact f.add (f.mul hx' hy.prev) (f.mul (f.down (f.pow hx.prev p.val)) hy')

lemma Deep.add (hx : Deep k h x) (hy : Deep k h y) : Deep k h (x+y) :=
  (deep_filtered k).add hx hy
lemma Deep.neg (hx : Deep k h x) : Deep k h (-x) := (deep_filtered k).neg hx
lemma Deep.sub (hx : Deep k h x) (hy : Deep k h y) : Deep k h (x-y) :=
  (deep_filtered k).sub hx hy
lemma Deep.mul (hx : Deep k h x) (hy : Deep k g y) : Deep k (h+g) (x*y) :=
  (deep_filtered k).mul hx hy


lemma Deep.mul_right (hx : Deep k h x) (y) : Deep k h (x*y) := by
  simpa using hx.mul (deep_nonpos (x:=y) le_rfl)

lemma Deep.mul_left (hx : Deep k h x) (y) : Deep k h (y*x) :=
  mul_comm x y ▸ hx.mul_right y

lemma Deep.of_dvd (hx : Deep k h x) (hxy : x ∣ y) : Deep k h y := by
  obtain ⟨z,rfl⟩ := hxy
  exact hx.mul_right z

lemma deep_p_mul : Deep (k+1) h (pW*x) ↔ Deep k h x := by
  have step {n} (hx : Deep n h x) : Deep n h (phi (-1) x ^ p.val) := by
    rw [← map_pow]
    exact (deep_filtered n).down ((deep_filtered n).pow hx _)
  have aux {x : W p A} {n} (hx : Deep n h x) : Deep (n+1) h (pW*x) := by
    refine deep_succ.mpr ⟨?_, ?_⟩
    · rw [High, head_eq_zero.mpr (dvd_mul_right ..), map_zero, norm_zero]; positivity
    rw [D_p_mul, ← map_pow]
    exact hx.sub (((deep_filtered n).down ((deep_filtered n).pow hx _)).mul_left _)
  refine ⟨?_,aux⟩
  induction k with
  | zero => simp
  | succ k ih =>
    intro hx
    have hy := deep_succ.mp hx |>.2
    rw [D_p_mul] at hy
    obtain ⟨r,hr⟩ : pW ∣ pW ^ (p.val-1) :=
      dvd_pow_self _ (by have := p.prop.two_le; omega)
    rw [hr, mul_assoc] at hy
    simpa using hy.add (aux ((step (ih hx.prev)).mul_left r))


lemma deep_of_p_pow_dvd (hx : pW^k ∣ x) : Deep k h x := by
  refine Deep.of_dvd ?_ hx
  clear hx
  induction k with
  | zero => simp
  | succ k ih => rwa [pow_succ', deep_p_mul]

variable {t : Ainf p}

lemma deep_scalar_mul (ht : IsTeich t) (hh : ‖ghost 0 t‖ = exp (-g)) :
    Deep k h (scalar A t * x) ↔ Deep k (h-g) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [deep_succ, deep_succ, ht.scalar.D_mul, ih]
    apply and_congr _ .rfl
    rw [High, High, head_mul, ht.scalar.head, map_mul, ghost_scalar, ← Algebra.smul_def,
      norm_smul, hh, neg_sub, ← neg_sub_neg h g, exp_sub,
      le_div_iff₀' (exp_pos _)]

lemma deep_teich (ht : IsTeich t) (hh : ‖ghost 0 t‖ = exp (-h)) :
    Deep k h (scalar A t) := by
  rw [← mul_one (scalar A t), deep_scalar_mul ht hh]
  exact deep_nonpos (by simp)

lemma deep_factor (ht : IsTeich t) (hh : ‖ghost 0 t‖ = exp (-h)) (hx : Deep k h x) :
    ∃ z w, x = scalar A t * z + pW ^ k * w := by
  induction k generalizing x with
  | zero => exact ⟨0,x,by simp⟩
  | succ k ih =>
    obtain ⟨u,_,hu⟩ := teich_div ht (head_teich x) (hh.symm ▸ (deep_succ.mp hx).1)
    obtain ⟨y,hy⟩ := head_dvd x
    rw [hu] at hy

    have dy : Deep k h y := by
      rw [← deep_p_mul, ← hy]
      exact hx.sub ((deep_teich ht hh).mul_right u)
    obtain ⟨z,w,e⟩ := ih dy
    refine ⟨u + pW*z, w, ?_⟩
    rw [pow_succ']
    rw [e] at hy
    linear_combination hy

lemma deep_ideal (ht : IsTeich t) (hh : ‖ghost 0 t‖ = exp (-h)) :
    Deep k h x ↔ x ∈ Ideal.span {scalar A t, pW ^ k} := by
  rw [Ideal.mem_span_pair]
  constructor
  · intro h
    obtain ⟨z,w,e⟩ := deep_factor ht hh h
    exact ⟨z,w,by rw [e]; ring⟩
  · rintro ⟨z,w,rfl⟩
    exact ((deep_teich ht hh).mul_left z).add (deep_of_p_pow_dvd (by simp))


lemma exists_teich_between (p : Nat.Primes) {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    ∃ c, a < c ∧ c < b ∧ ∃ t : Ainf p, IsTeich t ∧ ‖ghost 0 t‖ = exp (-c) := by
  let q' := (p.val : ℝ)
  have ht := (inv_pow_tendsto p).mul_const (log q')
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr hb))).exists
  let j := -(n:ℤ)
  let d := q'^j * log q'
  have hd : 0 < d := mul_pos (qpow_pos p j) (log_pos p)
  have hl : d < b - a := by simpa [d, j, q'] using hn
  let m := ⌊a/d⌋₊ + 1
  have h1 : a < m*d := (div_lt_iff₀ hd).mp (by simpa [m] using Nat.lt_floor_add_one (a/d))
  have h2 : (m-1:ℝ)*d ≤ a := (le_div_iff₀ hd).mp (by
    simpa [m] using Nat.floor_le (div_nonneg ha hd.le))
  obtain ⟨ht,h⟩ := pflat_spec p
  refine ⟨m*d,h1,by linarith, phi j (pflat p)^m, (ht.phi j).power _, ?_⟩
  rw [map_pow, ghost_phi, zero_add, norm_pow,
    show -(m*d) = (m:ℝ) * -d by ring, exp_nat_mul]
  exact congrArg (· ^ m) (ht.ghost_norm (h := log q') (by
    rw [h, cp_norm_p, exp_neg, exp_log (q_pos p)]) j)


lemma Deep.apply {B : Type*} [NormedCommRing B] [WBase B] [NormedAlgebra (Cp p) B]
    (hx : Deep k h x) (f : W p A →+ W p B)
    (hf : ∀ t z, f (scalar A t * z) = scalar B t * f z) :
    Deep k h (f x) := by
  apply deep_of_lt
  intro g hg
  rcases le_total g 0 with hg0|hg0
  · exact deep_nonpos hg0
  obtain ⟨c,hc,hc',t,ht,he⟩ := exists_teich_between p hg0 hg
  obtain ⟨z,w,rfl⟩ := deep_factor ht he (hx.mono hc'.le)
  rw [map_add, hf, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul,
    nsmul_eq_mul, Nat.cast_pow]
  exact (((deep_teich ht he).mul_right _).add (deep_of_p_pow_dvd (dvd_mul_right ..))).mono hc.le

end OAI.NumberTheory.RankCircuits.W
