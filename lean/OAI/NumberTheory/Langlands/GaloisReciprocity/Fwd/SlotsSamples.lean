module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Probe.ProbeBasic
public import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Geometry of a positive probe

Sample a given slot at every prime p shifting the reversed probe inside
it. Thus the probe fits inside the slot in specialization; asymptotically,
the total length covering the slot is its full mass.

Density law of the sample and also tests of extra data on the primes.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections

theorem weightP_pos (p : Nat.Primes) : 0 < weightP p :=
  div_pos (logPrime_pos _) (by exact_mod_cast p.2.pos)

theorem exp_logPrime (p : Nat.Primes) : Real.exp (logPrime p) = p.val :=
  Real.exp_log (by exact_mod_cast p.2.pos)

theorem weightP_eq (p : Nat.Primes) : weightP p = Real.exp (-logPrime p) * logPrime p := by
  rw [weightP, Real.exp_neg, exp_logPrime, div_eq_inv_mul]

variable {L : ℝ}

theorem aperture_back (B : Box L) (p : Nat.Primes) (a : ℝ) :
    aperture p (-1) B a = (a - B.age) * B.band.lower * weightP p := by
  have h : B.band.lo + -logPrime p ≤ B.band.lo :=
    add_le_of_nonpos_right (neg_nonpos.mpr (logPrime_pos _).le)
  simp only [aperture, shifted, FBand.lower, FBand.shift_lo, Int.cast_neg, Int.cast_one,
    neg_one_mul, min_eq_right (Real.exp_le_exp.mpr h)]
  rw [Real.exp_add, weightP_eq]
  simp only [mul_assoc]

namespace Probe

variable {U : Set Nat.Primes} {q : Probe L} {B : Box L} {i : Index} {p : Nat.Primes}

theorem sample_mem (h : p ∈ q.samples U B i) : p ∈ U :=
  ((mem_primesIn ..).mp h).1

theorem sample_band (h : p ∈ q.samples U B i) :
    shifted p (-1) (q.high i).band ≤ B.band := by
  obtain ⟨_,h₁,h₂⟩ := (mem_primesIn ..).mp h
  simp only [shifted, high, Box.shift_band, FBand.le_iff, FBand.shift_lo, FBand.shift_hi,
    Int.cast_neg, Int.cast_one, neg_one_mul]
  constructor <;> linarith only [h₁,h₂]

theorem depth_pos (hp : (q.high i).age < B.age) (p : Nat.Primes) :
    0 < q.depth B i p :=
  mul_pos (mul_pos (sub_pos.mpr hp) (scale_pos i)) (weightP_pos p)

theorem Valid.lens_of_sample (v : q.Valid) (hp : (q.high i).age < B.age)
    (h : p ∈ q.samples U B i) :
    Lens p (-1) (q.high i) B (q.depth B i p) :=
  ⟨sample_band h, hp, depth_pos hp p, Eq.le (by rw [aperture_back, v.lower_high, depth])⟩

theorem Valid.lens (v : q.Valid) (U : Set Nat.Primes) (B : Box L) :
    ∀ᶠ i in q.flt, ∀ p ∈ q.samples U B i, Lens p (-1) (q.high i) B (q.depth B i p) :=
  (v.age.eventually (gt_mem_nhds B.pos)).mono fun _ hp _ h => v.lens_of_sample hp h

/-- Giving each prime weight depth divided by the probe scale. -/
def sampleWeight (q : Probe L) (B : Box L) (i : Index) (p : Nat.Primes) : ℝ :=
  q.depth B i p / scale i

theorem sampleWeight_eq (q : Probe L) (B) (i) (p) :
    q.sampleWeight B i p = (B.age - (q.high i).age) * weightP p := by
  rw [sampleWeight, depth, mul_right_comm, mul_div_cancel_right₀ _ (scale_pos i).ne']

/-- Useful in the inner limit (also when V is held irrational). -/
theorem sample_limit_inner' {filt : Filter ℤ} (B : Box L) {k : ℕ} (h : (q.ref k).band.len < B.band.len)
    {f : Nat.Primes → ℝ} {z : ℝ}
    (hf : ∀ a b : ℝ, a < b → Tendsto (fun n => ∑ p ∈ primesIn U a b n, weightP p * f p)
      filt (𝓝 ((b - a) * z))) :
    Tendsto (fun n => ∑ p ∈ q.samples U B (k, n), q.sampleWeight B (k, n) p * f p)
      filt (𝓝 ((B.age - (q.ref k).age) * ((B.band.len - (q.ref k).band.len) * z))) := by
  let a := (q.ref k).band.hi - B.band.hi
  let b := (q.ref k).band.lo - B.band.lo
  have hl : B.band.len - (q.ref k).band.len = b - a := by
    unfold FBand.len b a; ring
  have hab : a < b := sub_pos.mp (hl ▸ sub_pos.mpr h)
  rw [hl]
  simp only [sampleWeight_eq, mul_assoc, ← Finset.mul_sum]
  exact (hf a b hab).const_mul _

theorem sample_limit_inner (B : Box L) {k : ℕ} (h : (q.ref k).band.len < B.band.len)
    {f : Nat.Primes → ℝ} {z : ℝ}
    (hf : ∀ a b : ℝ, a < b → Tendsto (fun n => ∑ p ∈ primesIn U a b n, weightP p * f p)
      atTop (𝓝 ((b - a) * z))) :
    Tendsto (fun n => ∑ p ∈ q.samples U B (k, n), q.sampleWeight B (k, n) p * f p)
      atTop (𝓝 ((B.age - (q.ref k).age) * ((B.band.len - (q.ref k).band.len) * z))) :=
  sample_limit_inner' B h hf

theorem tendsto_inner {X} [TopologicalSpace X] {f : Index → X} {g : ℕ → X} {l : X}
    (g_lim : Tendsto g q.outer (𝓝 l))
    (h : ∀ᶠ k in q.outer, Tendsto (fun n => f (k,n)) q.innerU (𝓝 (g k))) :
    Tendsto f q.flt (𝓝 l) :=
  tendsto_iff_forall_eventually_mem.mpr fun _ hs =>
    Probe.eventually <| (h.and (g_lim.eventually (eventually_mem_nhds_iff.mpr hs))).mono
      (fun _ hk => hk.1.eventually hk.2)

theorem Valid.sample_limit' (v : q.Valid) (B : Box L)
    {f : Nat.Primes → ℝ} {z : ℝ}
    (hf : ∀ a b : ℝ, a < b → Tendsto (fun n => ∑ p ∈ primesIn U a b n, weightP p * f p)
      q.innerU (𝓝 ((b - a) * z))) :
    Tendsto (fun i => ∑ p ∈ q.samples U B i, q.sampleWeight B i p * f p)
      q.flt (𝓝 (B.mass * z)) := by
  rw [Box.mass, mul_assoc]
  refine tendsto_inner ?_ ((v.narrow.eventually (gt_mem_nhds B.band.len_pos)).mono fun k hk =>
    sample_limit_inner' B hk hf)
  simpa only [sub_zero] using ((tendsto_const_nhds (x := B.age)).sub v.thin).mul
    (((tendsto_const_nhds (x := B.band.len)).sub v.narrow).mul
      (tendsto_const_nhds (x := z)))

theorem Valid.sample_limit (v : q.Valid) (B : Box L)
    {f : Nat.Primes → ℝ} {z : ℝ}
    (hf : ∀ a b : ℝ, a < b → Tendsto (fun n => ∑ p ∈ primesIn U a b n, weightP p * f p)
      atTop (𝓝 ((b - a) * z))) :
    Tendsto (fun i => ∑ p ∈ q.samples U B i, q.sampleWeight B i p * f p)
      q.flt (𝓝 (B.mass * z)) :=
  v.sample_limit' B fun _ _ h => (hf _ _ h).mono_left v.large

theorem sample_mass_inner (hU : Horizon U) (B : Box L) {k : ℕ}
    (h : (q.ref k).band.len < B.band.len) :
    Tendsto (fun n => ∑ p ∈ q.samples U B (k, n), q.sampleWeight B (k, n) p)
      atTop (𝓝 ((B.age - (q.ref k).age) * (B.band.len - (q.ref k).band.len))) := by
  simpa only [mul_one] using
    sample_limit_inner (U := U) (f := fun _ => 1) (z := 1) B h (by simp only [mul_one]; exact hU)

theorem Valid.sample_mass (v : q.Valid) (hU : Horizon U) (B : Box L) :
    Tendsto (fun i => ∑ p ∈ q.samples U B i, q.sampleWeight B i p)
      q.flt (𝓝 B.mass) := by
  simpa only [mul_one] using
    v.sample_limit (U := U) (f := fun _ => 1) (z := 1) B (by simp only [mul_one]; exact hU)

theorem Valid.depth_mass (v : q.Valid) (hU : Horizon U) (B : Box L) :
    Tendsto (fun i => (∑ p ∈ q.samples U B i, q.depth B i p) / scale i)
      q.flt (𝓝 B.mass) := by
  simpa only [sampleWeight, ← Finset.sum_div] using v.sample_mass hU B

end Probe
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
