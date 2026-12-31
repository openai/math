module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.RateAPI
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates.Thin
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler
import OAI.NumberTheory.Langlands.Euler.Taylor
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# Dyadic splitting and triviality on support
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates
open Lab Euler _root_.Filter Topology
open scoped NNRat
variable {C : TriCat} {ι : Type} {L : Lab ι} {P : L.Chart C}
  {z : ι → ℂ} {D : ℕ}
variable {E : Type} [AddCommMonoid E] [Module ℚ≥0 E]
  {A : Action C E} {v : E → ι → ℝ}
variable {d : E} {M : C → ℂ}

private noncomputable def toll (n : ℕ) : ℝ := (1/16) / 2^n
private def step (N : ℚ≥0) (n : ℕ) : ℚ≥0 := N / 2^n

private lemma toll_pos (n : ℕ) : 0 < toll n := by unfold toll; positivity

private lemma toll_small (n : ℕ) : toll n ≤ 1/16 :=
  div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

section

variable {N : ℚ≥0} (s : A.liftId.Lens)
  (cheap : ∀ n, s.Toll (step N n • d) (toll n))
  (add : C.AddOn (A.liftId.Supported d) M)
  (h : A.liftId.Tiny s.P [d] M 0)
include cheap add h

open Real in
private lemma zero_fee {ε : ℝ} (ep : 0 < ε) (a : ℝ) :
    ∀ X, A.liftId.Kill (N • d) X → s.P.Ioc a (a+1/16) X →
      ‖M X‖ ≤ ε * turnRe a (s.P.Z X) := by
  have cp : 0 < cos (π*(1/8)) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  obtain ⟨e, pe, fee⟩ := (eventually_mem_nhdsWithin.and (h _ (mul_pos ep cp))).exists
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (N/e) (by norm_num : (1:ℚ≥0) < 2)
  have le : step N n ≤ e := by
    rw [step, div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ pe]
    exact hn.le
  suffices w : ∀ k ≤ n, ∀ X, A.liftId.Kill (step N k • d) X →
      s.P.Ioc (a-1/8+toll k) (a+1/8-toll k) X →
      ‖M X‖ ≤ ε * turnRe a (s.P.Z X) by
    intro X kill x
    exact w 0 (Nat.zero_le n) X (by simpa [step]) ⟨
      s.P.high_mono x.1 (by linarith [toll_small 0]),
      s.P.low_mono x.2 (by linarith [toll_small 0])⟩
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self =>
    intro X kill x
    refine (fee X ⟨kill.grow le, trivial⟩).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (s.P.cos_mul_mass_le_narrow (by norm_num) (by norm_num)
      ⟨s.P.high_mono x.1 (by linarith [toll_pos n]), s.P.low_mono x.2 (by linarith [toll_pos n])⟩)
      ep.le
  | of_succ k _ ih =>
    intro X kill x
    have eq : step N (k+1) + step N (k+1) = step N k := by
      unfold step; rw [pow_succ]; field_simp; ring
    have tp := toll_pos (k+1)
    have ts := toll_small k
    have t : toll (k+1) = toll k / 2 := by unfold toll; rw [pow_succ, ← div_div]
    obtain ⟨Y, Z, tri, y, z, ky, kz⟩ := s.split x (by linarith) tp.le (by linarith)
      (cheap _) (cheap _) (by rw [← add_smul, eq]; exact kill)
    rw [add ky.supported_base kill.supported_base kz.supported_base tri, s.P.add tri,
      turnRe_add, mul_add]
    exact (norm_add_le ..).trans (add_le_add
      (ih Y ky ⟨s.P.high_mono y.1 (by linarith), s.P.low_mono y.2 (by linarith)⟩)
      (ih Z kz ⟨s.P.high_mono z.1 (by linarith), s.P.low_mono z.2 (by linarith)⟩))

private lemma zero_short (X : C) (kill : A.liftId.Kill (N • d) X) : M X = 0 := by
  refine s.induction (r := [N • d]) ?_ (fun Y => M Y = 0)
    (δ := 1/16) (by norm_num) ?_ ?_ X ⟨kill, trivial⟩
  · simpa [step] using (cheap 0).mono ((toll_small _).trans (by norm_num : (1:ℝ)/16 ≤ 1))
  · intro a b Y _ bw y ky
    have t : Tendsto (fun ε => ε * turnRe a (s.P.Z Y)) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (continuous_id.tendsto 0).mul_const (turnRe a (s.P.Z Y))
    exact norm_le_zero_iff.mp (ge_of_tendsto t
      (eventually_mem_nhdsWithin.mono fun _ hp => zero_fee s cheap add h hp a Y ky.1
        ⟨y.1, s.P.low_mono y.2 bw⟩))
  · intro _ X Y Z cut x y z hx hz
    rw [add x.1.supported_base y.1.supported_base z.1.supported_base cut.ext, hx, hz, add_zero]

end

variable [Price.InitialAPI]

/-- Price high enough that even the initial step has low toll. -/
private lemma high (b : P.Bench D) (slide : Slide A P v) (N : ℚ≥0) (d : E) :
    ∃ w ∈ L.tube, ∀ n, (lens A (P.price w)).Toll (step N n • d) (toll n) := by
  let r : ℝ := (1/16) / (4*D+1)
  have rp : 0 < r := by unfold r; positivity
  have bd : 4*D*r ≤ 1/16 := by
    unfold r
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have hp := mem_tube.mp L.base_mem
  obtain ⟨m, mp, fits⟩ := hp.exists_fits ((N:ℝ) • v d)
  let w := (r⁻¹*m) • L.base
  have wp : w ∈ L.tube := by
    unfold w
    rw [mem_tube, map_smul]
    exact hp.smul (by positivity)
  have wf : L.Fits ((N:ℝ) • v d) (r • im w) := by
    unfold w
    rwa [map_smul, smul_smul, mul_inv_cancel_left₀ rp.ne']
  refine ⟨w, wp, ?_⟩
  intro n
  have wn : L.Fits (v (step N n • d)) ((r / 2^n) • im w) := by
    rw [slide.smul, step]
    push_cast
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul]
    exact wf.smul (by positivity)
  have disp := (b.ride_real wp (by positivity) wn.neg).2.disp
  rw [map_neg, ← sub_eq_add_neg, ← mul_div_assoc] at disp
  have cheap := disp.mono (div_le_div_of_nonneg_right bd (by positivity))
  exact fun _ _ low => (slide.display wp _).low (cheap.low low)

private lemma zero_supported (b : P.Bench D) (slide : Slide A P v)
    (add : C.AddOn (A.liftId.Supported d) M) (hz : z ∈ L.tube)
    (h : A.liftId.Tiny (P.price z) [d] M 0)
    {X} (hx : A.liftId.Supported d X) :
    M X = 0 := by
  obtain ⟨n, -, kill⟩ := hx
  obtain ⟨w, hw, cheap⟩ := high b slide n d
  apply zero_short (lens A (P.price w)) cheap add _ X (by rwa [Nat.cast_smul_eq_nsmul])
  obtain ⟨s, sp, fits⟩ := (mem_tube.mp hw).exists_fitsC (z-w)
  intro ε ep
  have k := h _ (div_pos ep (Real.exp_pos (6*D*(1+s))))
  exact (change_controls k (by positivity) (b.mass_cost hw hz sp.le fits)).mono
    (div_mul_cancel₀ _ (Real.exp_pos _).ne').le

public theorem trivial_proof : TrivialTheorem := by
  constructor
  intro C ι E _ _ _ L P A v D d q b slide thin X hx
  apply L.ext_on_tube
  intro z hz
  have add : C.AddOn (A.liftId.Supported d) (fun X => (P.line z (rc q) X).coeff 1) := by
    intro _ _ _ _ _ _ t
    simp only [Chart.line, b.add t, map_add, Polynomial.coeff_add]
  simpa [Chart.line, coeff_line] using
    zero_supported b slide add hz (tiny_zero b slide thin hz add) hx

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates
