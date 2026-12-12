module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Center
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.PairIsometry
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Particle calculus

A particle is like an approximate state
except that it's defined only after tensoring with a background.
Discrepancy of particles is measured by a *fresh* test, their
background registers always separate. The test gives a triangle
inequality and also measures impurity (testing against oneself).
CAT geometry lets us purify particles iteratively.

This file proves:
* saturation for core states (given saturation on ambient),
* exact splitting from a two-copy test in a nice saturated rig.

Particles are also for our stabilization construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

open CAT Filter
open scoped Topology

variable {R : Type*} [GateSystem R]
variable {A B C D : R}

/-- Swap last two wires of three. -/
abbrev wakeG : (A ◇ B) ◇ C ⇝ (A ◇ C) ◇ B :=
  assocG ⨟ idG ⨷ swapG ⨟ invG assocG

/-- Swap wires 2 and 3 of four. -/
abbrev weaveG : (A ◇ B) ◇ C ◇ D ⇝ (A ◇ C) ◇ B ◇ D :=
  invG assocG ⨟ wakeG ⨷ idG ⨟ assocG

/-- Swap wires 2 and 4 of four. -/
abbrev crossG : (A ◇ B) ◇ C ◇ D ⇝ (A ◇ D) ◇ C ◇ B :=
  idG ⨷ swapG ⨟ weaveG ⨟ idG ⨷ swapG

variable (X : R → Type*)

structure Particle (A : R) where
  bath : R
  bg : X bath
  body : X (A ◇ bath)

namespace Particle

variable {X} [Wires X]

@[implicit_reducible] def atom (x : X A) : Particle X A :=
  ⟨unitR, vac, x ⊠ vac⟩

@[implicit_reducible] def act (g : A ⇝ B) (p : Particle X A) : Particle X B :=
  ⟨p.bath, p.bg, run (g ⨷ idG) p.body⟩

@[implicit_reducible] def tens (p : Particle X A) (q : Particle X B) : Particle X (A ◇ B) :=
  ⟨p.bath ◇ q.bath, p.bg ⊠ q.bg, run weaveG (p.body ⊠ q.body)⟩

@[implicit_reducible] def pad (p : Particle X A) (x : X B) : Particle X A :=
  ⟨p.bath ◇ B, p.bg ⊠ x, run assocG (p.body ⊠ x)⟩

variable [∀ A, MetricSpace (X A)]

/-- Discrepancy, fresh test. -/
def delta (p q : Particle X A) : ℝ :=
  dist (p.body ⊠ q.bg) (run wakeG (q.body ⊠ p.bg))

theorem delta_nonneg (p q : Particle X A) : 0 ≤ delta p q := dist_nonneg

variable [Coherent R] [IsometricGates X]

theorem delta_comm (p q : Particle X A) : delta p q = delta q p := by
  unfold delta wakeG; dist_circuit

theorem delta_triangle (p q r : Particle X A) :
    delta p r ≤ delta p q + delta q r := by
  rw [delta, ← dist_pack_right _ _ q.bg]
  let middle := run (wakeG ⨷ idG ⨟ wakeG) ((q.body ⊠ p.bg) ⊠ r.bg)
  refine (dist_triangle _ middle _).trans_eq ?_
  unfold middle delta wakeG
  exact congrArg₂ _ (by dist_circuit) (by dist_circuit)

theorem delta_atom (x : X A) (p : Particle X A) :
    delta (atom x) p = dist (x ⊠ p.bg) p.body := by
  dsimp +instances only [delta, atom, wakeG]
  dist_circuit

@[simp] theorem delta_atom_atom (x y : X A) :
    delta (atom x) (atom y) = dist x y := by
  rw [delta_atom]
  exact dist_pack_right ..

theorem delta_act (g : A ⇝ B) (p q : Particle X A) :
    delta (p.act g) (q.act g) = delta p q := by
  dsimp +instances only [delta, act, wakeG]
  dist_circuit

theorem delta_pad (p q : Particle X A) (x : X B) :
    delta (p.pad x) q = delta p q := by
  dsimp +instances only [delta, pad, wakeG]
  dist_circuit

theorem delta_pad_right (p q : Particle X A) (x : X B) :
    delta p (q.pad x) = delta p q := by rw [delta_comm, delta_pad, delta_comm]

theorem delta_tens_atom (p q : Particle X A) :
    delta (p.tens (atom q.bg)) (atom q.body) = delta p q := by
  dsimp +instances only [delta, tens, atom, weaveG, wakeG]
  dist_circuit

private theorem delta_tens_eq (p p' : Particle X A) (q q' : Particle X B) :
    delta (p.tens q) (p'.tens q') =
      dist ((p.body ⊠ p'.bg) ⊠ q.body ⊠ q'.bg)
        (run wakeG (p'.body ⊠ p.bg) ⊠ run wakeG (q'.body ⊠ q.bg)) := by
  dsimp +instances only [delta, tens, weaveG, wakeG]
  dist_circuit

theorem delta_tens_le (p p' : Particle X A) (q q' : Particle X B) :
    delta (p.tens q) (p'.tens q') ≤ delta p p' + delta q q' := by
  rw [delta_tens_eq]
  exact dist_pack_le ..

theorem le_delta_tens (p p' : Particle X A) (q q' : Particle X B) :
    delta p p' ≤ delta (p.tens q) (p'.tens q') + delta q q' := by
  rw [delta_tens_eq, delta, ← dist_pack_right _ _ (q.body ⊠ q'.bg)]
  exact (dist_triangle_right ..).trans_eq (congrArg (_ + ·) (dist_pack_left ..))

omit [Coherent R] in
/-- The test varies continuously under errors in the reference and body. -/
theorem delta_error (b b' : X B) (x x' : X (A ◇ B)) (p : Particle X A) :
    delta ⟨B,b,x⟩ p ≤ delta ⟨B,b',x'⟩ p + dist b b' + dist x x' := by
  dsimp +instances only [delta]
  rw [add_comm _ (dist x x'), ← add_assoc]
  refine (dist_triangle4 _ (x' ⊠ p.bg) (run wakeG (p.body ⊠ b')) _).trans_eq ?_
  rw [dist_pack_right, dist_run, dist_pack_left, dist_comm b' b]

theorem saturated_iff :
    Saturated X ↔ ∀ {A} (p : Particle X A), ∃ x, delta (atom x) p ≤ delta p p := by
  simp_rw [delta_atom, dist_comm (_ ⊠ _) (body _)]
  constructor
  · exact fun _ _ _ => Saturated.split ..
  · exact fun h => ⟨fun x y => h ⟨_, y, x⟩⟩

/-! ## Purification -/

variable [∀ A, Space (X A)]

@[implicit_reducible] def step (p : Particle X A) : Particle X A :=
  ⟨p.bath ◇ p.bath, p.bg ⊠ p.bg,
    run assocG (chord (p.body ⊠ p.bg) (run wakeG (p.body ⊠ p.bg)) halfTime)⟩

theorem delta_step_sq (p q : Particle X A) :
    delta p.step q ^ 2 ≤ delta p q ^ 2 - delta p p ^ 2 / 4 := by
  rw [delta]
  dsimp +instances only [step]
  rw [(isometry_run _).map_chord, pack_chord_right, dist_comm]
  refine (cn ..).trans_eq ?_
  rw [dist_pack_right, dist_run]
  let z := run wakeG (q.body ⊠ p.bg ⊠ p.bg)
  have e₁ : dist z (run assocG (p.body ⊠ p.bg) ⊠ q.bg) = delta p q := by
    unfold z delta wakeG; dist_circuit
  have e₂ : dist z (run assocG (run wakeG (p.body ⊠ p.bg)) ⊠ q.bg) = delta p q := by
    unfold z delta wakeG; dist_circuit
  rw [e₁, e₂, coe_halfTime]
  unfold delta
  ring

theorem delta_step_le (p q : Particle X A) :
    delta p.step q ≤ delta p q := by
  refine le_of_sq_le_sq ((delta_step_sq ..).trans (sub_le_self _ ?_)) (delta_nonneg ..)
  positivity

theorem imp_step (p : Particle X A) :
    delta p.step p.step ^ 2 ≤ (1 / 2) * delta p p ^ 2 := by
  refine (delta_step_sq ..).trans ?_
  rw [delta_comm p p.step]
  linear_combination delta_step_sq p p

def series (p : Particle X A) : ℕ → Particle X A
  | 0 => p
  | n+1 => (series p n).step

theorem delta_series_anti (p q : Particle X A) :
    Antitone (fun n => delta (p.series n) q) :=
  antitone_nat_of_succ_le (fun _ => delta_step_le ..)

theorem delta_series_le (p q : Particle X A) (n : ℕ) :
    delta (p.series n) q ≤ delta p q :=
  delta_series_anti p q (Nat.zero_le n)

/-- Mutual discrepancies controlled by the sum of impurities. -/
theorem delta_series (p : Particle X A) (m n : ℕ) :
    delta (p.series m) (p.series n) ≤
      delta (p.series m) (p.series m) + delta (p.series n) (p.series n) := by
  rcases le_total m n with h | h
  · rw [delta_comm]
    exact le_add_of_le_of_nonneg (delta_series_anti _ _ h) (delta_nonneg ..)
  · exact le_add_of_nonneg_of_le (delta_nonneg ..) (delta_series_anti _ _ h)

theorem tendsto_imp (p : Particle X A) :
    Tendsto (fun n => delta (p.series n) (p.series n)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const (delta p p ^ 2) |>.sqrt
  rw [zero_mul, Real.sqrt_zero] at h
  refine squeeze_zero (fun _ => delta_nonneg ..) ?_ h
  intro n
  apply Real.le_sqrt_of_sq_le
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [series, pow_succ' _ n, mul_assoc]
    exact (imp_step ..).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- A state locally shadowing all the purification steps. -/
def Resolves (p : Particle X A) (x : X A) : Prop :=
  ∀ n, delta (atom x) (p.series n) ≤ delta (p.series n) (p.series n)

theorem Resolves.tendsto {p : Particle X A} {x : X A} (h : Resolves p x) :
    Tendsto (fun n => delta (atom x) (p.series n)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => delta_nonneg ..) h p.tendsto_imp

variable [CompleteSpace (X A)]

theorem resolves_of_approx
    (hs : ∀ (p : Particle X A), ∀ {ε : ℝ}, 0 < ε → ∃ x, delta (atom x) p ≤ delta p p + ε)
    (p : Particle X A) : ∃ x, Resolves p x := by
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose y hy using fun n => hs (p.series n) (hr n)
  have hi := p.tendsto_imp
  have ht : Tendsto (fun n => delta (atom (y n)) (p.series n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => delta_nonneg ..) hy (by simpa only [add_zero] using hi.add hr')
  have hc : CauchySeq y := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hlim := ht.add hi
    rw [add_zero] at hlim
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [← delta_atom_atom]
    refine (delta_triangle _ (p.series m) _).trans_lt ?_
    rw [delta_comm (p.series m)]
    have h₁ : _ < ε / 2 := hN m hm
    have h₂ : _ < ε / 2 := hN n hn
    linear_combination h₁ + h₂ + delta_triangle (atom (y n)) (p.series n) (p.series m) +
      delta_series p n m
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  have hz : Tendsto (fun n => delta (atom x) (p.series n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => delta_nonneg ..) (fun n => delta_triangle _ (atom (y n)) _) ?_
    simp_rw [delta_atom_atom, dist_comm x]
    simpa only [add_zero] using (tendsto_iff_dist_tendsto_zero.mp hx).add ht
  refine ⟨x, fun n => ?_⟩
  rw [← zero_add (delta (p.series n) (p.series n))]
  refine ge_of_tendsto (hz.add_const _) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (delta_triangle ..).trans (add_le_add le_rfl (delta_series_anti _ _ hm))

theorem exists_resolves [Saturated X] (p : Particle X A) : ∃ x, Resolves p x := by
  apply resolves_of_approx _ p
  intro q ε hε
  obtain ⟨x,hx⟩ := saturated_iff.mp (inferInstance : Saturated X) q
  exact ⟨x, le_add_of_le_of_nonneg hx hε.le⟩

end Particle

/-! ## Saturation is inherited by the core -/

variable {X} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [∀ A, Space (X A)]

theorem tendsto_amp_pairing (x y : X A) :
    Tendsto (fun n => dist (amp x n) (amp y n) / 2 ^ n) atTop (𝓝 √(pairing x y x y)) :=
  (tendsto_sq_amp x y).sqrt.congr (fun _ => Real.sqrt_sq (by positivity))

theorem pairing_triangle (x y z : X A) :
    √(pairing x z x z) ≤ √(pairing x y x y) + √(pairing y z y z) := by
  refine le_of_tendsto_of_tendsto' (tendsto_amp_pairing ..)
    ((tendsto_amp_pairing ..).add (tendsto_amp_pairing ..)) ?_
  intro n
  rw [← add_div]
  gcongr
  exact dist_triangle ..

theorem pairing_spectator (x y : X A) (b : X B) :
    pairing (x ⊠ b) (y ⊠ b) (x ⊠ b) (y ⊠ b) = pairing x y x y := by
  rw [pairing_pack, (Balanced.refl b).pairing_zero, pairing_pack', pairing_symm _ _ b,
    (Balanced.refl b).pairing_zero, add_zero, add_zero]

namespace Particle

variable [Anchor X]

def Centered (p : Particle X A) : Prop :=
  Balanced (basePt p.bath) p.bg ∧ Balanced (basePt _) p.body

private theorem via_gate {y : X A} (h : Balanced (basePt _) y) (g : A ⇝ B) :
    Balanced (basePt _) (run g y) :=
  (Anchor.run_balanced g).trans (h.run g)

theorem Centered.step {p : Particle X A} (h : p.Centered) : p.step.Centered := by
  have hp : Balanced (basePt _) (p.body ⊠ p.bg) := by
    rw [Anchor.base_pair]; exact h.2.pack h.1
  dsimp +instances only [Centered, Particle.step]
  constructor
  · rw [Anchor.base_pair]; exact h.1.pack h.1
  · apply via_gate
    simpa only [chord_same] using hp.chord (via_gate hp wakeG) halfTime

theorem Centered.series {p : Particle X A} (h : p.Centered) (n : ℕ) : (p.series n).Centered := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.step

variable [Coherent R]

theorem Centered.pairing {p : Particle X A} (h : p.Centered) (x : X A) :
    √(pairing (basePt A) x (basePt A) x) ≤ delta (atom x) p := by
  have hb : Balanced (basePt A ⊠ p.bg) p.body := by
    refine Balanced.trans ?_ h.2
    rw [Anchor.base_pair]
    exact (Balanced.refl _).pack h.1.symm
  rw [← pairing_spectator _ _ p.bg, delta_atom]
  refine (pairing_triangle _ p.body _).trans ?_
  rw [(balanced_iff ..).mp hb, Real.sqrt_zero, zero_add, dist_comm]
  apply Real.sqrt_le_iff.mpr
  rw [sq]
  exact ⟨dist_nonneg, pairing_le ..⟩

theorem Centered.balanced {p : Particle X A} (h : p.Centered) {x : X A} (hx : Resolves p x) :
    Balanced (basePt _) x := by
  rw [balanced_iff]
  have hz := ge_of_tendsto' hx.tendsto (fun n => (h.series n).pairing x)
  exact le_antisymm (by simpa using (Real.sqrt_le_iff.mp hz).2) (pairing_nonneg ..)

end Particle

variable [Coherent R]

instance [Anchor X] [∀ A, CompleteSpace (X A)] [Saturated X] :
    Saturated (CoreState X) where
  split {A B} y b := by
    let p : Particle X A := ⟨B,b.val,y.val⟩
    have hp : p.Centered := ⟨b.balanced,y.balanced⟩
    obtain ⟨x,hx⟩ := p.exists_resolves
    refine ⟨⟨x, hp.balanced hx⟩, ?_⟩
    have hi : Particle.delta (Particle.atom x) p ≤ p.delta p := hx 0
    rw [Particle.delta_atom, dist_comm] at hi
    exact hi

/-! ## Splitting -/

namespace Particle

def Extracts (p : Particle X A) (x : X A) : Prop :=
  ∃ b, p.body = x ⊠ b

omit [Coherent R] in
theorem Extracts.step {p : Particle X A} {x : X A}
    (h : p.Extracts x) : p.step.Extracts x := by
  obtain ⟨b,hb⟩ := h
  dsimp +instances only [Extracts, Particle.step]
  rw [hb, (isometry_run _).map_chord]
  refine ⟨chord (b ⊠ p.bg) (p.bg ⊠ b) halfTime, ?_⟩
  rw [pack_chord_left]
  simp [wakeG, run_seq]

theorem step_tens (p : Particle X A) (q : Particle X B) :
    (p.step.tens q.step).body = run (idG ⨷ weaveG) (p.tens q).step.body := by
  dsimp +instances only [step, tens, weaveG, wakeG]
  simp only [(isometry_run _).map_chord, ← chord_pack']
  exact congrArg₂ (fun x y => chord x y halfTime) (by circuit) (by circuit)

theorem Extracts.series_tens {p : Particle X A} {q : Particle X B} {x : X (A ◇ B)}
    (h : (p.tens q).Extracts x) (n : ℕ) : ((p.series n).tens (q.series n)).Extracts x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih.step
    rw [series, series, Extracts, step_tens, hb, run_par, run_id]
    exact ⟨_,rfl⟩

omit [∀ A, Space (X A)] in
theorem Extracts.bound [Nice X] {p : Particle X A} {q : Particle X B}
    {x : X (A ◇ B)} (h : (p.tens q).Extracts x) (a : X A) (b : X B) :
    dist (a ⊠ b) x ≤ delta (atom a) p + delta (atom b) q := by
  obtain ⟨c,hc⟩ := h
  calc
    _ ≤ dist ((a ⊠ b) ⊠ p.bg ⊠ q.bg) (x ⊠ c) := by
      refine le_of_sq_le_sq ?_ dist_nonneg
      rw [sq_pack]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ = dist ((a ⊠ p.bg) ⊠ b ⊠ q.bg) (p.body ⊠ q.body) := by
      rw [← hc]
      dsimp +instances only [tens, weaveG, wakeG]
      dist_circuit
    _ ≤ _ := by rw [delta_atom, delta_atom]; exact dist_pack_le ..

end Particle

variable [Nice X] [Saturated X] [CompleteSpace (X A)] [CompleteSpace (X B)]

theorem Saturated.split_of_extracts (p : Particle X A) (q : Particle X B)
    (x : X (A ◇ B)) (h : (p.tens q).Extracts x) :
    ∃ a b, x = a ⊠ b := by
  obtain ⟨a,ha⟩ := p.exists_resolves
  obtain ⟨b,hb⟩ := q.exists_resolves
  have hm := ge_of_tendsto' (ha.tendsto.add hb.tendsto)
    (fun n => (h.series_tens n).bound a b)
  rw [add_zero, dist_le_zero] at hm
  exact ⟨a,b,hm.symm⟩

/-- Two-copy criterion for exact splitting. -/
theorem Saturated.split_of_cross (x : X (A ◇ B)) [Nonempty (X A)] [Nonempty (X B)]
    (h : run crossG (x ⊠ x) = x ⊠ x) :
    ∃ a b, x = a ⊠ b := by
  refine split_of_extracts ⟨B, Classical.ofNonempty, x⟩
    ⟨A, Classical.ofNonempty, run swapG x⟩ x ⟨run swapG x, ?_⟩
  change run weaveG (x ⊠ run swapG x) = x ⊠ run swapG x
  calc
    _ = run (idG ⨷ swapG) (run crossG (x ⊠ x)) := by unfold crossG weaveG wakeG; circuit
    _ = _ := by rw [h, run_par, run_id]

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
