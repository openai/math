module

public import OAI.NumberTheory.Transcendence.Tensor.Sensor.GateAPI
import OAI.NumberTheory.Transcendence.Tensor.Price.Width
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# Sensor gate price bounds

This file gives upper bounds at the raw gate layout. The layout has an
isosceles triangle of sites A (state input), B (memory output) and C
(state output), together with a site W (memory input) collinear with
B,C. These choices serve the lift calculation in the next file.

* Compare to a baseline price for sending state A → C and memory W → B.
* Arbitrary gates: gather the indices. Overhead O(R) despite possibly
  enormous state size.
* Low-rank corrections: factor between two nodes, using the logarithmic
  rank savings.
* Seam gates: place a node at each of A,B,C and one at the AC-midpoint.
  Vertical-tag cost is cheap. For aggregation, pay to move memory from W
  to B; the sum is priced at the sharp triangle width.

This gives a strict gap relative to the raw price benchmark.
Compare paper 1 §S, adapted here to the single-gate sensor formulation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor.Target

open MatrixApprox

variable (t : Target)

/-- Baseline price: two wires. -/
def baseline : ℝ := 2 * t.N + 2 * (1 + t.γ) * t.M

/-- A conservative raw price benchmark. -/
def benchmark : ℝ :=
  t.baseline + t.γ * (t.bitX + 2 * t.bitY) - 4 * t.C

/-! ## Plane geometry -/

def ht : ℝ := √(2 * t.γ + t.γ^2)
def siteA : Plane := !₂[-1, 0]
def siteC : Plane := !₂[1, 0]
def siteB : Plane := !₂[0, t.ht]
def siteW : Plane := !₂[-2, 3 * t.ht]
def mid : Plane := !₂[0, 0]
def quarter : Plane := !₂[-1/2, 0]

private theorem coords (x y z w : ℝ) :
    dist (!₂[x, y] : Plane) !₂[z, w] ^ 2 = (x-z)^2 + (y-w)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

theorem distAC : dist siteA siteC = 2 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), siteA, siteC, coords]; norm_num

theorem distMA : dist mid siteA = 1 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), mid, siteA, coords]; norm_num

theorem distMC : dist mid siteC = 1 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), mid, siteC, coords]; norm_num

theorem distAQ : dist siteA quarter = 1/2 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), siteA, quarter, coords]; norm_num

theorem distCQ : dist siteC quarter = 3/2 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), siteC, quarter, coords]; norm_num

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem ht_sq : t.ht ^ 2 = 2 * t.γ + t.γ ^ 2 :=
  Real.sq_sqrt (add_nonneg (mul_nonneg (by norm_num) h.slope_pos.le) (sq_nonneg _))

theorem distBA : dist t.siteB siteA = 1 + t.γ := by
  have := h.slope_pos
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), siteB, siteA, coords]
  linear_combination h.ht_sq

theorem distBC : dist t.siteB siteC = 1 + t.γ := by
  have := h.slope_pos
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), siteB, siteC, coords]
  linear_combination h.ht_sq

theorem distWB : dist t.siteW t.siteB = 2 * (1 + t.γ) := by
  have := h.slope_pos
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), siteW, siteB, coords]
  linear_combination 4 * h.ht_sq

theorem distWC : dist t.siteW siteC = 3 * (1 + t.γ) := by
  have := h.slope_pos
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), siteW, siteC, coords]
  linear_combination 9 * h.ht_sq

theorem distMB : dist mid t.siteB ≤ 2 * √t.γ := by
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt h.slope_pos.le,
    mid, siteB, coords]
  linarith [h.ht_sq, mul_le_mul_of_nonneg_left h.slope h.slope_pos.le, h.slope_pos]

theorem distBQ : dist t.siteB quarter ≤ 1/2 + 2*t.γ := by
  have := h.slope_pos
  rw [← sq_le_sq₀ dist_nonneg (by positivity), siteB, quarter, coords]
  linarith [h.ht_sq, sq_nonneg t.γ]

theorem distWA : dist t.siteW siteA ≤ 1 + 9*t.γ := by
  have := h.slope_pos
  rw [← sq_le_sq₀ dist_nonneg (by positivity), siteW, siteA, coords]
  linarith [h.ht_sq, sq_nonneg t.γ]

theorem perimACB : perim3 siteA siteC t.siteB = 2 + t.γ := by
  rw [perim3, distAC, h.distBA, dist_comm, h.distBC]
  ring

theorem perimWCB : perim3 t.siteW siteC t.siteB = 3 * (1 + t.γ) := by
  rw [perim3, h.distWC, dist_comm, h.distBC, dist_comm, h.distWB]
  ring

theorem width3 : Width ({siteA, siteC, t.siteB} : Set Plane) (2 + t.γ) :=
  h.perimACB ▸ width_triangle _ _ _

theorem width4 : Width ({t.siteW, siteA, siteC, t.siteB} : Set Plane) 100 := by
  refine (width_quad _ _ _ _).mono ?_
  rw [distAC, dist_comm siteC, h.distBC, dist_comm t.siteB, h.distWB]
  linarith [h.distWA, h.slope]

theorem le_benchmark :
    t.baseline + t.γ * (t.ν + 2 * t.τ) + 996 * t.C ≤ t.benchmark := by
  unfold benchmark
  linarith [h.gap]

theorem baseline_le : t.baseline + 1000 ≤ t.benchmark := by
  refine le_trans ?_ h.le_benchmark
  linarith [h.slack, mul_nonneg h.slope_pos.le
    (add_nonneg h.cells (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.slants))]

end Admissible

/-! ## Gate layout -/

def rawAt (w : Plane) : Layout Plane t.ports.Index :=
  ((Layout.atom siteC _).prod (Layout.atom t.siteB _)).prod
    ((Layout.atom siteA _).prod (Layout.atom w _))

abbrev raw := t.rawAt t.siteW
abbrev merged := t.rawAt t.siteB

theorem rawAt_supp (w) :
    (t.rawAt w).supp ⊆ {w, siteA, siteC, t.siteB} := by
  rintro s ⟨x,y,h⟩
  by_contra e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at e
  exact h (by simp [rawAt, e.1, e.2.1, e.2.2.1, e.2.2.2])

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem width_raw : Width t.raw.supp 100 :=
  h.width4.subset (t.rawAt_supp _)

theorem width_merged : Width t.merged.supp (2 + t.γ) :=
  h.width3.subset <| (t.rawAt_supp _).trans (by simp)

theorem send_memory {T : t.ports.Index → ℂ} {p : ℝ} (hT : TP t.merged T p) :
    TP t.raw T (p + 2 * (1 + t.γ) * t.M) := by
  have hl : (t.raw.prod (Layout.atom t.siteB t.ports.W)).Local t.merged
      (fun x => (x.1.1, x.1.2.1, x.2)) :=
    fun _ _ _ e => ⟨e.1.1, e.1.2.1, e.2⟩
  have ha : t.raw.At t.siteW (fun x => x.2.2) :=
    fun _ _ e => e.2.2 rfl
  rw [← h.bit_W, ← h.distWB]
  exact (hT.pull hl).send ha

end Admissible

/-! ## Rank pricing -/

theorem tp_factor {I : Type} [Fintype I] (F : Matrix (t.ports.C × t.ports.B) I ℂ)
    (G : Matrix I (t.ports.A × t.ports.W) ℂ) :
    TP t.raw (Gate.asFn (F * G))
      (dist siteC quarter * bits t.ports.C + dist t.siteB quarter * bits t.ports.B +
        dist siteA quarter * bits I + dist t.siteW siteA * bits t.ports.W) := by
  let L := t.raw.prod (Layout.atom siteA I)
  have hc : L.At siteC (fun x => x.1.1.1) := fun _ _ e => e.1.1.1 rfl
  have hb : L.At t.siteB (fun x => x.1.1.2) := fun _ _ e => e.1.1.2 rfl
  have ha : L.At siteA (fun x => x.1.2.1) := fun _ _ e => e.1.2.1 rfl
  have hw : L.At t.siteW (fun x => x.1.2.2) := fun _ _ e => e.1.2.2 rfl
  have hi : L.At siteA Prod.snd := fun _ _ e => e.2 rfl
  have f := (((hc.band_send quarter).prod (hb.band_send _)).prod
    (hi.band_send _)).tp fun p => F p.1 p.2
  have g := (hi.band.prod (ha.band.prod (hw.band_send _))).tp fun p => G p.1 p.2
  rw [zero_add, zero_add] at g
  exact (f.mul g).contract

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem tp_lowRank {T : Gate t.ports ℂ} {d : ℝ}
    (hr : LowRank ((2:ℝ) ^ (t.N + t.M - d)) T) :
    TP t.raw T.asFn (t.baseline + 10 * t.R - d / 2) := by
  by_cases hz : T.rank = 0
  · have : LowRank 0 T := by simp [LowRank, hz]
    rw [this.eq_zero]
    exact TP.zero _ _
  obtain ⟨F,G,e⟩ := factor_rank T
  have q := t.tp_factor F G
  rw [e, distCQ, distAQ, h.bit_C, h.bit_W] at q
  apply q.mono
  have : NeZero T.rank := ⟨hz⟩
  have hi : bits (Fin T.rank) ≤ t.N + t.M - d := by
    rw [bits_le_iff, Fintype.card_fin]
    exact hr
  have hb : dist t.siteB quarter * bits t.ports.B ≤
      (1/2 + 2*t.γ) * (t.M + t.C) :=
    mul_le_mul h.distBQ h.bit_B (bits_nonneg _) (dist_nonneg.trans h.distBQ)
  have hy : (1/2 + 2*t.γ) * t.C ≤ t.R := calc
    _ ≤ 1 * t.C := mul_le_mul_of_nonneg_right (by linarith [h.slope]) (by linarith [h.slack])
    _ ≤ _ := by rw [one_mul]; exact h.slack_le
  unfold baseline
  linarith only [hi, hb, hy, mul_le_mul_of_nonneg_right h.distWA t.M_nonneg, h.excess]

theorem tp_all (T : t.ports.Index → ℂ) :
    TP t.raw T (t.benchmark + 10 * t.R) := by
  have := h.idle
  have := h.read
  have := h.swap
  let G : Gate t.ports ℂ := Matrix.of fun i j => T (i,j)
  have hr : LowRank ((2:ℝ) ^ (t.N + t.M - 0)) G := by
    rw [sub_zero, ← h.bit_A, ← h.bit_W, ← bits_prod, rpow_bits]
    exact LowRank.width _
  exact (h.tp_lowRank hr).mono (by linarith [h.baseline_le])

theorem tp_correction {T : Gate t.ports ℂ} (hr : LowRank t.rankBudget T) :
    TP t.raw T.asFn (t.benchmark - 1000) :=
  (h.tp_lowRank hr).mono (by linarith [h.baseline_le, h.R_pos])

end Admissible

/-! ## Seam pricing -/

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem tp_cell {s : CellShape} {T : Gate t.ports ℂ} (hT : IsCell s T) :
    TP t.merged T.asFn
      (2 * bits s.P + 2 * (1 + t.γ) * bits s.U + 2 * √t.γ * bits s.V) := by
  obtain ⟨a,c,d,e,hT⟩ := hT
  -- Location of the internal indices.
  let Y := s.P × s.P × s.U × s.U × s.V
  let M : Layout Plane Y :=
    (Layout.atom mid _).prod <| (Layout.atom mid _).prod <|
      (Layout.atom t.siteB _).prod <| (Layout.atom t.siteB _).prod <| Layout.atom mid _
  let L := t.merged.prod M
  have hc : L.At siteC (fun z => z.1.1.1) := fun _ _ r => r.1.1.1 rfl
  have hb : L.At t.siteB (fun z => z.1.1.2) := fun _ _ r => r.1.1.2 rfl
  have ha : L.At siteA (fun z => z.1.2.1) := fun _ _ r => r.1.2.1 rfl
  have hw : L.At t.siteB (fun z => z.1.2.2) := fun _ _ r => r.1.2.2 rfl
  have hi : L.At mid (fun z => z.2.1) := fun _ _ r => r.2.1 rfl
  have hj : L.At mid (fun z => z.2.2.1) := fun _ _ r => r.2.2.1 rfl
  have hx : L.At t.siteB (fun z => z.2.2.2.1) := fun _ _ r => r.2.2.2.1 rfl
  have hy : L.At t.siteB (fun z => z.2.2.2.2.1) := fun _ _ r => r.2.2.2.2.1 rfl
  have hv : L.At mid (fun z => z.2.2.2.2.2) := fun _ _ r => r.2.2.2.2.2 rfl
  -- Assemble factors.
  have pa := (ha.band.prod ((hi.band_send _).prod (hx.band_send _))).tp
    (fun z => a z.1 z.2.1 z.2.2)
  have pc := (hc.band.prod ((hj.band_send _).prod (hy.band_send _))).tp
    (fun z => c z.1 z.2.1 z.2.2)
  have pd := (hi.band.prod (hj.band.prod hv.band)).tp
    (fun z => d z.1 z.2.1 z.2.2)
  have pe := (hb.band.prod (hw.band.prod (hx.band.prod (hy.band.prod (hv.band_send _))))).tp
    (fun z => e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
  refine ((((pa.mul pc).mul pd).mul pe).contract.congr ?_).mono ?_
  · rintro ⟨⟨_, _⟩, _, _⟩
    simp only [Y, Fintype.sum_prod_type, Gate.asFn, hT]
  · rw [distMA, h.distBA, distMC, h.distBC]
    linarith only [mul_le_mul_of_nonneg_right h.distMB (bits_nonneg s.V)]

omit h in
/-- Lengths from a mixture between the count weight and mass weight.
Both budgets are met up to one extra bit. -/
private theorem lengths {ι : Type} [Fintype ι] (s : ι → CellShape)
    (hs : CellBounds t s) :
    ∃ ℓ : ι → ℝ, (∑ i, (2:ℝ)^(-ℓ i)) ≤ 1 ∧ (∀ i, ℓ i ≤ t.ν + 1) ∧
      ∀ i, Nonempty (s i).P → Nonempty (s i).U →
        bits (s i).P + bits (s i).U + ℓ i ≤ t.N + t.C + 1 := by
  let p i : ℝ := (Fintype.card (s i).P : ℝ) * Fintype.card (s i).U / 2^(t.N+t.C)
  have p0 i : 0 ≤ p i := by unfold p; positivity
  have sp : ∑ i, p i ≤ 1 := by
    simp only [p, ← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hs.mass
  let q i := (p i + 1 / 2^t.ν) / 2
  have q0 i : 0 < q i := by have := p0 i; unfold q; positivity
  have two : (0:ℝ) < 2 := by norm_num
  refine ⟨fun i => -Real.logb 2 (q i), ?_, ?_, ?_⟩
  · simp_rw [neg_neg, Real.rpow_logb two (by norm_num) (q0 _)]
    simp only [q, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have sc : (Fintype.card ι : ℝ) / 2^t.ν ≤ 1 := (div_le_one (by positivity)).mpr hs.count
    linarith
  · intro i
    have h : 0 - t.ν - 1 ≤ Real.logb 2 (q i) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (q0 i), Real.rpow_sub two,
        Real.rpow_sub two, Real.rpow_zero, Real.rpow_one]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (p0 i)) two.le
    linarith
  · intro i _ _
    have h : bits (s i).P + bits (s i).U - (t.N+t.C) - 1 ≤ Real.logb 2 (q i) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (q0 i), Real.rpow_sub two,
        Real.rpow_sub two, Real.rpow_add two, rpow_bits, rpow_bits, Real.rpow_one]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) two.le
    linarith

theorem tp_merged {T : Gate t.ports ℂ} (hT : Seam t T) :
    TP t.merged T.asFn (2 * t.N + t.γ * (t.ν + 2 * t.τ) + 4 * t.C) := by
  obtain ⟨ι, inst, s, G, hs, hG, rfl⟩ := hT
  obtain ⟨ℓ,hℓ,count,mass⟩ := lengths s hs
  have eq : Gate.asFn (∑ i, G i) = fun x => ∑ i, (G i).asFn x := by
    ext; exact Matrix.sum_apply ..
  rw [eq]
  apply tp_sum_length h.width_merged ℓ hℓ
  intro i
  rcases isEmpty_or_nonempty (s i).P with e | nep
  · obtain ⟨_,_,_,_,h⟩ := hG i
    refine (TP.zero _ _).congr ?_
    rintro ⟨⟨_,_⟩,_,_⟩
    simp [Gate.asFn, h]
  rcases isEmpty_or_nonempty (s i).U with e | neu
  · obtain ⟨_,_,_,_,h⟩ := hG i
    refine (TP.zero _ _).congr ?_
    rintro ⟨⟨_,_⟩,_,_⟩
    simp [Gate.asFn, h]
  apply (h.tp_cell (hG i)).mono
  have sl : bits (s i).U ≤ t.τ := (bits_le_iff _ _).mpr (hs.slant i)
  rw [bits_eq (s i).V]
  linarith only [hs.vertical i, mass i nep neu,
    mul_le_mul_of_nonneg_left sl h.slope_pos.le,
    mul_le_mul_of_nonneg_left (count i) h.slope_pos.le, h.slope, h.slack]

theorem tp_seam {T : Gate t.ports ℂ} (hT : Seam t T) :
    TP t.raw T.asFn (t.benchmark - 1000) := by
  apply (h.send_memory (h.tp_merged hT)).mono
  have hle := h.le_benchmark
  unfold baseline at hle
  linarith [h.slack]

theorem tp_cheap {T X : Gate t.ports ℂ} (hT : Seam t T) (hX : LowRank t.rankBudget X) :
    TP t.raw (Gate.asFn (T + X)) (t.benchmark - 1) :=
  ((h.tp_seam hT).add (h.tp_correction hX) h.width_raw).mono (by rw [max_self]; linarith)

end Admissible

end OAI.NumberTheory.Transcendence.Tensor.Sensor.Target
