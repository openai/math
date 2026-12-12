module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.FrameCost
public import OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.ScalarFrameBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.CertificateOperations
import OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.LaurentTruncation
import OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.FourierBlocks
import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.TransportComposition

/-!
# Height bounds for the Fourier frame operators

Assemble scalar bounds into a matrix bound in both frame directions. For `D` modes and
scale `k`, the bound has a constant term and a term of order `k² D`.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open OAI.LinearAlgebra.Matrix (translateJet truncatedMul_mul translateJet_add)

open OAI.Analysis.Fourier
namespace HeightBounds.FourierTruncation

open OAI.NumberTheory.Transcendence.Schanuel Calibration Places Matrix PowerSeries FourierFrames
open Polylogarithm (Shape)

section

variable {m : HeightBudget} {Y J : Type}
variable [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]
variable {k K : ℝ} {N D : ℕ} [NeZero N]

/-- Diagonal cost tape. -/
private def Cover (m : HeightBudget) (f : Shot → ComplexMatrix Y) (cost : ℝ) : Prop :=
  UniformBound m f 0 cost cost

variable {f g : Shot → ComplexMatrix Y} {C E : ℝ}

private lemma Cover.zero : Cover m (fun _ => (0 : ComplexMatrix Y)) C := UniformBound.zero

private lemma Cover.mono (h : Cover m f C) (le : C ≤ E) : Cover m f E :=
  UniformBound.mono h le_rfl le le

private lemma Cover.congr (h : Cover m f C) (eq : ∀ S, f S = g S) :
    Cover m g C :=
  (funext eq) ▸ h

private lemma Cover.mul (h : Cover m f C) (hg : Cover m g E) :
    Cover m (fun S => f S * g S) (C + E) := by
  simpa only [Cover, add_zero] using UniformBound.mul h hg

private lemma Cover.smul (h : Cover m f C) {g : Shot → ℂ} (hg : ScalarBound m g 0 E E) :
    Cover m (fun S => g S • f S) (E + C) := by
  simpa only [Cover, add_zero] using UniformBound.smul h hg

private lemma Cover.sum {ι : Type} [Fintype ι] {p : ι → Shot → ComplexMatrix Y}
    (h : ∀ i, Cover m (p i) C) :
    Cover m (fun S => ∑ i, p i S) (C + Fintype.card ι) :=
  (UniformBound.sum fun i (_ : i ∈ Finset.univ) => h i).mono le_rfl (by simp) (by simp)

private lemma cover_of_cells {f : Shot → Block D Y}
    (h : ∀ i l, Cover m (fun S => cell i l (f S)) C) :
    Cover m f (C + D + D) := by
  simpa only [Fintype.card_fin, sum_cell] using Cover.sum fun i => Cover.sum (h i)

/-! ## Static tiles -/

private lemma cover_tile (A : Matrix Y Y ℂ)
    (pay : ∀ v r b, m.env v r b → MatrixHeight.LocalBound v (b * C) A)
    (shot : ∀ S, m.good S → MatrixHeight.LocalBound S.v (cap m.k m.a * C) (A.map S.σ))
    (i l : Fin D) :
    Cover m (fun S => tile i l (A.map S.σ)) C := by
  apply UniformBound.atom le_rfl ((tile i l A).map Laurent.C)
  · intro S _ z _ _
    rw [Laurent.run_map_C, map_tile]
  · intro v r b h
    rw [HeightBudget.globalBound, affineBudget_diag, mul_zero, add_zero]
    exact Laurent.Pays.map_C (pays_tile (pay v r b h) ..)
  · intro S h
    rw [HeightBudget.localBound, affineBudget_diag, zero_div, sub_zero]
    exact pays_tile (shot S h) ..

private lemma cover_id (i l : Fin D) :
    Cover m (fun _ => tile i l (1 : Matrix Y Y ℂ)) 0 := by
  have unit (S : Shot) : (1 : Matrix Y Y ℂ).map S.σ = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have h := cover_tile (m := m) (C := 0) (1 : Matrix Y Y ℂ)
    (fun _ _ _ _ => by rw [mul_zero]; exact .one)
    (fun _ _ => by rw [mul_zero, unit]; exact .one) i l
  simpa only [unit] using h

private structure Anchor (m : HeightBudget) (N : ℕ) (ζ : ℂ) : Prop where
  prim : IsPrimitiveRoot ζ N
  log_le : ∀ v r b, m.env v r b → |v.log N| ≤ b

variable {ζ : ℂ}

private lemma cover_beam (h : Anchor m N ζ)
    (P : (J → ZMod N) → Equiv.Perm Y) (j) (i l : Fin D) :
    Cover m (fun S => tile i l (spectralProjector (S.σ ζ) P j)) (beamCost J N) := by
  simp_rw [← map_spectralProjector]
  apply cover_tile
  · intro v r b e
    exact pays_beam v ((m.sound e).2.2.trans (m.sound e).2.1) (h.log_le _ _ _ e) h.prim ..
  · intro S g
    rw [map_spectralProjector]
    have e := m.shot g
    have hn : |S.v.log N| ≤ cap m.k m.a := by
      have := h.log_le _ _ _ e
      rw [Place.log]
      rwa [Place.log, ← S.map_abv, map_natCast] at this
    exact pays_beam _ (S.map_a.trans_le ((m.sound e).2.2.trans (m.sound e).2.1)) hn
      (h.prim.map_of_injective S.σ.injective) ..

/-! ## Cords -/

private lemma rider_mono {a b : ℕ} (h : a ≤ b) :
    riderCost k K a ≤ riderCost k K b := by
  unfold riderCost
  gcongr

/-- Surcharge in covering a cord: besides beam cost, pay the frequency sum. -/
private def setup (J : Type) [Fintype J] [DecidableEq J] (N : ℕ) [NeZero N] : ℝ :=
  beamCost J N + Fintype.card (J → ZMod N)

private lemma setup_nonneg : 0 ≤ setup J N := add_nonneg beamCost_nonneg (by positivity)

/-- Cover cost for a cord (before surcharge), and, in fact, for a shift.
The extra D's pay for the two mode sums and the binomial coefficient. -/
private def fare (k K : ℝ) (D : ℕ) : ℝ := riderCost k K D + D + D + D

-- Frequencies with zero beam can be ignored. Universality across shots
-- matters here; we support pruning on frequencies *known* irrelevant
-- shot-independently.
private lemma cover_cord (h : Anchor m N ζ)
    (rev : Bool) (P : (J → ZMod N) → Equiv.Perm Y) (v : Shot → J → ℂ⟦X⟧ˣ)
    (low : ∀ j, spectralProjector ζ P j ≠ 0 → ∀ n, ScalarBound m (fun S => amplitude rev (v S) j n)
      0 (riderCost k K n) (riderCost k K n)) :
    Cover m (fun S => cordToe D (S.σ ζ) P rev (v S)) (fare k K D + setup J N) := by
  refine (cover_of_cells
    (C := riderCost k K D + beamCost J N + Fintype.card (J → ZMod N)) ?_).mono ?_
  · intro i l
    by_cases il : l.val ≤ i.val
    · simp only [cell_cordToe, ite_eq_left il]
      apply Cover.sum
      intro j
      by_cases hz : spectralProjector ζ P j = 0
      · apply Cover.zero.congr
        intro S
        rw [← map_spectralProjector, hz, Matrix.map_zero _ (map_zero _), tile_zero, smul_zero]
      exact ((cover_beam h P j i l).smul (low j hz _)).mono
        (add_le_add (rider_mono (by omega)) le_rfl)
    · simp only [cell_cordToe, ite_eq_right il]
      exact Cover.zero
  · unfold fare setup
    linarith only [Nat.cast_nonneg (α := ℝ) D]

/-! ## Shifts -/

-- The binomial tapes: just use Pascal addition to certify
-- all coefficients in a row at cost the row index.
private lemma strip_choose (n i : ℕ) :
    ScalarBound m (fun _ => (n.choose i : ℂ)) 0 n n := by
  induction n generalizing i with
  | zero =>
    cases i
    · simpa using ScalarBound.one (m := m)
    · simp only [Nat.choose_zero_succ, Nat.cast_zero]
      exact ScalarBound.zero
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.cast_one]
      exact ScalarBound.one.mono le_rfl (by positivity) (by positivity)
    | succ i =>
      rw [Nat.choose_succ_succ, Nat.cast_add, Nat.cast_succ]
      exact ((ih i).add (ih (i + 1))).mono le_rfl le_rfl (by simp)

private lemma cover_shift (x : Shot → ℂ)
    (paid : ∀ n, ScalarBound m (fun S => x S ^ n) 0 (riderCost k K n) (riderCost k K n)) :
    Cover m (fun S => translateJet Y D (x S)) (fare k K D) := by
  apply cover_of_cells
  intro i l
  simp only [cell_shift]
  have c := strip_choose (m := m) l.val i.val
  have scalar := c.mul (paid (l.val - i.val))
  rw [add_zero] at scalar
  apply ((cover_id i l).smul scalar).mono
  rw [add_zero, add_comm]
  exact add_le_add (rider_mono (by omega)) (by exact_mod_cast l.isLt.le)

private lemma strip_neg_pow (x : Shot → ℂ) (n : ℕ)
    (h : ScalarBound m (fun S => x S ^ n) 0 C C) :
    ScalarBound m (fun S => (-x S) ^ n) 0 C C := by
  rcases Nat.even_or_odd n with p | p
  · simpa only [p.neg_pow] using h
  · simp only [p.neg_pow]
    exact h.neg

/-! ## Gates -/

variable {s : Shape} {c : s.Code} {q : s.Q}
variable (play : GL s.Wire (ZMod N) →* Equiv.Perm Y)
variable {a b : Shot → EndpointSeries s c q N}

-- For the shear cord, cancellations require a difference hypothesis:
-- satisfied precisely as needed, by the Beam observation on relevance!
private lemma cover_w (h : Anchor m N ζ) (r : Rider m k K a) (rev : Bool) :
    Cover m (fun S => cordToe D (S.σ ζ) (sheetAction play c q) rev (a S).w)
      (fare k K D + setup (s.Sheet c q (ZMod N)) N) :=
  cover_cord h _ _ _ fun j nz n =>
    r.w n (fun i => freq rev (j i)) (fun _ => freq_lt ..)
      (fun a => diff_freq (diff_eq_zero h.prim nz a) rev)

private lemma cover_v (h : Anchor m N ζ) (r : Rider m k K a) (rev : Bool) :
    Cover m (fun S => cordToe D (S.σ ζ) (translationAction play q) rev (fun _ => (a S).v q))
      (fare k K D + setup Unit N) :=
  cover_cord h _ _ _ fun j _ n => by
    simpa [amplitude] using r.v n _ (freq_lt rev (j ()))

private def seed (K : ℝ) (c : s.Code) (q : s.Q) (N : ℕ) [NeZero N] : ℝ :=
  6 * K + 2 * (setup Unit N + setup (s.Sheet c q (ZMod N)) N)

private lemma seed_nonneg (hK : 0 ≤ K) : 0 ≤ seed K c q N :=
  add_nonneg (mul_nonneg (by norm_num) hK)
    (mul_nonneg (by norm_num) (add_nonneg setup_nonneg setup_nonneg))

-- A gate composes six tapes:
-- undo frame (two cords), shift to origin, shift to destination,
-- new frame (two cords). Hence we can conform with a quota,
-- with gate seed 6*K + surcharges for both frames.
private lemma cover_gate (h : Anchor m N ζ) (hk : 1 ≤ k)
    (ra : Rider m k K a) (rb : Rider m k K b) :
    Cover m (fun S => transitionMatrix D play (S.σ ζ) (a S) (b S)) (quota k (seed K c q N) D) := by
  have frame := (cover_w (D := D) play h rb false).mul (cover_v play h rb false)
  have undo := (cover_v (D := D) play h ra true).mul (cover_w play h ra true)
  have x := cover_shift (Y := Y) (D := D) _ rb.x
  have y := cover_shift (Y := Y) (D := D) (fun S => -(a S).x) fun n => strip_neg_pow _ _ (ra.x n)
  simp_rw [transitionMatrix, frameMatrix, frameMatrixInv, truncatedMul_mul, sub_eq_add_neg, translateJet_add]
  apply ((frame.mul (x.mul y)).mul undo).mono
  unfold quota seed fare riderCost
  have nd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ hk (n := 2)) nd, nd]

private def path (rev : Bool) {Y : Type} [Fintype Y] [DecidableEq Y]
    (G : GL Y ℂ) : Matrix Y Y ℂ := (if rev then G⁻¹ else G).val

-- The return direction is identical: swap the stays.
private lemma cover_port {rev : Bool} (h : Anchor m N ζ) (hk : 1 ≤ k)
    (a b : Shot → EndpointRoots s c q N)
    (ra : Rider m k K (fun S => (a S).expand (S.σ ζ)))
    (rb : Rider m k K (fun S => (b S).expand (S.σ ζ))) :
    Cover m (fun S => path rev (rootTransport D play (S.σ ζ) (a S) (b S))) (quota k (seed K c q N) D) := by
  have prim (S : Shot) := h.prim.map_of_injective S.σ.injective
  cases rev
  · exact (cover_gate play h hk ra rb).congr fun S =>
      (rootTransport_val D play (prim S) ..).symm
  · exact (cover_gate play h hk rb ra).congr fun S => by
      rw [path, ite_eq_left rfl, rootTransport_inv D play (prim S), rootTransport_val D play (prim S)]

end

/-! ## Fueled itinerary leg -/

section

open TorusPaths Filter LocalWeights

variable {p n L N : ℕ} [Fact p.Prime]
variable {d : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet d.clock z t tc L} {B : Base P}
variable {A : Preset B} {arc : Bool}
variable {r : PolylogEncodingShape P.h P.sel} {e : PathStep (ThetaLimit n)}

private lemma anchor_market {i : ℕ} (M : Marks A i N) (arc : Bool) (interval : ℝ) :
    Anchor (heightBudget M arc interval) N M.ζ where
  prim := M.ζ_prim
  log_le := by
    intro v r b env
    change Envelope .. at env
    exact env.logN.trans env.le

variable [HasFullValueGroup] [StateSpace.Facts] [Fact L.Prime]
variable {d' : ℕ} {stage : MeasurementStage (P.job d')} {u : LocalPriceExtension p}

-- For a fueled leg, ScalarFrameBound provides riders with the *same* K
-- (for both endpoints and all modes). Surcharges don't vary with cloud
-- index either, so these tapes supply clips of exactly the quota form.
private lemma offered (scalar : ScalarFrameBound) (rev : Bool)
    (l : SimultaneousMarking A stage u) (v : PermutationRepresentation stage L r.shape) (w : WidthProfile)
    {code : ℕ → r.shape.Code}
    (fuel : ∀ᶠ i in d.U, Fueled r (code i) e arc (d.clock.k i) d.clock.a) :
    ∀ᶠ i in d.U, Offered (heightBudget (l.mark i) arc stage.s) w i
      (Y := v.productRack w i) (fun b S => path rev (l.port r v w code e arc S i b)) := by
  filter_upwards [scalar A stage.s stage.s_mem r e arc, fuel] with i hi h
  obtain ⟨K, hK, hr⟩ := hi _ (l.mark i) (code i) h
  refine ⟨seed K (code i) (e.dir .v .w) (stage.rootsOfUnityOrder L i), seed_nonneg hK, ?_⟩
  intro b cut hcut
  have cover := cover_port (rev := rev) (D := w.width i b) (v.act i b)
    (anchor_market (l.mark i) arc stage.s) (d.clock.one_lt_k i).le _ _
    (hr _ (.inl rfl)) (hr _ (.inr rfl))
  exact UniformBound.clip cover cut

end
end HeightBounds.FourierTruncation

open HeightBounds.FourierTruncation Filter in
public theorem Calibration.FrameCost.of_scalarFrameBound (h : HeightBounds.ScalarFrameBound) : Calibration.FrameCost := by
  intro _ _ p n L _ _ _ D z t tc P B d A s u l r v w hw α code e arc test hst fuel g hg
  constructor
  · refine allowed_of_offer l α g hw hst (offered h false l v w fuel) ?_
    filter_upwards [hg] with i hi
    filter_upwards [hi] with b hb
    exact ⟨congrArg (path false) hb.1, congrArg (path false) hb.2⟩
  · refine allowed_of_offer l α g⁻¹ hw hst (offered h true l v w fuel) ?_
    filter_upwards [hg] with i hi
    filter_upwards [hi] with b hb
    exact ⟨congrArg (path true) hb.1, congrArg (path true) hb.2⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel
