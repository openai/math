module

public import OAI.NumberTheory.ABC.Decoder.Inflate
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.OrbitFrame
public import OAI.NumberTheory.ABC.Witt.WeightsBasic

/-!
# Reading probe identities from jets on a product of orbits

The input packets factor through coefficient rows by `liftAmbient`.
A used joint coefficient only spends the aperture in a good channel,
and at most the ambient Carnot cutoff in a bad channel. This is
the weight bound `joint_budget`. The test monomials from the
projection are cheap in Carnot degree since they lie in the aperture.
Hence the inflation correctness criterion applies to probe residuals
of small per-channel degree and high order at packet centers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open OAI.NumberTheory.ABC.Decoder (inflate testMonomial joint inBlocks inflate_correct)
open OAI.NumberTheory.ABC.Decoder
  (weight_eq_sum_curry curry_joinAddEquiv joinAddEquiv_curry weight_joinAddEquiv)
open OAI.NumberTheory.ABC Witt Finsupp MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {d s p q n : ℕ} {B : Shape d s} {a : ℝ}

/-- Per-channel Carnot weight. -/
def channelWt (p : ℕ) (i : Fin n) (x : Fin n × Slot B) : ℝ :=
  if x.1 = i then carnot p x.2 else 0

theorem weight_channelWt (i : Fin n) (m : (Fin n × Slot B) →₀ ℕ) :
    weight (channelWt p i) m = weight (carnot p) (m.curry i) := by
  rw [weight_eq_sum_curry, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [channelWt]
  · intro j _ hj
    simp [channelWt, hj, weight_apply]

private theorem test_deg (ha : a ≤ 1) (b : Fin n → Aperture p B q a) (i : Fin n) :
    Deg (channelWt p i) ((d : ℝ)^2 * q * (p : ℝ)^(s-1))
      (testMonomial (k := ZMod p) Subtype.val (Aperture.embed ha) b) := by
  apply Deg.monomial
  rw [weight_channelWt, joint, curry_joinAddEquiv]
  exact (b i).carnot_le ha

private theorem support_tested (ha : a ≤ 1) (b : Fin n → Aperture p B q a)
    {f : MvPolynomial (Fin n × Slot B) (ZMod p)}
    (hf : ∀ i, Deg (channelWt p i) ((d : ℝ)^2 * q * (p : ℝ)^(s-1)) f) :
    ∀ m ∈ (testMonomial Subtype.val (Aperture.embed ha) b * f).support,
      m ∈ Set.range (joint (Subtype.val : Ambient p B q → _)) := by
  intro m hm
  refine ⟨fun i => ⟨m.curry i, ?_⟩, joinAddEquiv_curry _⟩
  rw [← weight_channelWt i m]
  refine ((test_deg ha b i).mul (hf i) m hm).trans ?_
  rw [← two_mul, ← mul_assoc, ← mul_assoc]
  gcongr
  norm_num

private theorem joint_budget (ha : 0 ≤ a) {β : ℝ}
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (v : Fin n → Ambient p B q)
    (hv : ∀ j ∉ J, weight (smallWt p) (v j).val ≤ a * q * (p : ℝ)^(s-1)) :
    weight (fun x => smallWt p x.2) (joint Subtype.val v) ≤
      (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ)^(s-1) := by
  let aperture := a * q * (p : ℝ)^(s-1)
  let cutoff := 4 * (d : ℝ)^2 * q * (p : ℝ)^(s-1)
  have ha' : 0 ≤ aperture := by dsimp [aperture]; positivity
  rw [joint, weight_joinAddEquiv]
  calc
    _ ≤ ∑ j, (aperture + if j ∈ J then cutoff else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split
      · exact (weight_smallWt_le p (v j).val).trans
          ((v j).property.trans (le_add_of_nonneg_left ha'))
      · rw [add_zero]
        exact hv j ‹_›
    _ = n * aperture + J.card * cutoff := by
      simp [Finset.sum_add_distrib]
    _ ≤ n * aperture + β * n * cutoff := by
      have : 0 ≤ cutoff := by dsimp [cutoff]; positivity
      gcongr
    _ = _ := by dsimp [aperture, cutoff]; ring

variable [Fact p.Prime] [NeZero d] [NeZero s] {o : Orbit p B}
variable {Row Col : Type*} [Fintype Row] {β radius : ℝ}

/-- A per-channel degree bound and a jet vanishing condition. -/
def Residual (q : ℕ) (o : Orbit p B) (g : Fin n → Reduct d s p) (radius : ℝ)
    (f : MvPolynomial (Fin n × Slot B) (ZMod p)) : Prop :=
  (∀ i, Deg (channelWt p i) ((d : ℝ)^2 * q * (p : ℝ)^(s-1)) f) ∧
  High (fun x => smallWt p x.2) radius
    (inBlocks (fun j => o.point (g j)) f)

theorem readJets (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hr : (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ)^(s-1) ≤ radius)
    (g : Fin n → Reduct d s p)
    (F : Matrix Col Row (MvPolynomial (Fin n × Slot B) (ZMod p)))
    (S : Matrix Row Col (ZMod p)) (target : Matrix Col Col (ZMod p))
    (P : Fin n → Matrix (Ambient p B q) (Aperture p B q a) (ZMod p))
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (hP : ∀ j ∉ J, P j = fr.frame (g j))
    (h : ∀ e0 e0', Residual q o g radius
      ((F * S.map (C (σ := Fin n × Slot B))) e0 e0' - C (target e0 e0'))) :
    inflate Subtype.val (Aperture.embed (p := p) (B := B) (q := q) ha') F * (piKronecker P ⊗ₖ S) =
      piKronecker (fun j => testProj p B q a * P j) ⊗ₖ target := by
  choose Q hQ hgood using fun j => fr.liftAmbient (g j) (P j)
  refine inflate_correct Subtype.val_injective _ _ (testProj_apply ha')
    (fun j => o.point (g j)) F S target P Q ?_ ?_
  · exact hQ
  intro b e0 e0'
  refine ⟨support_tested ha' b (h e0 e0').1, ?_⟩
  intro v c nz
  rw [piKronecker_apply, Finset.prod_ne_zero_iff] at nz
  rw [map_mul]
  apply ((h e0 e0').2.mul_left (fun x => smallWt_nonneg ..)).coeff_eq_zero
  refine (joint_budget ha J hJ v ?_).trans hr
  intro j hj
  exact le_of_not_gt fun hx =>
    nz j (Finset.mem_univ j) (hgood j (hP j hj) (v j) hx (c j))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
