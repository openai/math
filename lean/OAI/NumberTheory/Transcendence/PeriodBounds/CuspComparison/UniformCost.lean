module

public import OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.GridEntropy
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ProductBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LatticeNoise

/-! # Uniform charge per replica on diffuse lists

Use a larger ghost to dither arbitrary frequencies with independent uniform
noise, repeated across the replicas. The remainder lies close to a coarse grid
of low entropy. No Gaussian approximation needed.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

variable {X Q J S : Type} [Alphabet Q] [Fintype J]

private theorem price_one (w : Q → ℂ) (hw : ∀ q, Lattice (w q)) :
    shannon w ≤ 8 + moment w := by
  have h := H_cell (unif Q) w 2 (R := 1) le_rfl
  norm_num [cell] at h
  apply le_trans (shannon_mono _ ) h
  have h2 (q : Q) :
      (w q).re = ⌊(w q).re⌋ ∧ (w q).im = ⌊(w q).im⌋ := by
    obtain ⟨⟨i,a⟩,⟨j,b⟩⟩ := hw q
    simp [a,b]
  intro q s e
  simp only [Prod.mk.injEq] at e
  exact Complex.ext ((h2 q).1.trans (by rw [e.1]; exact (h2 s).1.symm))
    ((h2 q).2.trans (by rw [e.2]; exact (h2 s).2.symm))

private theorem price {w : Q → J → ℂ} {d : ℝ}
    (hw : ∀ q j, Lattice (w q j)) (df : Diffuse w d) :
    shannon w ≤ (8 + d) * Nat.card J := by
  refine ((unif Q).H_pi_le _).trans ((Finset.sum_le_sum (g := fun _ => (8+d))
    (fun j _ => (price_one _ (fun q => hw q j)).trans (add_le_add le_rfl (df.single j)))).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, mul_comm]

omit [Digit] in
lemma massSq_uniform [SeminormedAddCommGroup X] {b : J → X} {d : ℝ}
    (h : ∀ j, ‖b j‖ ≤ d) : massSq b ≤ d ^ 2 * Nat.card J := by
  rw [Nat.card_eq_fintype_card, mul_comm]
  simpa [massSq] using Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2)

def taxCore (t : Therm) (d r : ℝ) :=
  √(2 * (d * r ^ 2)) + 4 * t.width * √(8 + d)

def tax (t : Therm) (d r : ℝ) :=
  taxCore t (2 * (2 * (d + 1) + 16)) r + 1

namespace Meter.Laws

variable {A : Arena} [Fold A] {m : Meter A} {k : ℝ} {toll : ℝ → ℝ}
    (L : Laws m k toll)
include L

variable [Alphabet X] {t : Therm} {g : X → S} {a : A X} {d r : ℝ}
    {z : X → J → ℂ} {w : Q → J → ℂ}

private lemma stamped (ha : Lit t g a) (hd : 0 ≤ d)
    (hz : ∀ x j, ‖z x j‖ ≤ r)
    (hw : ∀ q j, Lattice (w q j)) (df : Diffuse w d) :
    m.fee t.u a (choir z w) ≤ taxCore t d r * √(Nat.card J) := by
  apply (L.invoice ha _ w (fun x _ _ e => congrArg (z x ⬝ᵥ ·) e)).trans
  rw [taxCore, add_mul, mul_assoc (4 * _), ← Real.sqrt_mul (show 0 ≤ 8 + d by positivity)]
  exact add_le_add (df.choir_gauge hd (fun x => massSq_uniform (hz x)))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (price hw df))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr t.le)))

theorem dither [Nonempty J]
    (ha : Lit t g a) (hd : 0 ≤ d) (hr : 0 < r)
    (hz : ∀ x j, ‖z x j‖ ≤ r)
    (hw : ∀ j, EvenList (fun q => w q j)) (df : Diffuse w d)
    (C : ℝ)
    (own : ∀ {R : Type} [Alphabet R] (v : R → ℂ), EvenList v → (∀ q, ‖v q‖ ≤ 2) →
      m.fee t.u a (choir z (chorus J v)) ≤ C * √(Nat.card J)) :
    m.fee t.u a (choir z w) ≤ (tax t d r + 2*C) * √(Nat.card J) := by
  have card : (1:ℝ) ≤ Nat.card J := by exact_mod_cast (@Nat.card_pos J _ _)
  obtain ⟨δ,hδ,soft⟩ := L.muted t J r hr
  let c : ℝ := 1 / √(Nat.card J)
  have cpos : 0 < c := by unfold c; positivity
  obtain ⟨R, inst, ⟨b⟩⟩ := air (lt_min hδ cpos)
  let e (q : Q) (j : J) := b.error (w q j)
  have de : Diffuse e 1 := by
    apply Diffuse.of_mass
    intro q
    refine (massSq_uniform (fun j => (b.small (w q j)).trans (min_le_right ..))).trans ?_
    rw [show c = 1 / √(Nat.card J) from rfl, div_pow, Real.sq_sqrt (by positivity),
      div_mul_cancel₀ _ (by positivity), one_pow]
  have err : m.fee t.u a (choir z e) ≤ 1 := by
    refine soft ha (fun j => ?_) (.inr ⟨hz, fun _ _ => (b.small _).trans (min_le_left ..)⟩)
    obtain ⟨p,hp⟩ := hw j
    exact ⟨p, fun q => (congrArg b.error (hp q)).trans (b.symm _)⟩

  let W (p : Q × (J → R)) := (w - e) p.1
  let slide (q : Q) : Equiv.Perm (J → R) := Equiv.piCongrRight (fun j => b.wind (w q j))
  let π : Equiv.Perm (Q × (J → R)) :=
    ⟨fun p => (p.1,slide p.1 p.2), fun p => (p.1,(slide p.1).symm p.2),
      by intro; simp, by intro; simp⟩
  let N (p : Q × (J → R)) := chorus J b.noise p.2
  have dn : Diffuse N (2 ^ 2) := (Diffuse.iid b.even b.bound).snd
  let n := N ∘ π - N
  have dm : Diffuse n 16 := ((dn.perm π).sub dn).mono (by norm_num)
  have lat (p : Q × (J → R)) (j : J) : Lattice ((W - n) p j) :=
    b.lattice (w p.1 j) (p.2 j)

  have two : m.fee t.u a (choir z n) ≤ 2 * C * √(Nat.card J) := by
    apply (L.minus _ _ z (N ∘ π) N).trans
    rw [L.port, L.deck₂, mul_assoc, two_mul]
    exact add_le_add (own b.noise b.even b.bound) (own b.noise b.even b.bound)

  rw [← sub_add_cancel w e]
  apply (L.plus ..).trans
  rw [← L.deck₁ (R := J → R) _ _ z (w-e)]
  change m.fee t.u a (choir z W) + _ ≤ _
  rw [← sub_add_cancel W n]
  apply (add_le_add ((L.plus ..).trans (add_le_add
    (L.stamped ha (by positivity) hz lat ((df.sub de).fst.sub dm)) two)) err).trans
  rw [tax, add_mul, add_mul]
  linarith [Real.one_le_sqrt.mpr card]

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
