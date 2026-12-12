module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.RepeatedProducts

/-! # Carries with a pool

An approximately recorded error in a query on the replicas costs
O(1) per square-root replication.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

open Matrix OAI.NumberTheory.Transcendence.MixedTate.Interpolation

variable {J : Type} [Fintype J]

lemma massSq_sub {E : Type} [SeminormedAddCommGroup E] (b c : J → E) :
    massSq (b - c) ≤ 2 * (massSq b + massSq c) := by
  rw [massSq, massSq, massSq, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Pi.sub_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) _).trans ?_
  nlinarith [sq_nonneg (‖b j‖ - ‖c j‖)]

/-- Row action preserving total mass. -/
def Spin (G : Matrix J J ℂ) : Prop :=
  ∀ b, massSq (G *ᵥ b) = massSq b

lemma EvenList.twist {Q : Type} {w : Q → ℂ} (sw : EvenList w) (G : Matrix J J ℂ)
    (j : J) :
    EvenList (fun q => (chorus J w q ᵥ* G) j) := by
  obtain ⟨e,he⟩ := sw
  let p := Equiv.piCongrRight (fun _ : J => e)
  refine ⟨p, fun q => ?_⟩
  dsimp only
  rw [show chorus J w (p q) = -chorus J w q from funext fun i => he (q i),
    neg_vecMul]
  rfl

private lemma flip (G : Matrix J J ℂ) (b c : J → ℂ) :
    b ⬝ᵥ (c ᵥ* G) = (G *ᵥ b) ⬝ᵥ c := by
  rw [dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]

variable [Digit]

lemma Diffuse.twist {Q : Type} [Alphabet Q] {w : Q → J → ℂ} {d : ℝ}
    (h : Diffuse w d) {G : Matrix J J ℂ} (g : Spin G) :
    Diffuse (fun q => w q ᵥ* G) d := by
  intro b
  simp_rw [flip]
  rw [← g b]
  exact h _

/-- An overall bound on the layered fee, per square-root replication.
d bounds frequency moduli; r bounds old and new scalar queries;
s bounds entropy per copy; C is the fee bound at frequency radius 2. -/
def poster (t : Therm) (d r s C : ℝ) :=
  (tax t (d^2) r + 2*C) +
  (√(2 * (d^2 * (8*r^2 + 2))) + 2 * t.width * √s + 1)

namespace Meter.Laws

variable {A : Arena} [Fold A] {m : Meter A} {k : ℝ} {toll : ℝ → ℝ}
    (L : Laws m k toll)
include L

theorem ensemble (t : Therm) (n : ℕ) {d : ℝ} (hd : 0 < d)
    (G : Matrix (StateBlocks n) (StateBlocks n) ℂ) (spin : Spin G) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {r s C : ℝ}, 0 < r →
    ∀ {X Y S Q : Type} [Alphabet X] [Alphabet Y] [Alphabet Q]
      {a : A X} {g : X → S} {z : X → ℂ}
      {w : Q → ℂ}
      (new predict : Y × (StateBlocks n → X) → StateBlocks n → ℂ),
    Lit t g a → (∀ x, ‖z x‖ ≤ r) → m.Quiet t.u a z 2 C →
    EvenList w → (∀ q, ‖w q‖ ≤ d) →
    (∀ p j, ‖new p j‖ ≤ r) →
    (unif _).CE predict (fun p => (p.1, g ∘ p.2)) ≤ s * Nat.card (StateBlocks n) →
    (∀ p j, ‖new p j - (G *ᵥ (z ∘ p.2)) j - predict p j‖ ≤ δ) →
    m.fee t.u (A.anchor Y t.u ⊠ copies n a)
        (choir new (chorus _ w)) ≤
      poster t d r s C * √(Nat.card (StateBlocks n)) := by
  let J := StateBlocks n
  obtain ⟨δ,hδ,soft⟩ := L.muted t J d hd
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro r s C hr X Y S Q _ _ _ a g z w y f ha hz cal sw hw hy hf err

  let st := A.anchor Y t.u ⊠ copies n a
  let old (p : Y × (J → X)) := G *ᵥ (z ∘ p.2)
  let e := y - old - f
  let W := chorus J w
  have lst : Lit t (fun p => (p.1, g ∘ p.2)) st :=
    (Lit.hot id).pack (ha.copies n)
  have df : Diffuse W (d^2) := Diffuse.iid sw hw
  have hf' (p) : massSq (f p) ≤ (8*r^2 + 2) * Nat.card J := by
    rw [show f p = y p - old p - e p by simp [e]]
    have ho : massSq (old p) ≤ r^2 * Nat.card J := by
      unfold old; rw [spin]
      exact massSq_uniform (fun j => hz _)
    have he : massSq (e p) ≤ 1^2 * Nat.card J :=
      massSq_uniform (fun j => (err p j).trans (min_le_right ..))
    linarith only [massSq_sub (y p - old p) (e p), massSq_sub (y p) (old p), ho,
      he, massSq_uniform (hy p)]
  rw [show y = old + (f + e) by unfold e; abel, poster, add_mul]
  apply (L.overlay ..).trans
  apply add_le_add
  · rw [show choir old W = fun p => choir (chorus J z) (fun q => W q ᵥ* G) p.2 from
      funext fun p => funext fun q => (flip G (z ∘ p.2) (W q)).symm, L.packRight]
    exact L.spread ha (sq_nonneg _) hr hz cal n (sw.twist G) (df.twist spin)
  · apply (L.overlay ..).trans
    rw [add_mul]
    apply add_le_add
    · refine (L.bill lst (choir f W) f ?_).trans ?_
      · intro p q h
        exact funext fun j => congrArg (· ⬝ᵥ W j) (congrArg Prod.fst h)
      · rw [add_mul, mul_assoc (2 * t.width)]
        apply add_le_add (df.choir_gauge (sq_nonneg _) hf')
        rw [← Real.sqrt_mul' _ (by positivity)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf)
          (mul_nonneg (by norm_num) (sub_nonneg.mpr t.le))
    · refine (soft (z := e) (w := W) lst (fun j => ?_) (.inl ⟨fun p j => (err p j).trans (min_le_left ..),
          fun q j => hw (q j)⟩)).trans ?_
      · obtain ⟨p,hp⟩ := sw
        exact ⟨Equiv.piCongrRight (fun _ => p), fun q => hp (q j)⟩
      · rw [one_mul, Real.one_le_sqrt]
        exact_mod_cast (@Nat.card_pos (StateBlocks n) _ _)

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
