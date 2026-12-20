module
public import OAI.NumberTheory.RankCircuits.LT.Amp.Basic
public import OAI.NumberTheory.RankCircuits.LT.Holo.Laws
public import OAI.NumberTheory.RankCircuits.LT.Base.Signal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

def voice (f : GL2 (Ade K) → ℂ) (g : GL2 (Ade K)) : ℂ :=
  holoMean K (fun x => Ade.ψ (-x) * f (upper x * g))

def LyricRoot (f : GL2 (Ade K) → ℂ) : Prop :=
  ∀ (g : GL2 K) x, f (map Ade.diag g * x) = f x

variable {f f' : GL2 (Ade K) → ℂ}

@[fun_prop] lemma continuous_voice (hf : Continuous f) : Continuous (voice f) := by
  unfold voice; fun_prop

lemma voice_shift (f : GL2 (Ade K) → ℂ) (x g) :
    voice (fun y => f (y * x)) g = voice f (g*x) := by simp [voice, mul_assoc]

lemma voice_zero : voice (K := K) 0 = 0 := by
  ext g
  simp [voice]

lemma voice_smul (c : ℂ) (hf : Continuous f) : voice (c • f) = c • voice f := by
  funext x
  simp only [voice, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact Amp.eval_left _ _ (by fun_prop)

lemma voice_sub (hf : Continuous f) (hf' : Continuous f') :
    voice (f - f') = voice f - voice f' := by
  funext x
  simp only [voice, Pi.sub_apply, mul_sub]
  exact Amp.eval_sub _ (by fun_prop) (by fun_prop)

lemma voice_act (A : Amp (GL2 (Ade K))) (hf : Continuous f) :
    voice (A.act f) = A.act (voice f) := by
  funext x
  simp only [voice, Amp.act, mul_assoc]
  rw [A.swap _ (by fun_prop)]
  congr 1; funext z
  rw [A.eval_left _ (by fun_prop)]

lemma LyricRoot.periodic (rf : LyricRoot f) (g) : HoloPeriodic fun x => f (upper x * g) := by
  intro a x
  dsimp only
  rw [upper_add, mul_assoc, ← map_upper, rf]

lemma LyricRoot.wrap (rf : LyricRoot f) (g) :
    HoloPeriodic fun x => Ade.ψ (-x) * f (upper x * g) := by
  intro a x
  dsimp only
  rw [upper_add, mul_assoc, ← map_upper, rf, neg_add, ← map_neg, AddChar.map_add_eq_mul, Ade.ψ_diag, one_mul]

lemma voice_upper (hf : Continuous f) (rf : LyricRoot f) (x g) :
    voice f (upper x * g) = Ade.ψ x * voice f g := by
  unfold voice
  rw [← holoMean_shift (by fun_prop) (rf.wrap g) x, ← Amp.eval_left _ _ (by fun_prop)]
  congr 1; funext y
  rw [← mul_assoc, ← upper_add, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add, add_neg_cancel_left, add_comm y]

lemma voice_diagonal (hf : Continuous f) (rf : LyricRoot f) (a : Kˣ) (g) :
    voice f (diagA (Ade.diagU a) * g) =
      holoMean K (fun x => Ade.ψ (-(Ade.diag a.val * x)) * f (upper x * g)) := by
  unfold voice
  rw [← holoMean_scale (by fun_prop) (rf.wrap _) a.ne_zero]
  congr 1; funext x
  have : upper (Ade.diag a.val * x) * diagA (Ade.diagU a) =
      map Ade.diag (diagA a) * upper x := by
    apply GL2.ext <;> simp
  rw [← mul_assoc, this, mul_assoc, rf]

lemma voice_detect_at (hf : Continuous f) (rf : LyricRoot f)
    (cf : Cuspidal f) (g)
    (h : ∀ a, voice f (diagA (Ade.diagU a) * g) = 0) :
    f g = 0 := by
  suffices ∀ x, f (upper x * g) = 0 by simpa using this 0
  refine holo_zero_of_coeff (by fun_prop) (rf.periodic g) ?_
  intro a
  obtain rfl|ha := eq_or_ne a 0
  · simpa using cf g
  have := h (Units.mk0 (-a) (neg_ne_zero.mpr ha))
  rw [voice_diagonal hf rf] at this
  simpa only [Units.val_mk0, map_neg, neg_mul, neg_neg] using this

lemma voice_bound (hf : Continuous f) (b : ∃ C, ∀ g, ‖f g‖ ≤ C) :
    ∃ C, ∀ g, ‖voice f g‖ ≤ C := by
  obtain ⟨c, h⟩ := b
  obtain ⟨C, s, _, B⟩ := (holoMean K).bounded
  refine ⟨C*c, fun g => B.le (by fun_prop) ((norm_nonneg _).trans (h 1)) fun x _ => ?_⟩
  rw [norm_mul, Ade.norm_ψ, one_mul]
  exact h _
