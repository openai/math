module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Voice
public import OAI.NumberTheory.RankCircuits.LT.Amp.GL
public import OAI.NumberTheory.RankCircuits.LT.Match.Local

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

def sky (K : Type) [Field K] [NumberField K] : Set (Place K) :=
  {v | v.row = none}

lemma whit_conj_root {S : Set (Place K)} {g} (hg : Rooted S g) (x) :
    Rooted S (x⁻¹*g*x) := by
  intro v hv
  rw [map_mul, map_mul, map_inv, hg v hv, mul_one, inv_mul_cancel]

namespace VoiceDetection

def Zero (f : GL2 (Ade K) → ℂ) (g : GL2 (Ade K)) : Prop :=
  ∀ a, Rooted (sky K) a → f (a*g) = 0

variable {f : GL2 (Ade K) → ℂ} {g : GL2 (Ade K)}

private lemma rational (rf : LyricRoot f)
    (h : Zero f g) (q : GL2 K) : Zero f (map Ade.diag q * g) := by
  intro a ha
  rw [← mul_inv_cancel_left (map Ade.diag q) (a * _), rf, ← mul_assoc a, ← mul_assoc, ← mul_assoc]
  exact h _ (whit_conj_root ha _)

private lemma upper_left (hf : Continuous f) (rf : LyricRoot f)
    (h : Zero f g) (x) : Zero f (upper x * g) := by
  intro a ha
  refine (Ade.strong K).induction_on x (isClosed_eq (by fun_prop) continuous_const) ?_
  rintro ⟨b, y⟩
  dsimp only
  have yroot : Rooted (sky K) (upper (Ade.send none y)) := by
    intro v hv
    rw [map_upper]
    change upper (v.spot.read ((Ade.send none y).ap v.row)) = _
    rw [Ade.send_apply_of_ne hv, map_zero, upper_zero]
  rw [add_comm, upper_add, ← map_upper, mul_assoc, ← mul_assoc a]
  exact rational rf h _ _ (ha.mul yroot)

private lemma lower_left (hf : Continuous f) (rf : LyricRoot f)
    (h : Zero f g) (x) : Zero f (lower x * g) := by
  rw [GL.lower_factor, ← map_turn (Ade.diag (K := K)), ← map_mul, ← map_mul, mul_assoc, mul_assoc]
  exact rational rf (upper_left hf rf (rational rf h _) _) _

lemma complete (hf : Continuous f) (rf : LyricRoot f)
    (zero : ∀ t, Zero f (diagA t)) : f = 0 := by
  let Z (x) := ∀ t, Zero f (diagA t * x)
  have U (x g) (h : Z g) : Z (upper x * g) := by
    intro t
    have : diagA t * upper x = upper (t.val * x) * diagA t := by apply GL2.ext <;> simp
    rw [← mul_assoc, this, mul_assoc]
    exact upper_left hf rf (h t) _
  have L (x g) (h : Z g) : Z (lower x * g) := by
    intro t
    have : diagA t * lower x = lower (x * (t⁻¹).val) * diagA t := by apply GL2.ext <;> simp
    rw [← mul_assoc, this, mul_assoc]
    exact lower_left hf rf (h t) _
  have H (x) : ∀ g, Z g → Z (x*g) := by
    refine GL.induct (P := fun x => ∀ g, Z g → Z (x*g)) ?_ U ?_ ?_ x
    · intro t g h s; rw [← mul_assoc, ← map_mul]; exact h _
    · intro g h
      rw [GL.turn_factor, mul_assoc, mul_assoc]
      exact U _ _ (L _ _ (U _ _ h))
    intro x y ix iy g h; rw [mul_assoc]; exact ix _ (iy _ h)
  have z : Z 1 := fun t => by rw [mul_one]; exact zero t
  exact funext fun x => by simpa using H x 1 z 1 1 (Rooted.one _)

end VoiceDetection

lemma voice_detect {f : GL2 (Ade K) → ℂ}
    (hf : Continuous f) (rf : LyricRoot f) (cf : Cuspidal f)
    (h : ∀ t a, Rooted (sky K) a → voice f (diagA t * a) = 0) : f = 0 := by
  refine VoiceDetection.complete hf rf (fun t a ha => voice_detect_at hf rf cf _ fun u => ?_)
  have := h (Ade.diagU u*t) _ (whit_conj_root ha (diagA t))
  rwa [map_mul, mul_assoc, mul_assoc (diagA t)⁻¹, mul_inv_cancel_left] at this
